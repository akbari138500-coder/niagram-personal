package org.telegram.messenger;

import android.content.Context;
import android.content.pm.PackageManager;
import android.os.Build;
import android.os.Handler;
import android.os.Looper;
import android.security.keystore.KeyGenParameterSpec;
import android.security.keystore.KeyProperties;
import android.widget.Toast;

import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.RandomAccessFile;
import java.nio.channels.FileChannel;
import java.nio.channels.FileLock;
import java.nio.charset.StandardCharsets;
import java.security.Key;
import java.security.KeyStore;
import java.security.MessageDigest;
import java.security.SecureRandom;
import java.util.Arrays;

import javax.crypto.Cipher;
import javax.crypto.KeyGenerator;
import javax.crypto.SecretKey;
import javax.crypto.spec.GCMParameterSpec;
import javax.crypto.spec.SecretKeySpec;

/**
 * Niagram personal build: key management for at-rest encryption of sensitive local data.
 *
 * Envelope scheme: an AES-256-GCM key-encryption key lives in the Android Keystore (StrongBox when the device
 * has one, otherwise TEE), is non-exportable and needs no user authentication, so background work keeps
 * running. It wraps 64 random bytes kept in no_backup/ngx_storage_key.bin: the first 32 are the data key for
 * SharedPreferences values (SecurePrefs), the last 32 the key tgnet encrypts its files with (Config.cpp).
 *
 * Failure policy (correctness first):
 * - The wrapped key is never replaced while it may still be recoverable. A failed unwrap with the Keystore key
 *   present is treated as transient: this process runs "unavailable" (reads of encrypted data return nothing,
 *   writes are dropped, no plaintext is ever written, nothing on disk is touched). Only after
 *   MAX_FAILED_STARTS consecutive failed starts, or when the Keystore key is definitely gone, is the key file
 *   moved aside (kept as .broken) and a new key made; old encrypted values then read as absent, which at worst
 *   means signing in again. Telegram data itself lives on the server.
 * - Creation and loading run under a file lock, so two processes of the app never race to create keys.
 * - Keys and plaintext are never logged.
 */
public final class SecureStore {

    static final byte[] DEK_MAGIC = "NGXDEK01".getBytes(StandardCharsets.US_ASCII);
    static final String DEK_FILE = "ngx_storage_key.bin";
    static final String LOCK_FILE = "ngx_storage_key.lock";
    static final String FAIL_FILE = "ngx_storage_key.fail";
    static final int MAX_FAILED_STARTS = 3;
    static final int KEY_MATERIAL_LEN = 64;
    static final int IV_LEN = 12;
    static final int TAG_BITS = 128;
    private static final int DEK_FILE_LEN = DEK_MAGIC.length + 1 + IV_LEN + KEY_MATERIAL_LEN + TAG_BITS / 8;
    private static final String TAG = "SecureStore";

    private static final SecureRandom random = new SecureRandom();
    private static volatile State state;
    private static boolean degradedNotified;

    private SecureStore() {
    }

    /** The key-encryption key; Android Keystore in the app, a plain key in tests. */
    interface Kek {
        boolean exists() throws Exception;

        void generate(boolean allowStrongBox) throws Exception;

        void delete() throws Exception;

        /** Returns iv (12 bytes) followed by ciphertext||tag. */
        byte[] wrap(byte[] plain, byte[] aad) throws Exception;

        byte[] unwrap(byte[] iv, byte[] cipherText, byte[] aad) throws Exception;
    }

    static final class State {
        final SecretKey prefsKey;
        final byte[] nativeKey;
        /** How the key was obtained, for diagnostics without key material. */
        final String origin;

        State(SecretKey prefsKey, byte[] nativeKey, String origin) {
            this.prefsKey = prefsKey;
            this.nativeKey = nativeKey;
            this.origin = origin;
        }

        boolean available() {
            return prefsKey != null && nativeKey != null;
        }

        static State unavailable(String origin) {
            return new State(null, null, origin);
        }

        static State of(byte[] material, String origin) {
            SecretKey prefs = new SecretKeySpec(Arrays.copyOfRange(material, 0, 32), "AES");
            byte[] nat = Arrays.copyOfRange(material, 32, 64);
            Arrays.fill(material, (byte) 0);
            return new State(prefs, nat, origin);
        }
    }

    // ---- public API -------------------------------------------------------------------------------------

    private static State get(Context context) {
        State s = state;
        if (s != null) {
            return s;
        }
        synchronized (SecureStore.class) {
            if (state == null) {
                State loaded;
                try {
                    File dir = context.getNoBackupFilesDir();
                    loaded = load(dir, new KeystoreKek(context));
                } catch (Throwable t) {
                    loaded = State.unavailable("init-error");
                }
                state = loaded;
                if (!loaded.available()) {
                    android.util.Log.e(TAG, "secure storage unavailable (" + loaded.origin + "); not persisting sensitive data");
                    notifyDegraded(context);
                }
            }
            return state;
        }
    }

    /** The data key for SharedPreferences values, or null when secure storage is unavailable in this process. */
    public static SecretKey prefsKey(Context context) {
        return get(context).prefsKey;
    }

    /** A copy of the tgnet file key (caller wipes it), or null when unavailable. */
    public static byte[] nativeKeyCopy(Context context) {
        byte[] k = get(context).nativeKey;
        return k == null ? null : k.clone();
    }

    public static boolean isAvailable(Context context) {
        return get(context).available();
    }

    private static void notifyDegraded(Context context) {
        if (degradedNotified) {
            return;
        }
        degradedNotified = true;
        try {
            final Context app = context.getApplicationContext() != null ? context.getApplicationContext() : context;
            new Handler(Looper.getMainLooper()).post(() -> {
                try {
                    Toast.makeText(app, "Secure storage is unavailable right now. Nothing sensitive is being saved; please restart the app.", Toast.LENGTH_LONG).show();
                } catch (Throwable ignore) {
                }
            });
        } catch (Throwable ignore) {
        }
    }

    // ---- core logic (no Android dependencies; unit-tested on the JVM) --------------------------------------

    static State load(File dir, Kek kek) {
        if (dir == null) {
            return State.unavailable("no-dir");
        }
        if (!dir.exists()) {
            //noinspection ResultOfMethodCallIgnored
            dir.mkdirs();
        }
        try (RandomAccessFile lockFile = new RandomAccessFile(new File(dir, LOCK_FILE), "rw");
             FileChannel channel = lockFile.getChannel();
             FileLock ignored = channel.lock()) {
            return loadLocked(dir, kek);
        } catch (Throwable t) {
            return State.unavailable("lock-error");
        }
    }

    private static State loadLocked(File dir, Kek kek) {
        File dekFile = new File(dir, DEK_FILE);
        if (!dekFile.exists()) {
            return create(dir, kek, "created");
        }
        byte[] blob;
        try {
            blob = readFile(dekFile, DEK_FILE_LEN + 1);
        } catch (IOException e) {
            return failedStart(dir, kek, "read-error");
        }
        if (blob.length != DEK_FILE_LEN || !startsWith(blob, DEK_MAGIC) || blob[DEK_MAGIC.length] != IV_LEN) {
            // Not a key file we wrote (truncated or corrupted); nothing can ever decrypt it.
            return reset(dir, kek, "reset-malformed");
        }
        int off = DEK_MAGIC.length + 1;
        byte[] iv = Arrays.copyOfRange(blob, off, off + IV_LEN);
        byte[] ct = Arrays.copyOfRange(blob, off + IV_LEN, blob.length);
        for (int attempt = 0; attempt < 3; attempt++) {
            try {
                byte[] material = kek.unwrap(iv, ct, DEK_MAGIC);
                if (material != null && material.length == KEY_MATERIAL_LEN) {
                    clearFailures(dir);
                    return State.of(material, "loaded");
                }
            } catch (Throwable ignore) {
            }
            sleep(100L * (attempt + 1));
        }
        // The Keystore key is definitely gone (data wiped by the system, restored onto another device...):
        // the wrapped key can never be recovered.
        boolean kekGone = true;
        for (int attempt = 0; attempt < 3 && kekGone; attempt++) {
            try {
                kekGone = !kek.exists();
            } catch (Throwable t) {
                kekGone = false; // cannot tell: treat as transient
            }
        }
        if (kekGone) {
            return reset(dir, kek, "reset-kek-missing");
        }
        return failedStart(dir, kek, "unwrap-failed");
    }

    private static State failedStart(File dir, Kek kek, String why) {
        int fails = incrementFailures(dir);
        if (fails >= MAX_FAILED_STARTS) {
            return reset(dir, kek, "reset-after-" + why);
        }
        return State.unavailable(why);
    }

    private static State reset(File dir, Kek kek, String why) {
        File dekFile = new File(dir, DEK_FILE);
        File broken = new File(dir, DEK_FILE + ".broken");
        if (dekFile.exists()) {
            //noinspection ResultOfMethodCallIgnored
            broken.delete();
            if (!dekFile.renameTo(broken)) {
                // Could not move it aside: do not overwrite it, stay unavailable.
                return State.unavailable(why + "-rename-failed");
            }
        }
        return create(dir, kek, why);
    }

    private static State create(File dir, Kek kek, String origin) {
        byte[] material = new byte[KEY_MATERIAL_LEN];
        random.nextBytes(material);
        byte[] blob = null;
        for (int attempt = 0; attempt < 2 && blob == null; attempt++) {
            try {
                if (attempt > 0) {
                    // The existing or StrongBox key did not round-trip: replace it with a TEE key.
                    try {
                        kek.delete();
                    } catch (Throwable ignore) {
                    }
                }
                if (attempt > 0 || !kek.exists()) {
                    kek.generate(attempt == 0);
                }
                byte[] wrapped = kek.wrap(material, DEK_MAGIC);
                if (wrapped == null || wrapped.length != IV_LEN + KEY_MATERIAL_LEN + TAG_BITS / 8) {
                    continue;
                }
                byte[] iv = Arrays.copyOfRange(wrapped, 0, IV_LEN);
                byte[] ct = Arrays.copyOfRange(wrapped, IV_LEN, wrapped.length);
                byte[] check = kek.unwrap(iv, ct, DEK_MAGIC);
                boolean same = check != null && MessageDigest.isEqual(check, material);
                if (check != null) {
                    Arrays.fill(check, (byte) 0);
                }
                if (!same) {
                    continue;
                }
                byte[] b = new byte[DEK_FILE_LEN];
                System.arraycopy(DEK_MAGIC, 0, b, 0, DEK_MAGIC.length);
                b[DEK_MAGIC.length] = IV_LEN;
                System.arraycopy(wrapped, 0, b, DEK_MAGIC.length + 1, wrapped.length);
                blob = b;
            } catch (Throwable ignore) {
            }
        }
        if (blob == null) {
            Arrays.fill(material, (byte) 0);
            return State.unavailable(origin + "-create-failed");
        }
        File dekFile = new File(dir, DEK_FILE);
        File tmp = new File(dir, DEK_FILE + ".tmp");
        try {
            try (FileOutputStream out = new FileOutputStream(tmp)) {
                out.write(blob);
                out.flush();
                out.getFD().sync();
            }
            if (!tmp.renameTo(dekFile)) {
                throw new IOException("rename");
            }
            byte[] back = readFile(dekFile, DEK_FILE_LEN + 1);
            if (!MessageDigest.isEqual(back, blob)) {
                throw new IOException("verify");
            }
        } catch (Throwable t) {
            //noinspection ResultOfMethodCallIgnored
            tmp.delete();
            Arrays.fill(material, (byte) 0);
            // If a file did land, the next start unwraps it; nothing has been encrypted with it yet.
            return State.unavailable(origin + "-write-failed");
        }
        clearFailures(dir);
        return State.of(material, origin);
    }

    private static int incrementFailures(File dir) {
        File f = new File(dir, FAIL_FILE);
        int n = 0;
        try {
            byte[] b = readFile(f, 16);
            n = Integer.parseInt(new String(b, StandardCharsets.US_ASCII).trim());
        } catch (Throwable ignore) {
        }
        n++;
        try (FileOutputStream out = new FileOutputStream(f)) {
            out.write(Integer.toString(n).getBytes(StandardCharsets.US_ASCII));
            out.getFD().sync();
        } catch (Throwable ignore) {
        }
        return n;
    }

    private static void clearFailures(File dir) {
        //noinspection ResultOfMethodCallIgnored
        new File(dir, FAIL_FILE).delete();
    }

    private static byte[] readFile(File f, int max) throws IOException {
        try (FileInputStream in = new FileInputStream(f)) {
            byte[] buf = new byte[max];
            int total = 0;
            int r;
            while (total < max && (r = in.read(buf, total, max - total)) > 0) {
                total += r;
            }
            return Arrays.copyOf(buf, total);
        }
    }

    private static boolean startsWith(byte[] data, byte[] prefix) {
        if (data.length < prefix.length) {
            return false;
        }
        for (int i = 0; i < prefix.length; i++) {
            if (data[i] != prefix[i]) {
                return false;
            }
        }
        return true;
    }

    private static void sleep(long ms) {
        try {
            Thread.sleep(ms);
        } catch (InterruptedException ignore) {
            Thread.currentThread().interrupt();
        }
    }

    // ---- Android Keystore -------------------------------------------------------------------------------

    static final class KeystoreKek implements Kek {
        private static final String PROVIDER = "AndroidKeyStore";
        private static final String ALIAS = "niagram_storage_kek_v1";
        private final Context context;

        KeystoreKek(Context context) {
            this.context = context;
        }

        private static KeyStore keyStore() throws Exception {
            KeyStore ks = KeyStore.getInstance(PROVIDER);
            ks.load(null);
            return ks;
        }

        private static SecretKey key() throws Exception {
            Key k = keyStore().getKey(ALIAS, null);
            if (!(k instanceof SecretKey)) {
                throw new IllegalStateException("no key");
            }
            return (SecretKey) k;
        }

        @Override
        public boolean exists() throws Exception {
            return keyStore().containsAlias(ALIAS);
        }

        @Override
        public void generate(boolean allowStrongBox) throws Exception {
            boolean strongBox = allowStrongBox && Build.VERSION.SDK_INT >= 28 && hasStrongBox();
            if (strongBox) {
                try {
                    generate(spec(true));
                    return;
                } catch (Throwable t) {
                    try {
                        delete();
                    } catch (Throwable ignore) {
                    }
                }
            }
            generate(spec(false));
        }

        private boolean hasStrongBox() {
            try {
                return context.getPackageManager().hasSystemFeature(PackageManager.FEATURE_STRONGBOX_KEYSTORE);
            } catch (Throwable t) {
                return false;
            }
        }

        private static KeyGenParameterSpec spec(boolean strongBox) {
            KeyGenParameterSpec.Builder b = new KeyGenParameterSpec.Builder(ALIAS, KeyProperties.PURPOSE_ENCRYPT | KeyProperties.PURPOSE_DECRYPT)
                    .setKeySize(256)
                    .setBlockModes(KeyProperties.BLOCK_MODE_GCM)
                    .setEncryptionPaddings(KeyProperties.ENCRYPTION_PADDING_NONE)
                    .setRandomizedEncryptionRequired(true)
                    .setUserAuthenticationRequired(false);
            if (strongBox && Build.VERSION.SDK_INT >= 28) {
                b.setIsStrongBoxBacked(true);
            }
            return b.build();
        }

        private static void generate(KeyGenParameterSpec spec) throws Exception {
            KeyGenerator kg = KeyGenerator.getInstance(KeyProperties.KEY_ALGORITHM_AES, PROVIDER);
            kg.init(spec);
            kg.generateKey();
        }

        @Override
        public void delete() throws Exception {
            KeyStore ks = keyStore();
            if (ks.containsAlias(ALIAS)) {
                ks.deleteEntry(ALIAS);
            }
        }

        @Override
        public byte[] wrap(byte[] plain, byte[] aad) throws Exception {
            Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
            c.init(Cipher.ENCRYPT_MODE, key());
            c.updateAAD(aad);
            byte[] ct = c.doFinal(plain);
            byte[] iv = c.getIV();
            if (iv == null || iv.length != IV_LEN) {
                throw new IllegalStateException("iv");
            }
            byte[] out = new byte[iv.length + ct.length];
            System.arraycopy(iv, 0, out, 0, iv.length);
            System.arraycopy(ct, 0, out, iv.length, ct.length);
            return out;
        }

        @Override
        public byte[] unwrap(byte[] iv, byte[] cipherText, byte[] aad) throws Exception {
            Cipher c = Cipher.getInstance("AES/GCM/NoPadding");
            c.init(Cipher.DECRYPT_MODE, key(), new GCMParameterSpec(TAG_BITS, iv));
            c.updateAAD(aad);
            return c.doFinal(cipherText);
        }
    }
}
