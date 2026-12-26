package org.telegram.messenger;

import android.content.SharedPreferences;

import java.io.ByteArrayOutputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.nio.ByteBuffer;
import java.nio.charset.StandardCharsets;
import java.security.SecureRandom;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import java.util.WeakHashMap;
import java.util.concurrent.ConcurrentHashMap;

import javax.crypto.Cipher;
import javax.crypto.SecretKey;
import javax.crypto.spec.GCMParameterSpec;

/**
 * Niagram personal build: a SharedPreferences that keeps every value encrypted at rest with AES-256-GCM
 * (key from SecureStore; fresh random 12-byte IV per value write; the preference key name is the AAD, so a
 * value cannot be moved under another name). Key names stay readable, values do not. Stored form:
 * "ngxenc1:" + Base64(IV || ciphertext || tag), the plaintext being a type byte plus the value, so typed
 * getters keep SharedPreferences' semantics, ClassCastException included.
 *
 * Migration: when opened with a key, every legacy plaintext value is encrypted in place and committed (the
 * plaintext is overwritten in the XML file). Until then a legacy value is still returned as it was.
 *
 * Without a key (secure storage unavailable in this process) encrypted values read as absent and every
 * write, remove and clear is dropped: nothing is written in plaintext and nothing stored is destroyed.
 * A value that fails authentication reads as absent and is left on disk untouched.
 *
 * ApplicationLoader routes getSharedPreferences() for the protected names through here, so every existing
 * read and write point is covered without changing them.
 */
public final class SecurePrefs implements SharedPreferences {

    static final String PREFIX = "ngxenc1:";
    private static final String AAD_PREFIX = "ngxenc1|";
    private static final int IV_LEN = 12;
    private static final int TAG_BITS = 128;

    private static final byte T_STRING = 'S';
    private static final byte T_INT = 'I';
    private static final byte T_LONG = 'J';
    private static final byte T_FLOAT = 'F';
    private static final byte T_BOOL = 'Z';
    private static final byte T_SET = 'T';

    private static final Object MISSING = new Object();

    /** Base64 codec; android.util.Base64 in the app (java.util.Base64 needs API 26, minSdk is 24). */
    interface Codec {
        String encode(byte[] data);

        byte[] decode(String data);
    }

    static Codec codec = new Codec() {
        @Override
        public String encode(byte[] data) {
            return android.util.Base64.encodeToString(data, android.util.Base64.NO_WRAP);
        }

        @Override
        public byte[] decode(String data) {
            return android.util.Base64.decode(data, android.util.Base64.NO_WRAP);
        }
    };

    private static final ConcurrentHashMap<String, SecurePrefs> instances = new ConcurrentHashMap<>();
    private static final SecureRandom random = new SecureRandom();
    private static final ThreadLocal<Cipher> ciphers = new ThreadLocal<>();

    public static boolean isProtected(String name) {
        if (name == null) {
            return false;
        }
        switch (name) {
            case "userconfing":       // UserConfig (account 0) + SharedConfig passcode data
            case "saved_tokens":      // AuthTokensHelper logout tokens
            case "saved_tokens_login":// AuthTokensHelper future-auth tokens
            case "nkmrcfg":           // NyaConfig: translator / LLM / transcription API keys
                return true;
        }
        if (name.startsWith("userconfig") && name.length() > "userconfig".length()) {
            for (int i = "userconfig".length(); i < name.length(); i++) {
                char c = name.charAt(i);
                if (c < '0' || c > '9') {
                    return false;
                }
            }
            return true; // UserConfig for accounts 1..N
        }
        return false;
    }

    public interface KeySource {
        SecretKey get();
    }

    public static SharedPreferences wrap(String name, SharedPreferences backing, KeySource keySource) {
        SecurePrefs existing = instances.get(name);
        if (existing != null) {
            return existing;
        }
        final SecretKey key = keySource.get();
        return instances.computeIfAbsent(name, n -> new SecurePrefs(n, backing, key));
    }

    /** Tests only. */
    static void resetForTests() {
        instances.clear();
    }

    private final String name;
    private final SharedPreferences backing;
    private final SecretKey key;
    private final ConcurrentHashMap<String, Object[]> cache = new ConcurrentHashMap<>();
    private final WeakHashMap<OnSharedPreferenceChangeListener, OnSharedPreferenceChangeListener> listeners = new WeakHashMap<>();

    SecurePrefs(String name, SharedPreferences backing, SecretKey key) {
        this.name = name;
        this.backing = backing;
        this.key = key;
        if (key != null) {
            migrate();
        }
    }

    public boolean isLocked() {
        return key == null;
    }

    private void migrate() {
        Map<String, ?> all;
        try {
            all = backing.getAll();
        } catch (Throwable t) {
            return;
        }
        Editor editor = backing.edit();
        int count = 0;
        for (Map.Entry<String, ?> e : all.entrySet()) {
            Object v = e.getValue();
            if (v == null || e.getKey() == null) {
                continue;
            }
            if (v instanceof String && ((String) v).startsWith(PREFIX)) {
                continue;
            }
            String enc;
            try {
                enc = encodeTyped(e.getKey(), v);
            } catch (Throwable t) {
                enc = null;
            }
            if (enc == null) {
                continue; // unknown type or crypto failure: leave as is, never lose it
            }
            editor.putString(e.getKey(), enc);
            count++;
        }
        if (count > 0) {
            editor.commit();
        }
    }

    // ---- crypto --------------------------------------------------------------------------------------

    private static Cipher cipher() throws Exception {
        Cipher c = ciphers.get();
        if (c == null) {
            c = Cipher.getInstance("AES/GCM/NoPadding");
            ciphers.set(c);
        }
        return c;
    }

    private static byte[] aad(String prefKey) {
        return (AAD_PREFIX + prefKey).getBytes(StandardCharsets.UTF_8);
    }

    private String encrypt(String prefKey, byte[] plain) throws Exception {
        byte[] iv = new byte[IV_LEN];
        random.nextBytes(iv);
        Cipher c = cipher();
        c.init(Cipher.ENCRYPT_MODE, key, new GCMParameterSpec(TAG_BITS, iv));
        c.updateAAD(aad(prefKey));
        byte[] ct = c.doFinal(plain);
        byte[] out = new byte[IV_LEN + ct.length];
        System.arraycopy(iv, 0, out, 0, IV_LEN);
        System.arraycopy(ct, 0, out, IV_LEN, ct.length);
        java.util.Arrays.fill(plain, (byte) 0);
        return PREFIX + codec.encode(out);
    }

    /** Returns the decoded value, or null when it cannot be decrypted / parsed. */
    private Object decrypt(String prefKey, String stored) {
        if (key == null) {
            return null;
        }
        try {
            byte[] data = codec.decode(stored.substring(PREFIX.length()));
            if (data == null || data.length < IV_LEN + TAG_BITS / 8 + 1) {
                return null;
            }
            Cipher c = cipher();
            c.init(Cipher.DECRYPT_MODE, key, new GCMParameterSpec(TAG_BITS, data, 0, IV_LEN));
            c.updateAAD(aad(prefKey));
            byte[] plain = c.doFinal(data, IV_LEN, data.length - IV_LEN);
            try {
                return parse(plain);
            } finally {
                java.util.Arrays.fill(plain, (byte) 0);
            }
        } catch (Throwable t) {
            return null;
        }
    }

    private static Object parse(byte[] p) {
        if (p.length < 1) {
            return null;
        }
        ByteBuffer b = ByteBuffer.wrap(p, 1, p.length - 1);
        switch (p[0]) {
            case T_STRING:
                return new String(p, 1, p.length - 1, StandardCharsets.UTF_8);
            case T_INT:
                return p.length == 5 ? b.getInt() : null;
            case T_LONG:
                return p.length == 9 ? b.getLong() : null;
            case T_FLOAT:
                return p.length == 5 ? Float.intBitsToFloat(b.getInt()) : null;
            case T_BOOL:
                return p.length == 2 ? p[1] != 0 : null;
            case T_SET: {
                if (b.remaining() < 4) {
                    return null;
                }
                int n = b.getInt();
                if (n < 0 || n > b.remaining()) {
                    return null;
                }
                HashSet<String> set = new HashSet<>();
                for (int i = 0; i < n; i++) {
                    if (b.remaining() < 4) {
                        return null;
                    }
                    int len = b.getInt();
                    if (len == -1) {
                        set.add(null);
                        continue;
                    }
                    if (len < 0 || len > b.remaining()) {
                        return null;
                    }
                    set.add(new String(p, b.position(), len, StandardCharsets.UTF_8));
                    b.position(b.position() + len);
                }
                return b.remaining() == 0 ? set : null;
            }
        }
        return null;
    }

    private static byte[] serialize(Object v) throws IOException {
        ByteArrayOutputStream bos = new ByteArrayOutputStream();
        DataOutputStream out = new DataOutputStream(bos);
        if (v instanceof String) {
            out.writeByte(T_STRING);
            out.write(((String) v).getBytes(StandardCharsets.UTF_8));
        } else if (v instanceof Integer) {
            out.writeByte(T_INT);
            out.writeInt((Integer) v);
        } else if (v instanceof Long) {
            out.writeByte(T_LONG);
            out.writeLong((Long) v);
        } else if (v instanceof Float) {
            out.writeByte(T_FLOAT);
            out.writeInt(Float.floatToRawIntBits((Float) v));
        } else if (v instanceof Boolean) {
            out.writeByte(T_BOOL);
            out.writeByte((Boolean) v ? 1 : 0);
        } else if (v instanceof Set) {
            Set<?> set = (Set<?>) v;
            out.writeByte(T_SET);
            out.writeInt(set.size());
            for (Object o : set) {
                if (o == null) {
                    out.writeInt(-1);
                } else {
                    byte[] s = o.toString().getBytes(StandardCharsets.UTF_8);
                    out.writeInt(s.length);
                    out.write(s);
                }
            }
        } else {
            return null;
        }
        out.flush();
        return bos.toByteArray();
    }

    private String encodeTyped(String prefKey, Object v) throws Exception {
        byte[] plain = serialize(v);
        if (plain == null) {
            return null;
        }
        return encrypt(prefKey, plain);
    }

    // ---- reads ---------------------------------------------------------------------------------------

    private Object rawValue(String prefKey) {
        try {
            return backing.getString(prefKey, null);
        } catch (ClassCastException e) {
            return backing.getAll().get(prefKey); // legacy non-string value not migrated yet
        }
    }

    private Object decode(String prefKey, Object raw) {
        if (raw == null) {
            return MISSING;
        }
        if (!(raw instanceof String) || !((String) raw).startsWith(PREFIX)) {
            return raw; // legacy plaintext (only before migration succeeded)
        }
        Object[] cached = cache.get(prefKey);
        if (cached != null && raw.equals(cached[0])) {
            return cached[1];
        }
        Object v = decrypt(prefKey, (String) raw);
        if (v == null) {
            return MISSING;
        }
        cache.put(prefKey, new Object[]{raw, v});
        return v;
    }

    private Object value(String prefKey) {
        Object raw = rawValue(prefKey);
        if (raw == null) {
            cache.remove(prefKey);
        }
        return decode(prefKey, raw);
    }

    @Override
    public Map<String, ?> getAll() {
        Map<String, ?> all = backing.getAll();
        HashMap<String, Object> out = new HashMap<>();
        for (Map.Entry<String, ?> e : all.entrySet()) {
            Object v = decode(e.getKey(), e.getValue());
            if (v != MISSING) {
                out.put(e.getKey(), v instanceof Set ? new HashSet<>((Set<?>) v) : v);
            }
        }
        return out;
    }

    @Override
    public String getString(String prefKey, String defValue) {
        Object v = value(prefKey);
        if (v == MISSING) {
            return defValue;
        }
        return (String) v;
    }

    @SuppressWarnings("unchecked")
    @Override
    public Set<String> getStringSet(String prefKey, Set<String> defValues) {
        Object v = value(prefKey);
        if (v == MISSING) {
            return defValues;
        }
        return new HashSet<>((Set<String>) v);
    }

    @Override
    public int getInt(String prefKey, int defValue) {
        Object v = value(prefKey);
        return v == MISSING ? defValue : (Integer) v;
    }

    @Override
    public long getLong(String prefKey, long defValue) {
        Object v = value(prefKey);
        return v == MISSING ? defValue : (Long) v;
    }

    @Override
    public float getFloat(String prefKey, float defValue) {
        Object v = value(prefKey);
        return v == MISSING ? defValue : (Float) v;
    }

    @Override
    public boolean getBoolean(String prefKey, boolean defValue) {
        Object v = value(prefKey);
        return v == MISSING ? defValue : (Boolean) v;
    }

    @Override
    public boolean contains(String prefKey) {
        return backing.contains(prefKey);
    }

    // ---- writes --------------------------------------------------------------------------------------

    @Override
    public Editor edit() {
        return new SecureEditor(key == null ? null : backing.edit());
    }

    private final class SecureEditor implements Editor {
        private final Editor inner;
        private boolean failed;

        SecureEditor(Editor inner) {
            this.inner = inner;
        }

        private Editor put(String prefKey, Object v) {
            if (inner == null || failed) {
                return this;
            }
            if (v == null) {
                inner.remove(prefKey); // SharedPreferences: a null value means remove
                return this;
            }
            try {
                String enc = encodeTyped(prefKey, v);
                if (enc == null) {
                    failed = true;
                } else {
                    inner.putString(prefKey, enc);
                }
            } catch (Throwable t) {
                failed = true; // never write this edit at all rather than write plaintext
            }
            return this;
        }

        @Override
        public Editor putString(String prefKey, String value) {
            return put(prefKey, value);
        }

        @Override
        public Editor putStringSet(String prefKey, Set<String> values) {
            return put(prefKey, values == null ? null : new HashSet<>(values));
        }

        @Override
        public Editor putInt(String prefKey, int value) {
            return put(prefKey, value);
        }

        @Override
        public Editor putLong(String prefKey, long value) {
            return put(prefKey, value);
        }

        @Override
        public Editor putFloat(String prefKey, float value) {
            return put(prefKey, value);
        }

        @Override
        public Editor putBoolean(String prefKey, boolean value) {
            return put(prefKey, value);
        }

        @Override
        public Editor remove(String prefKey) {
            if (inner != null) {
                inner.remove(prefKey);
            }
            return this;
        }

        @Override
        public Editor clear() {
            if (inner != null) {
                inner.clear();
            }
            return this;
        }

        @Override
        public boolean commit() {
            if (inner == null || failed) {
                return false;
            }
            return inner.commit();
        }

        @Override
        public void apply() {
            if (inner == null || failed) {
                return;
            }
            inner.apply();
        }
    }

    // ---- listeners -----------------------------------------------------------------------------------

    @Override
    public void registerOnSharedPreferenceChangeListener(OnSharedPreferenceChangeListener listener) {
        if (listener == null) {
            return;
        }
        OnSharedPreferenceChangeListener inner;
        synchronized (listeners) {
            if (listeners.containsKey(listener)) {
                return;
            }
            inner = (sp, k) -> listener.onSharedPreferenceChanged(SecurePrefs.this, k);
            listeners.put(listener, inner);
        }
        backing.registerOnSharedPreferenceChangeListener(inner);
    }

    @Override
    public void unregisterOnSharedPreferenceChangeListener(OnSharedPreferenceChangeListener listener) {
        OnSharedPreferenceChangeListener inner;
        synchronized (listeners) {
            inner = listeners.remove(listener);
        }
        if (inner != null) {
            backing.unregisterOnSharedPreferenceChangeListener(inner);
        }
    }

    @Override
    public String toString() {
        return "SecurePrefs(" + name + ")";
    }
}
