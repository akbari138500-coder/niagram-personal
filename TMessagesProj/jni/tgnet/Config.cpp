/*
 * This is the source code of tgnet library v. 1.1
 * It is licensed under GNU GPL v. 2 or later.
 * You should have received a copy of the license in this archive (see LICENSE).
 *
 * Copyright Nikolai Kudashov, 2015-2018.
 *
 * Niagram personal build: files are stored encrypted with AES-256-GCM (BoringSSL EVP_AEAD).
 * File layout: "NGXTGN01" (8 bytes) || IV (12 bytes, random per write) || ciphertext || tag (16 bytes).
 * The plaintext is the same byte block the legacy format stored after its uint32 length prefix.
 * Legacy plaintext files are still read (one-time migration: the next write replaces them encrypted).
 * Writes go to a temp file, fsync, then rename over the old file, so a crash never leaves a torn file.
 * Without a key nothing is written; a file that does not decrypt is moved aside, never deleted.
 */

#include <sys/stat.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <cstring>
#include <cstdio>
#include <vector>
#include <mutex>
#include <atomic>
#include <openssl/aead.h>
#include <openssl/rand.h>
#include <openssl/mem.h>
#include "Config.h"
#include "ConnectionsManager.h"
#include "FileLog.h"
#include "BuffersStorage.h"

namespace {
    const uint8_t kMagic[8] = {'N', 'G', 'X', 'T', 'G', 'N', '0', '1'};
    const size_t kMagicLen = sizeof(kMagic);
    const size_t kIvLen = 12;
    const size_t kTagLen = 16;
    const size_t kKeyLen = 32;
    const long kMaxFileSize = 256L * 1024L * 1024L;

    std::mutex storageKeyMutex;
    uint8_t storageKey[kKeyLen];
    std::atomic<bool> storageKeySet(false);

    bool readWholeFile(const std::string &path, std::vector<uint8_t> &out, bool &exists) {
        exists = false;
        FILE *file = fopen(path.c_str(), "rb");
        if (file == nullptr) {
            return false;
        }
        exists = true;
        bool ok = false;
        if (fseek(file, 0, SEEK_END) == 0) {
            long fileSize = ftell(file);
            if (fileSize >= 0 && fileSize <= kMaxFileSize && fseek(file, 0, SEEK_SET) == 0) {
                out.resize((size_t) fileSize);
                ok = fileSize == 0 || fread(out.data(), 1, (size_t) fileSize, file) == (size_t) fileSize;
            }
        }
        fclose(file);
        return ok;
    }

    bool writeAll(int fd, const uint8_t *data, size_t length) {
        while (length > 0) {
            ssize_t written = write(fd, data, length);
            if (written < 0) {
                if (errno == EINTR) {
                    continue;
                }
                return false;
            }
            if (written == 0) {
                return false;
            }
            data += written;
            length -= (size_t) written;
        }
        return true;
    }

    void fsyncParentDirectory(const std::string &path) {
        size_t slash = path.find_last_of('/');
        if (slash == std::string::npos) {
            return;
        }
        std::string dir = slash == 0 ? "/" : path.substr(0, slash);
        int fd = open(dir.c_str(), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        if (fd >= 0) {
            fsync(fd);
            close(fd);
        }
    }
}

bool Config::setStorageKey(const uint8_t *key, size_t length) {
    if (key == nullptr || length != kKeyLen) {
        return false;
    }
    std::lock_guard<std::mutex> lock(storageKeyMutex);
    if (storageKeySet.load()) {
        // The key never changes inside a process; accept a repeat of the same key only.
        return CRYPTO_memcmp(storageKey, key, kKeyLen) == 0;
    }
    memcpy(storageKey, key, kKeyLen);
    storageKeySet.store(true);
    return true;
}

bool Config::hasStorageKey() {
    return storageKeySet.load();
}

Config::Config(int32_t instance, std::string fileName) {
    instanceNum = instance;
    configPath = ConnectionsManager::getInstance(instanceNum).currentConfigPath + fileName;
    backupPath = configPath + ".bak";
    tempPath = configPath + ".tmp";
    // Legacy crash recovery: older builds left a .bak while rewriting the file.
    FILE *backup = fopen(backupPath.c_str(), "rb");
    if (backup != nullptr) {
        if (LOGS_ENABLED) DEBUG_D("Config(%p, %s) backup file found %s", this, configPath.c_str(), backupPath.c_str());
        fclose(backup);
        remove(configPath.c_str());
        rename(backupPath.c_str(), configPath.c_str());
    }
    // A temp file is only ever an unfinished write (always ciphertext); the real file is intact.
    remove(tempPath.c_str());
}

NativeByteBuffer *Config::readLegacy(const uint8_t *data, size_t fileSize) {
    if (fileSize < sizeof(uint32_t)) {
        return nullptr;
    }
    uint32_t size = 0;
    memcpy(&size, data, sizeof(uint32_t));
    if (LOGS_ENABLED) DEBUG_D("Config(%p, %s) load legacy, size = %u, fileSize = %u", this, configPath.c_str(), size, (uint32_t) fileSize);
    if (size == 0 || (int32_t) size >= (int64_t) fileSize || (size_t) size > fileSize - sizeof(uint32_t)) {
        return nullptr;
    }
    NativeByteBuffer *buffer = BuffersStorage::getInstance().getFreeBuffer(size);
    memcpy(buffer->bytes(), data + sizeof(uint32_t), size);
    return buffer;
}

NativeByteBuffer *Config::readEncrypted(const uint8_t *data, size_t fileSize) {
    if (fileSize < kMagicLen + kIvLen + kTagLen) {
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) encrypted file too short", this, configPath.c_str());
        quarantine();
        return nullptr;
    }
    size_t cipherLen = fileSize - kMagicLen - kIvLen;
    size_t plainLen = cipherLen - kTagLen;
    if (plainLen == 0) {
        // An empty block reads as "no config", exactly like the legacy format's zero length.
        return nullptr;
    }
    const uint8_t *iv = data + kMagicLen;
    const uint8_t *cipher = iv + kIvLen;

    EVP_AEAD_CTX ctx;
    if (!EVP_AEAD_CTX_init(&ctx, EVP_aead_aes_256_gcm(), storageKey, kKeyLen, kTagLen, nullptr)) {
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) aead init failed", this, configPath.c_str());
        return nullptr;
    }
    NativeByteBuffer *buffer = BuffersStorage::getInstance().getFreeBuffer((uint32_t) plainLen);
    size_t outLen = 0;
    int ok = EVP_AEAD_CTX_open(&ctx, buffer->bytes(), &outLen, plainLen, iv, kIvLen, cipher, cipherLen, kMagic, kMagicLen);
    EVP_AEAD_CTX_cleanup(&ctx);
    if (!ok || outLen != plainLen) {
        OPENSSL_cleanse(buffer->bytes(), plainLen);
        buffer->reuse();
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) authenticated decryption failed", this, configPath.c_str());
        quarantine();
        return nullptr;
    }
    return buffer;
}

void Config::quarantine() {
    // Keep the undecryptable file (never delete a session file); it is replaced by the next good write.
    std::string aside = configPath + ".undecryptable";
    remove(aside.c_str());
    if (rename(configPath.c_str(), aside.c_str()) != 0) {
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) unable to move undecryptable file aside", this, configPath.c_str());
    }
}

NativeByteBuffer *Config::readConfig() {
    std::vector<uint8_t> data;
    bool exists = false;
    if (!readWholeFile(configPath, data, exists)) {
        if (exists) {
            if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) failed to read file", this, configPath.c_str());
        }
        return nullptr;
    }
    NativeByteBuffer *buffer;
    if (data.size() >= kMagicLen && memcmp(data.data(), kMagic, kMagicLen) == 0) {
        if (!storageKeySet.load()) {
            // Locked: no key in this process. Leave the file untouched; writes are refused too.
            if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) encrypted file but no storage key", this, configPath.c_str());
            return nullptr;
        }
        buffer = readEncrypted(data.data(), data.size());
    } else {
        buffer = readLegacy(data.data(), data.size());
    }
    if (!data.empty()) {
        OPENSSL_cleanse(data.data(), data.size());
    }
    return buffer;
}

void Config::writeConfig(NativeByteBuffer *buffer) {
    if (LOGS_ENABLED) DEBUG_D("Config(%p, %s) start write config", this, configPath.c_str());
    if (!storageKeySet.load()) {
        // Never fall back to plaintext.
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) no storage key, write skipped", this, configPath.c_str());
        return;
    }
    uint32_t size = buffer->position();
    std::vector<uint8_t> out(kMagicLen + kIvLen + (size_t) size + kTagLen);
    memcpy(out.data(), kMagic, kMagicLen);
    uint8_t *iv = out.data() + kMagicLen;
    if (!RAND_bytes(iv, kIvLen)) {
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) RAND_bytes failed", this, configPath.c_str());
        return;
    }
    EVP_AEAD_CTX ctx;
    if (!EVP_AEAD_CTX_init(&ctx, EVP_aead_aes_256_gcm(), storageKey, kKeyLen, kTagLen, nullptr)) {
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) aead init failed", this, configPath.c_str());
        return;
    }
    size_t outLen = 0;
    int ok = EVP_AEAD_CTX_seal(&ctx, iv + kIvLen, &outLen, (size_t) size + kTagLen, iv, kIvLen, buffer->bytes(), size, kMagic, kMagicLen);
    EVP_AEAD_CTX_cleanup(&ctx);
    if (!ok || outLen != (size_t) size + kTagLen) {
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) aead seal failed", this, configPath.c_str());
        return;
    }

    int fd = open(tempPath.c_str(), O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0600);
    if (fd < 0) {
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) unable to open temp file for writing", this, configPath.c_str());
        return;
    }
    bool error = !writeAll(fd, out.data(), out.size());
    if (!error && fsync(fd) != 0) {
        error = true;
    }
    if (close(fd) != 0) {
        error = true;
    }
    if (error) {
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) failed to write temp file", this, configPath.c_str());
        remove(tempPath.c_str());
        return;
    }
    if (rename(tempPath.c_str(), configPath.c_str()) != 0) {
        if (LOGS_ENABLED) DEBUG_E("Config(%p, %s) rename failed, %s", this, configPath.c_str(), strerror(errno));
        remove(tempPath.c_str());
        return;
    }
    fsyncParentDirectory(configPath);
    // A legacy plaintext backup is obsolete once the encrypted file is in place.
    remove(backupPath.c_str());
    if (LOGS_ENABLED) DEBUG_D("Config(%p, %s) config write ok", this, configPath.c_str());
}
