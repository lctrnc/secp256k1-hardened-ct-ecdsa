// ============================================================================
// SECP256K1 HARDENED CONSTANT-TIME JACOBIAN ECDSA ENGINE (bc8j_ecdsa_hardened)
// Author: Andres Sebastian Pirolo (ORCID: 0009-0004-3899-1222)
// Concept DOI: 10.5281/zenodo.24964109
// Companion Physical Seeder (NIST SP 800-90B audited): 10.5281/zenodo.19622897
// License: PolyForm Noncommercial License 1.0.0
//
// Zero external libraries, zero OS entropy syscalls, pure C++17 (+ inline
// value barriers and optional ARM64 FEAT_DIT register toggle):
//  1. Exact secp256k1 F_p arithmetic with dedicated 10-mul squaring (fe_sqr),
//     branchless fe_reduce512, variable-time Binary GCD (ablation), and
//     constant-time Fermat inversion (a^(p-2) mod p).
//  2. Exact secp256k1 scalar field F_n arithmetic with branchless low-S
//     canonicalization (BIP-146) and strict key/point validation.
//  3. Compiler value barriers on all secret masks + ARM64 FEAT_DIT guard
//     (preventing Clang/GCC -O3 from re-introducing secret-dependent branches
//     or data-dependent multiplier timing).
//  4. Complete ECDSA Sign & Verify across 4 implementations:
//       - Affine (Var, GCD baseline)
//       - Jacobian (Var, GCD ablation)
//       - Jacobian (CT-DAA + Fermat, hardened)
//       - Jacobian (CT-4b + Hedged RFC 6979, 1,024-byte exact L1 table, hardened)
//  5. Hedged RFC 6979 (§3.6) with online NIST SP 800-90B §4.4 RCT/APT health
//     tests on Mode 1 Priv B Fast physical seeding, RFC 8439 ChaCha20 expansion,
//     and volatile stack zeroization of all secret temporaries.
//  6. Statistically rigorous benchmarks (31 interleaved reps, exact 97.1% CI)
//     for both microbenchmarks (Core 7) and complete ECDSA (Cores 0, 4, 7, and
//     full 8-thread aggregate with restored CPU affinity mask).
//
// Compile:
//   g++ -O3 -std=c++17 bc8j_ecdsa_hardened.cpp -o bc8j_hardened && ./bc8j_hardened
// ============================================================================
#include <iostream>
#include <vector>
#include <thread>
#include <atomic>
#include <chrono>
#include <random>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <string>
#include <ctime>
#include <cstdio>
#ifdef __linux__
#include <sched.h>
#include <sys/auxv.h>
#endif

using namespace std;
using namespace chrono;

static constexpr int NUM_THREADS = 8;
static constexpr int REPS = 31; // Exact median [15], 97.1% CI [9, 21]

struct DualLog {
    ostringstream buf;
    template <typename T>
    DualLog& operator<<(const T& x) { cout << x; buf << x; return *this; }
    DualLog& operator<<(ostream& (*pf)(ostream&)) { cout << pf; buf << pf; return *this; }
    void flush_to_file(const string& path) const {
        ofstream f(path, ios::out | ios::trunc);
        f << buf.str();
    }
};

static inline void secure_zero(void* p, size_t n) noexcept {
    volatile uint8_t* vp = static_cast<volatile uint8_t*>(p);
    while (n--) *vp++ = 0;
}

// Compiler optimization barrier: prevents Clang/GCC -O3 from turning masked
// selections into secret-dependent conditional branches.
static inline uint64_t ct_barrier_u64(uint64_t x) noexcept {
#if defined(__GNUC__) || defined(__clang__)
    asm volatile("" : "+r"(x) ::);
#endif
    return x;
}

// ARM64 FEAT_DIT (Data Independent Timing, ARMv8.4-A+) runtime check & RAII guard
static bool g_has_feat_dit = false;

static bool detect_arm64_dit() noexcept {
#if defined(__aarch64__) && defined(__linux__)
    // HWCAP_DIT is bit 24 in AT_HWCAP on Linux/Android ARM64
    unsigned long hwcap = getauxval(AT_HWCAP);
    return (hwcap & (1UL << 24)) != 0;
#else
    return false;
#endif
}

struct DitGuard {
#if defined(__aarch64__)
    uint64_t prev = 0;
    bool active = false;
    DitGuard() noexcept {
        if (g_has_feat_dit) {
            asm volatile("mrs %0, s3_3_c4_c2_5" : "=r"(prev));
            uint64_t next = prev | (1ULL << 24);
            asm volatile("msr s3_3_c4_c2_5, %0\n\tisb" :: "r"(next) : "memory");
            active = true;
        }
    }
    ~DitGuard() noexcept {
        if (active) {
            asm volatile("msr s3_3_c4_c2_5, %0\n\tisb" :: "r"(prev) : "memory");
        }
    }
#else
    DitGuard() noexcept {}
    ~DitGuard() noexcept {}
#endif
};

static string now_timestamp() {
    time_t t = time(nullptr);
    char tmp[64];
    strftime(tmp, sizeof(tmp), "%Y-%m-%d %H:%M:%S", localtime(&t));
    return string(tmp);
}

static string read_cmd_line(const char* cmd) {
#if defined(__linux__)
    FILE* fp = popen(cmd, "r");
    if (!fp) return "";
    char buf[128] = {};
    string out;
    if (fgets(buf, sizeof(buf), fp)) out = buf;
    pclose(fp);
    while (!out.empty() && (out.back() == '\n' || out.back() == '\r' || out.back() == ' ')) out.pop_back();
    return out;
#else
    (void)cmd; return "";
#endif
}

static inline uint64_t hw_cycle() noexcept {
#if defined(__aarch64__)
    uint64_t v; asm volatile("isb\n\tmrs %0, cntvct_el0" : "=r"(v) :: "memory"); return v;
#elif defined(__x86_64__)
    unsigned lo, hi; __asm__ __volatile__("lfence\n\trdtsc" : "=a"(lo), "=d"(hi) :: "memory");
    return ((uint64_t)hi << 32) | lo;
#else
    return (uint64_t)high_resolution_clock::now().time_since_epoch().count();
#endif
}

static bool pin_current_thread(int core_id) {
#ifdef __linux__
    if (core_id < 0) return false;
    cpu_set_t cs; CPU_ZERO(&cs); CPU_SET(core_id, &cs);
    return sched_setaffinity(0, sizeof(cs), &cs) == 0;
#else
    (void)core_id; return false;
#endif
}

// ============================================================================
// 1. FIPS 180-4 SHA-256 & RFC 2104 HMAC-SHA256
// ============================================================================
class Sha256 {
    uint32_t h[8];
    uint8_t buf[64];
    size_t buf_len;
    uint64_t total_bits;

    static inline uint32_t rotr32(uint32_t x, int n) noexcept { return (x >> n) | (x << (32 - n)); }

    void compress(const uint8_t blk[64]) noexcept {
        static constexpr uint32_t K[64] = {
            0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
            0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
            0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
            0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
            0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
            0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
            0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
            0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
        };
        uint32_t w[64];
        for (int i = 0; i < 16; ++i)
            w[i] = ((uint32_t)blk[4*i]<<24)|((uint32_t)blk[4*i+1]<<16)|((uint32_t)blk[4*i+2]<<8)|blk[4*i+3];
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr32(w[i-15],7)^rotr32(w[i-15],18)^(w[i-15]>>3);
            uint32_t s1 = rotr32(w[i-2],17)^rotr32(w[i-2],19)^(w[i-2]>>10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr32(e,6)^rotr32(e,11)^rotr32(e,25);
            uint32_t ch = (e&f)^((~e)&g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr32(a,2)^rotr32(a,13)^rotr32(a,22);
            uint32_t maj = (a&b)^(a&c)^(b&c);
            uint32_t t2 = S0 + maj;
            hh=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        }
        h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
        secure_zero(w, sizeof(w));
    }

public:
    Sha256() { reset(); }
    ~Sha256() { secure_zero(h, sizeof(h)); secure_zero(buf, sizeof(buf)); }
    void reset() noexcept {
        h[0]=0x6a09e667; h[1]=0xbb67ae85; h[2]=0x3c6ef372; h[3]=0xa54ff53a;
        h[4]=0x510e527f; h[5]=0x9b05688c; h[6]=0x1f83d9ab; h[7]=0x5be0cd19;
        buf_len = 0; total_bits = 0;
    }
    void update(const uint8_t* data, size_t len) noexcept {
        total_bits += (uint64_t)len * 8ULL;
        size_t i = 0;
        if (buf_len > 0) {
            while (i < len && buf_len < 64) buf[buf_len++] = data[i++];
            if (buf_len == 64) { compress(buf); buf_len = 0; }
        }
        while (i + 64 <= len) { compress(data + i); i += 64; }
        if (i < len) { size_t rem = len - i; memcpy(buf + buf_len, data + i, rem); buf_len += rem; }
    }
    void finalize(uint8_t out[32]) noexcept {
        buf[buf_len++] = 0x80;
        if (buf_len > 56) {
            while (buf_len < 64) buf[buf_len++] = 0x00;
            compress(buf); buf_len = 0;
        }
        while (buf_len < 56) buf[buf_len++] = 0x00;
        for (int i = 7; i >= 0; --i) buf[buf_len++] = (uint8_t)((total_bits >> (i * 8)) & 0xFF);
        compress(buf);
        for (int i = 0; i < 8; ++i) {
            out[4*i+0] = (uint8_t)(h[i] >> 24); out[4*i+1] = (uint8_t)(h[i] >> 16);
            out[4*i+2] = (uint8_t)(h[i] >> 8);  out[4*i+3] = (uint8_t)(h[i]);
        }
    }
    static string to_hex(const uint8_t* d, size_t n) {
        static const char* hex = "0123456789abcdef";
        string s; s.reserve(n * 2);
        for (size_t i = 0; i < n; ++i) { s.push_back(hex[d[i]>>4]); s.push_back(hex[d[i]&0xF]); }
        return s;
    }
};

static void hmac_sha256(const uint8_t* key, size_t klen,
                        const uint8_t* msg, size_t mlen, uint8_t out[32]) noexcept {
    uint8_t kblock[64] = {};
    if (klen > 64) { Sha256 s; s.update(key, klen); s.finalize(kblock); }
    else memcpy(kblock, key, klen);
    uint8_t ipad[64], opad[64];
    for (int i = 0; i < 64; ++i) { ipad[i] = kblock[i] ^ 0x36; opad[i] = kblock[i] ^ 0x5c; }
    uint8_t inner[32];
    { Sha256 s1; s1.update(ipad, 64); s1.update(msg, mlen); s1.finalize(inner); }
    { Sha256 s2; s2.update(opad, 64); s2.update(inner, 32); s2.finalize(out); }
    secure_zero(kblock, sizeof(kblock));
    secure_zero(ipad, sizeof(ipad));
    secure_zero(opad, sizeof(opad));
    secure_zero(inner, sizeof(inner));
}

static bool verify_sha256_and_hmac() {
    auto h = [](const string& s) {
        Sha256 sha; uint8_t out[32];
        sha.update(reinterpret_cast<const uint8_t*>(s.data()), s.size());
        sha.finalize(out); return Sha256::to_hex(out, 32);
    };
    vector<uint8_t> z1024(1024, 0);
    Sha256 sha; uint8_t out[32]; sha.update(z1024.data(), z1024.size()); sha.finalize(out);
    bool sha_ok = h("") == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        && h("abc") == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        && h("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
           == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        && Sha256::to_hex(out, 32) == "5f70bf18a086007016e948b04aed3b82103a36bea41755b6cddfaf10ace3c6ef";
    uint8_t mac[32];
    const char* k2 = "Jefe";
    const char* m2 = "what do ya want for nothing?";
    hmac_sha256(reinterpret_cast<const uint8_t*>(k2), 4,
                reinterpret_cast<const uint8_t*>(m2), 28, mac);
    bool hmac_ok = Sha256::to_hex(mac, 32)
        == "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843";
    return sha_ok && hmac_ok;
}

// ============================================================================
// 2. MODE 1 PRIV-B FAST PHYSICAL SEEDER WITH ONLINE RCT/APT HEALTH TESTS
//    + RFC 8439 CHACHA20 AUXILIARY ENTROPY STREAM FOR HEDGED RFC 6979
// ============================================================================
static constexpr size_t PRIV_B_FAST_SAMPLES_2X = 36528;

struct alignas(64) PrivateSlot { atomic<uint64_t> val; uint8_t pad[56]; };
static PrivateSlot priv_slots[NUM_THREADS];

struct HealthGateResult {
    bool passed;
    int retries;
    size_t rct_max_run;
    size_t apt_max_count;
};

static HealthGateResult harvest_physical_seed256(int tid, uint8_t out_seed[32],
                                                 size_t samples = PRIV_B_FAST_SAMPLES_2X) {
    static constexpr size_t RCT_CUTOFF = 1143;
    static constexpr size_t APT_WINDOW = 512;
    static constexpr size_t APT_CUTOFF = 509;
    static constexpr int MAX_RETRIES = 4;

    vector<uint8_t> raw(samples);
    HealthGateResult res = {false, 0, 0, 0};

    for (int attempt = 0; attempt <= MAX_RETRIES; ++attempt) {
        uint64_t c0 = 0, pt = hw_cycle();
        for (size_t i = 0; i < samples; ++i) {
            c0++;
            priv_slots[tid & 7].val.store(c0, memory_order_relaxed);
            uint64_t now = hw_cycle();
            raw[i] = (uint8_t)((now - pt) & 0xFF);
            pt = now;
        }
        size_t run = 1, max_run = 1;
        for (size_t i = 1; i < samples; ++i) {
            if (raw[i] == raw[i - 1]) { if (++run > max_run) max_run = run; }
            else run = 1;
        }
        size_t max_apt = 0;
        for (size_t base = 0; base + APT_WINDOW <= samples; base += APT_WINDOW) {
            uint8_t ref = raw[base];
            size_t cnt = 1;
            for (size_t j = 1; j < APT_WINDOW; ++j) if (raw[base + j] == ref) cnt++;
            if (cnt > max_apt) max_apt = cnt;
        }
        res.rct_max_run = max_run;
        res.apt_max_count = max_apt;
        res.retries = attempt;
        if (max_run < RCT_CUTOFF && max_apt < APT_CUTOFF) {
            Sha256 sha; sha.update(raw.data(), raw.size()); sha.finalize(out_seed);
            secure_zero(raw.data(), raw.size());
            res.passed = true;
            return res;
        }
    }
    Sha256 sha; sha.update(raw.data(), raw.size()); sha.finalize(out_seed);
    secure_zero(raw.data(), raw.size());
    return res;
}

static inline uint32_t load_le32(const uint8_t* p) noexcept {
    return (uint32_t)p[0] | ((uint32_t)p[1]<<8) | ((uint32_t)p[2]<<16) | ((uint32_t)p[3]<<24);
}
static inline void store_le32(uint8_t* p, uint32_t v) noexcept {
    p[0]=(uint8_t)v; p[1]=(uint8_t)(v>>8); p[2]=(uint8_t)(v>>16); p[3]=(uint8_t)(v>>24);
}
static inline uint32_t rotl32(uint32_t x, int n) noexcept { return (x << n) | (x >> (32 - n)); }

struct ChaChaAuxRng {
    uint32_t st[16];
    uint32_t ctr = 1;
    uint8_t buf[64];
    int pos = 64;

    ~ChaChaAuxRng() { secure_zero(st, sizeof(st)); secure_zero(buf, sizeof(buf)); }

    void seed(const uint8_t key[32], uint32_t stream_id) noexcept {
        st[0]=0x61707865U; st[1]=0x3320646eU; st[2]=0x79622d32U; st[3]=0x6b206574U;
        for (int i = 0; i < 8; ++i) st[4+i] = load_le32(key + 4*i);
        st[12] = 0; st[13] = stream_id; st[14] = 0; st[15] = 0;
        ctr = 1; pos = 64;
    }
    void next32(uint8_t out[32]) noexcept {
        if (pos >= 64) {
            uint32_t x[16], w[16];
            memcpy(x, st, 64); x[12] = ctr++;
            memcpy(w, x, 64);
            auto qr = [](uint32_t& a, uint32_t& b, uint32_t& c, uint32_t& d) {
                a+=b; d^=a; d=rotl32(d,16); c+=d; b^=c; b=rotl32(b,12);
                a+=b; d^=a; d=rotl32(d,8);  c+=d; b^=c; b=rotl32(b,7);
            };
            for (int r = 0; r < 10; ++r) {
                qr(w[0],w[4],w[8],w[12]);  qr(w[1],w[5],w[9],w[13]);
                qr(w[2],w[6],w[10],w[14]); qr(w[3],w[7],w[11],w[15]);
                qr(w[0],w[5],w[10],w[15]); qr(w[1],w[6],w[11],w[12]);
                qr(w[2],w[7],w[8],w[13]);  qr(w[3],w[4],w[9],w[14]);
            }
            for (int i = 0; i < 16; ++i) store_le32(buf + 4*i, w[i] + x[i]);
            secure_zero(x, sizeof(x)); secure_zero(w, sizeof(w));
            pos = 0;
        }
        memcpy(out, buf + pos, 32);
        pos += 32;
    }
};

// ============================================================================
// 3. HARDENED CONSTANT-TIME ARITHMETIC OVER SECP256K1 F_p & F_n
// ============================================================================
struct U256 { uint64_t d[4]; };

static constexpr U256 SECP_P = {{
    0xFFFFFFFEFFFFFC2FULL, 0xFFFFFFFFFFFFFFFFULL,
    0xFFFFFFFFFFFFFFFFULL, 0xFFFFFFFFFFFFFFFFULL
}};
static constexpr uint64_t SECP_K = 0x1000003D1ULL;
static constexpr U256 SECP_N = {{
    0xBFD25E8CD0364141ULL, 0xBAAEDCE6AF48A03BULL,
    0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL
}};
static constexpr U256 SECP_N_HALF = {{
    0xDFE92F46681B20A0ULL, 0x5D576E7357A4501DULL,
    0xFFFFFFFFFFFFFFFFULL, 0x7FFFFFFFFFFFFFFFULL
}};
static constexpr U256 SECP_GX = {{
    0x59F2815B16F81798ULL, 0x029BFCDB2DCE28D9ULL,
    0x55A06295CE870B07ULL, 0x79BE667EF9DCBBACULL
}};
static constexpr U256 SECP_GY = {{
    0x9C47D08FFB10D4B8ULL, 0xFD17B448A6855419ULL,
    0x5DA4FBFC0E1108A8ULL, 0x483ADA7726A3C465ULL
}};

static inline void u256_from_be(U256& r, const uint8_t b[32]) noexcept {
    for (int i = 0; i < 4; ++i) {
        const uint8_t* p = b + (3 - i) * 8;
        r.d[i] = ((uint64_t)p[0]<<56)|((uint64_t)p[1]<<48)|((uint64_t)p[2]<<40)|((uint64_t)p[3]<<32)
               | ((uint64_t)p[4]<<24)|((uint64_t)p[5]<<16)|((uint64_t)p[6]<<8) | (uint64_t)p[7];
    }
}
static inline void u256_to_be(uint8_t b[32], const U256& a) noexcept {
    for (int i = 0; i < 4; ++i) {
        uint64_t v = a.d[3 - i];
        b[8*i+0]=(uint8_t)(v>>56); b[8*i+1]=(uint8_t)(v>>48); b[8*i+2]=(uint8_t)(v>>40); b[8*i+3]=(uint8_t)(v>>32);
        b[8*i+4]=(uint8_t)(v>>24); b[8*i+5]=(uint8_t)(v>>16); b[8*i+6]=(uint8_t)(v>>8);  b[8*i+7]=(uint8_t)v;
    }
}
static string u256_to_hex(const U256& a) {
    uint8_t b[32]; u256_to_be(b, a); return Sha256::to_hex(b, 32);
}

static inline uint64_t u256_is_zero_ct(const U256& a) noexcept {
    uint64_t x = ct_barrier_u64(a.d[0] | a.d[1] | a.d[2] | a.d[3]);
    return ct_barrier_u64(1ULL ^ ((x | (0ULL - x)) >> 63));
}
static inline bool u256_eq(const U256& a, const U256& b) noexcept {
    return ((a.d[0]^b.d[0]) | (a.d[1]^b.d[1]) | (a.d[2]^b.d[2]) | (a.d[3]^b.d[3])) == 0;
}
static inline void u256_cmov(U256& r, const U256& a, uint64_t flag) noexcept {
    uint64_t mask = ct_barrier_u64(0ULL - (ct_barrier_u64(flag) & 1ULL));
    uint64_t nmask = ct_barrier_u64(~mask);
    for (int i = 0; i < 4; ++i) r.d[i] = (r.d[i] & nmask) | (a.d[i] & mask);
}
static inline uint64_t u256_add_raw(U256& r, const U256& a, const U256& b) noexcept {
    __uint128_t c = 0;
    for (int i = 0; i < 4; ++i) {
        c = (__uint128_t)a.d[i] + b.d[i] + c;
        r.d[i] = (uint64_t)c; c >>= 64;
    }
    return (uint64_t)c;
}
static inline uint64_t u256_sub_raw(U256& r, const U256& a, const U256& b) noexcept {
    __uint128_t bw = 0;
    for (int i = 0; i < 4; ++i) {
        __uint128_t diff = (__uint128_t)a.d[i] - (__uint128_t)b.d[i] - bw;
        r.d[i] = (uint64_t)diff;
        bw = (uint64_t)(diff >> 127);
    }
    return (uint64_t)bw;
}
static inline int u256_cmp(const U256& a, const U256& b) noexcept {
    for (int i = 3; i >= 0; --i) {
        if (a.d[i] < b.d[i]) return -1;
        if (a.d[i] > b.d[i]) return 1;
    }
    return 0;
}

static inline void fe_add(U256& r, const U256& a, const U256& b) noexcept {
    U256 s, t;
    uint64_t c = u256_add_raw(s, a, b);
    uint64_t bw = u256_sub_raw(t, s, SECP_P);
    r = s; u256_cmov(r, t, c | (1ULL ^ bw));
}
static inline void fe_sub(U256& r, const U256& a, const U256& b) noexcept {
    U256 s, t;
    uint64_t bw = u256_sub_raw(s, a, b);
    u256_add_raw(t, s, SECP_P);
    r = s; u256_cmov(r, t, bw);
}
static inline void fe_reduce512(U256& r, const uint64_t t[8]) noexcept {
    uint64_t s[5];
    __uint128_t c = 0;
    for (int i = 0; i < 4; ++i) {
        c += (__uint128_t)t[i] + (__uint128_t)t[i + 4] * SECP_K;
        s[i] = (uint64_t)c; c >>= 64;
    }
    s[4] = (uint64_t)c;
    __uint128_t hi = (__uint128_t)s[4] * SECP_K;
    c = (__uint128_t)s[0] + (uint64_t)hi; r.d[0] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)s[1] + (uint64_t)(hi >> 64); r.d[1] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)s[2]; r.d[2] = (uint64_t)c; c >>= 64;
    c += (__uint128_t)s[3]; r.d[3] = (uint64_t)c; c >>= 64;
    uint64_t carry_mask = ct_barrier_u64(0ULL - (uint64_t)c);
    U256 k_add = {{ SECP_K & carry_mask, 0ULL, 0ULL, 0ULL }};
    u256_add_raw(r, r, k_add);
    U256 sub; uint64_t bw = u256_sub_raw(sub, r, SECP_P);
    u256_cmov(r, sub, 1ULL ^ bw);
}
static inline void fe_mul(U256& r, const U256& a, const U256& b) noexcept {
    uint64_t t[8] = {};
    for (int i = 0; i < 4; ++i) {
        __uint128_t c = 0;
        for (int j = 0; j < 4; ++j) {
            c += (__uint128_t)a.d[i] * b.d[j] + t[i + j];
            t[i + j] = (uint64_t)c; c >>= 64;
        }
        t[i + 4] = (uint64_t)c;
    }
    fe_reduce512(r, t);
}
static inline void fe_sqr(U256& r, const U256& a) noexcept {
    uint64_t t[8] = {};
    __uint128_t p01 = (__uint128_t)a.d[0]*a.d[1], p02 = (__uint128_t)a.d[0]*a.d[2], p03 = (__uint128_t)a.d[0]*a.d[3];
    __uint128_t p12 = (__uint128_t)a.d[1]*a.d[2], p13 = (__uint128_t)a.d[1]*a.d[3], p23 = (__uint128_t)a.d[2]*a.d[3];
    __uint128_t c = (__uint128_t)(uint64_t)p01; t[1]=(uint64_t)c; c>>=64;
    c += (__uint128_t)(uint64_t)(p01>>64) + (__uint128_t)(uint64_t)p02; t[2]=(uint64_t)c; c>>=64;
    c += (__uint128_t)(uint64_t)(p02>>64) + (__uint128_t)(uint64_t)p03 + (__uint128_t)(uint64_t)p12; t[3]=(uint64_t)c; c>>=64;
    c += (__uint128_t)(uint64_t)(p03>>64) + (__uint128_t)(uint64_t)(p12>>64) + (__uint128_t)(uint64_t)p13; t[4]=(uint64_t)c; c>>=64;
    c += (__uint128_t)(uint64_t)(p13>>64) + (__uint128_t)(uint64_t)p23; t[5]=(uint64_t)c; c>>=64;
    c += (__uint128_t)(uint64_t)(p23>>64); t[6]=(uint64_t)c; t[7]=(uint64_t)(c>>64);
    t[7]=(t[7]<<1)|(t[6]>>63); t[6]=(t[6]<<1)|(t[5]>>63); t[5]=(t[5]<<1)|(t[4]>>63);
    t[4]=(t[4]<<1)|(t[3]>>63); t[3]=(t[3]<<1)|(t[2]>>63); t[2]=(t[2]<<1)|(t[1]>>63); t[1]=(t[1]<<1);
    __uint128_t d0=(__uint128_t)a.d[0]*a.d[0], d1=(__uint128_t)a.d[1]*a.d[1], d2=(__uint128_t)a.d[2]*a.d[2], d3=(__uint128_t)a.d[3]*a.d[3];
    t[0]=(uint64_t)d0;
    c = (__uint128_t)t[1] + (uint64_t)(d0>>64); t[1]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[2] + (uint64_t)d1;      t[2]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[3] + (uint64_t)(d1>>64);t[3]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[4] + (uint64_t)d2;      t[4]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[5] + (uint64_t)(d2>>64);t[5]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[6] + (uint64_t)d3;      t[6]=(uint64_t)c; c>>=64;
    c += (__uint128_t)t[7] + (uint64_t)(d3>>64);t[7]=(uint64_t)c;
    fe_reduce512(r, t);
}

static void fe_inv_ct_fermat(U256& r, const U256& a) noexcept {
    U256 x2, x3, x6, x9, x11, x22, x44, x88, x176, x220, x223, t1;
    auto sqrn = [](U256& dst, const U256& src, int n) { dst = src; for (int i = 0; i < n; ++i) fe_sqr(dst, dst); };
    fe_sqr(x2, a); fe_mul(x2, x2, a);
    fe_sqr(x3, x2); fe_mul(x3, x3, a);
    sqrn(x6, x3, 3); fe_mul(x6, x6, x3);
    sqrn(x9, x6, 3); fe_mul(x9, x9, x3);
    sqrn(x11, x9, 2); fe_mul(x11, x11, x2);
    sqrn(x22, x11, 11); fe_mul(x22, x22, x11);
    sqrn(x44, x22, 22); fe_mul(x44, x44, x22);
    sqrn(x88, x44, 44); fe_mul(x88, x88, x44);
    sqrn(x176, x88, 88); fe_mul(x176, x176, x88);
    sqrn(x220, x176, 44); fe_mul(x220, x220, x44);
    sqrn(x223, x220, 3); fe_mul(x223, x223, x3);
    sqrn(t1, x223, 23); fe_mul(t1, t1, x22);
    sqrn(t1, t1, 5); fe_mul(t1, t1, a);
    sqrn(t1, t1, 3); fe_mul(t1, t1, x2);
    sqrn(t1, t1, 2); fe_mul(r, t1, a);
}

static inline void u256_shr1(U256& a) noexcept {
    a.d[0]=(a.d[0]>>1)|(a.d[1]<<63); a.d[1]=(a.d[1]>>1)|(a.d[2]<<63);
    a.d[2]=(a.d[2]>>1)|(a.d[3]<<63); a.d[3]=(a.d[3]>>1);
}
static inline void fe_half(U256& a) noexcept {
    if (a.d[0] & 1ULL) { uint64_t c = u256_add_raw(a, a, SECP_P); u256_shr1(a); a.d[3] |= (c << 63); }
    else u256_shr1(a);
}
static void fe_inv_var_gcd(U256& r, const U256& a) noexcept {
    if (u256_is_zero_ct(a)) { r = {{0,0,0,0}}; return; }
    U256 u = a, v = SECP_P, x1 = {{1,0,0,0}}, x2 = {{0,0,0,0}};
    static constexpr U256 ONE = {{1,0,0,0}};
    while (!u256_eq(u, ONE) && !u256_eq(v, ONE)) {
        while ((u.d[0] & 1ULL) == 0) { u256_shr1(u); fe_half(x1); }
        while ((v.d[0] & 1ULL) == 0) { u256_shr1(v); fe_half(x2); }
        if (u256_cmp(u, v) >= 0) { u256_sub_raw(u, u, v); fe_sub(x1, x1, x2); }
        else                     { u256_sub_raw(v, v, u); fe_sub(x2, x2, x1); }
    }
    r = u256_eq(u, ONE) ? x1 : x2;
}

static inline void sc_reduce_once(U256& r) noexcept {
    U256 sub; uint64_t bw = u256_sub_raw(sub, r, SECP_N);
    u256_cmov(r, sub, 1ULL ^ bw);
}
static inline void sc_add(U256& r, const U256& a, const U256& b) noexcept {
    U256 s, t; uint64_t c = u256_add_raw(s, a, b); uint64_t bw = u256_sub_raw(t, s, SECP_N);
    r = s; u256_cmov(r, t, c | (1ULL ^ bw));
}
static inline void sc_neg(U256& r, const U256& a) noexcept {
    U256 t; u256_sub_raw(t, SECP_N, a); U256 z = {{0,0,0,0}};
    r = t; u256_cmov(r, z, u256_is_zero_ct(a));
}
static inline void sc_normalize_low_s_ct(U256& s) noexcept {
    U256 dummy; uint64_t is_high = ct_barrier_u64(u256_sub_raw(dummy, SECP_N_HALF, s));
    U256 neg_s; sc_neg(neg_s, s); u256_cmov(s, neg_s, is_high);
}
static inline void sc_reduce512(U256& r, const uint64_t t[8]) noexcept {
    static constexpr uint64_t NC0 = 0x402DA1732FC9BEBFULL;
    static constexpr uint64_t NC1 = 0x4551231950B75FC4ULL;
    uint64_t m[7] = {}; for (int i = 0; i < 4; ++i) m[i] = t[i];
    __uint128_t c = 0;
    for (int i = 0; i < 4; ++i) { c += (__uint128_t)m[i] + (__uint128_t)t[i+4]*NC0; m[i]=(uint64_t)c; c>>=64; }
    m[4] = (uint64_t)c; c = 0;
    for (int i = 0; i < 4; ++i) { c += (__uint128_t)m[i+1] + (__uint128_t)t[i+4]*NC1; m[i+1]=(uint64_t)c; c>>=64; }
    m[5] = (uint64_t)c; c = 0;
    for (int i = 0; i < 4; ++i) { c += (__uint128_t)m[i+2] + t[i+4]; m[i+2]=(uint64_t)c; c>>=64; }
    m[6] = (uint64_t)c;
    uint64_t p[5] = { m[0], m[1], m[2], m[3], 0 }; c = 0;
    for (int i = 0; i < 3; ++i) { c += (__uint128_t)p[i] + (__uint128_t)m[i+4]*NC0; p[i]=(uint64_t)c; c>>=64; }
    c += p[3]; p[3]=(uint64_t)c; c>>=64; p[4]+=(uint64_t)c; c = 0;
    for (int i = 0; i < 3; ++i) { c += (__uint128_t)p[i+1] + (__uint128_t)m[i+4]*NC1; p[i+1]=(uint64_t)c; c>>=64; }
    p[4] += (uint64_t)c; c = 0;
    for (int i = 0; i < 3; ++i) { c += (__uint128_t)p[i+2] + m[i+4]; p[i+2]=(uint64_t)c; c>>=64; }
    uint64_t hi = p[4];
    c = (__uint128_t)p[0] + (__uint128_t)hi*NC0; r.d[0]=(uint64_t)c; c>>=64;
    c += (__uint128_t)p[1] + (__uint128_t)hi*NC1; r.d[1]=(uint64_t)c; c>>=64;
    c += (__uint128_t)p[2] + hi; r.d[2]=(uint64_t)c; c>>=64;
    c += (__uint128_t)p[3]; r.d[3]=(uint64_t)c; c>>=64;
    uint64_t fcarry = (uint64_t)c;
    U256 nc_add = {{ NC0, NC1, 1ULL, 0ULL }}, with_nc;
    u256_add_raw(with_nc, r, nc_add); u256_cmov(r, with_nc, fcarry);
    sc_reduce_once(r); sc_reduce_once(r);
}
static void sc_mul(U256& r, const U256& a, const U256& b) noexcept {
    uint64_t t[8] = {};
    for (int i = 0; i < 4; ++i) {
        __uint128_t c = 0;
        for (int j = 0; j < 4; ++j) { c += (__uint128_t)a.d[i]*b.d[j] + t[i+j]; t[i+j]=(uint64_t)c; c>>=64; }
        t[i+4] = (uint64_t)c;
    }
    sc_reduce512(r, t);
}
static void sc_inv_ct(U256& r, const U256& a) noexcept {
    static constexpr U256 N_MINUS_2 = {{
        0xBFD25E8CD036413FULL, 0xBAAEDCE6AF48A03BULL,
        0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL
    }};
    U256 res = {{1,0,0,0}}, base = a;
    for (int i = 0; i < 256; ++i) {
        uint64_t bit = (N_MINUS_2.d[i >> 6] >> (i & 63)) & 1ULL;
        U256 prod; sc_mul(prod, res, base);
        u256_cmov(res, prod, bit);
        sc_mul(base, base, base);
    }
    r = res; secure_zero(&base, sizeof(base));
}

// ============================================================================
// 4. ELLIPTIC CURVE POINT ARITHMETIC (AFFINE, VAR-TIME JAC, HARDENED CT)
// ============================================================================
struct AffinePt { U256 x, y; bool inf = true; };
struct AffXY    { U256 x, y; }; // Exactly 64 bytes -> 16 entries = 1,024 bytes (1 KB)
struct JacPt    { U256 X, Y, Z; uint64_t inf = 1; };

static inline void jac_cmov(JacPt& r, const JacPt& a, uint64_t flag) noexcept {
    uint64_t mask = ct_barrier_u64(0ULL - (ct_barrier_u64(flag) & 1ULL));
    uint64_t nmask = ct_barrier_u64(~mask);
    for (int i = 0; i < 4; ++i) {
        r.X.d[i] = (r.X.d[i] & nmask) | (a.X.d[i] & mask);
        r.Y.d[i] = (r.Y.d[i] & nmask) | (a.Y.d[i] & mask);
        r.Z.d[i] = (r.Z.d[i] & nmask) | (a.Z.d[i] & mask);
    }
    r.inf = (r.inf & nmask) | (a.inf & mask);
}
static inline void affxy_cmov(AffXY& r, const AffXY& a, uint64_t flag) noexcept {
    uint64_t mask = ct_barrier_u64(0ULL - (ct_barrier_u64(flag) & 1ULL));
    uint64_t nmask = ct_barrier_u64(~mask);
    for (int i = 0; i < 4; ++i) {
        r.x.d[i] = (r.x.d[i] & nmask) | (a.x.d[i] & mask);
        r.y.d[i] = (r.y.d[i] & nmask) | (a.y.d[i] & mask);
    }
}

static bool point_is_on_curve(const AffinePt& p) noexcept {
    if (p.inf) return false;
    if (u256_cmp(p.x, SECP_P) >= 0 || u256_cmp(p.y, SECP_P) >= 0) return false;
    U256 y2, x2, x3, rhs, seven = {{7,0,0,0}};
    fe_sqr(y2, p.y); fe_sqr(x2, p.x); fe_mul(x3, x2, p.x); fe_add(rhs, x3, seven);
    return u256_eq(y2, rhs);
}

static void aff_double(AffinePt& r, const AffinePt& p) noexcept {
    if (p.inf || u256_is_zero_ct(p.y)) { r.inf = true; return; }
    U256 x2, num, den, inv, lam, lam2, x3, y3, dx;
    fe_sqr(x2, p.x); fe_add(num, x2, x2); fe_add(num, num, x2);
    fe_add(den, p.y, p.y); fe_inv_var_gcd(inv, den);
    fe_mul(lam, num, inv); fe_sqr(lam2, lam);
    fe_sub(x3, lam2, p.x); fe_sub(x3, x3, p.x);
    fe_sub(dx, p.x, x3); fe_mul(y3, lam, dx); fe_sub(y3, y3, p.y);
    r.x = x3; r.y = y3; r.inf = false;
}
static void aff_add(AffinePt& r, const AffinePt& p, const AffinePt& q) noexcept {
    if (p.inf) { r = q; return; }
    if (q.inf) { r = p; return; }
    if (u256_eq(p.x, q.x)) {
        if (u256_eq(p.y, q.y)) aff_double(r, p);
        else r.inf = true;
        return;
    }
    U256 dy, dx, inv, lam, lam2, x3, y3, tmp;
    fe_sub(dy, q.y, p.y); fe_sub(dx, q.x, p.x);
    fe_inv_var_gcd(inv, dx); fe_mul(lam, dy, inv); fe_sqr(lam2, lam);
    fe_sub(x3, lam2, p.x); fe_sub(x3, x3, q.x);
    fe_sub(tmp, p.x, x3); fe_mul(y3, lam, tmp); fe_sub(y3, y3, p.y);
    r.x = x3; r.y = y3; r.inf = false;
}
static void scalar_mul_affine(AffinePt& r, const U256& k, const AffinePt& base) noexcept {
    AffinePt acc; acc.inf = true;
    for (int i = 255; i >= 0; --i) {
        if (!acc.inf) aff_double(acc, acc);
        if ((k.d[i >> 6] >> (i & 63)) & 1ULL) aff_add(acc, acc, base);
    }
    r = acc;
}

static inline void jac_double_ct(JacPt& r, const JacPt& p) noexcept {
    U256 A, B, C, D, E, F, X3, Y3, Z3, tmp;
    fe_sqr(A, p.X); fe_sqr(B, p.Y); fe_sqr(C, B);
    fe_add(tmp, p.X, B); fe_sqr(D, tmp); fe_sub(D, D, A); fe_sub(D, D, C); fe_add(D, D, D);
    fe_add(E, A, A); fe_add(E, E, A); fe_sqr(F, E);
    fe_add(tmp, D, D); fe_sub(X3, F, tmp);
    fe_sub(tmp, D, X3); fe_mul(Y3, E, tmp);
    fe_add(tmp, C, C); fe_add(tmp, tmp, tmp); fe_add(tmp, tmp, tmp); fe_sub(Y3, Y3, tmp);
    fe_mul(Z3, p.Y, p.Z); fe_add(Z3, Z3, Z3);
    uint64_t out_inf = ct_barrier_u64(p.inf | u256_is_zero_ct(p.Y));
    JacPt res = { X3, Y3, Z3, out_inf };
    JacPt inf_pt = { {{0,0,0,0}}, {{1,0,0,0}}, {{0,0,0,0}}, 1 };
    jac_cmov(res, inf_pt, out_inf);
    r = res;
}
static inline void jac_add_mixed_ct(JacPt& r, const JacPt& p, const AffXY& q) noexcept {
    U256 Z1Z1, U2, S2, H, HH, I, J, rr, V, X3, Y3, Z3, tmp;
    fe_sqr(Z1Z1, p.Z); fe_mul(U2, q.x, Z1Z1); fe_mul(tmp, p.Z, Z1Z1); fe_mul(S2, q.y, tmp);
    fe_sub(H, U2, p.X); fe_sub(rr, S2, p.Y);
    uint64_t h_zero = u256_is_zero_ct(H), r_zero = u256_is_zero_ct(rr);
    fe_sqr(HH, H); fe_add(I, HH, HH); fe_add(I, I, I); fe_mul(J, H, I);
    fe_add(rr, rr, rr); fe_mul(V, p.X, I);
    fe_sqr(X3, rr); fe_sub(X3, X3, J); fe_add(tmp, V, V); fe_sub(X3, X3, tmp);
    fe_sub(tmp, V, X3); fe_mul(Y3, rr, tmp);
    fe_mul(tmp, p.Y, J); fe_add(tmp, tmp, tmp); fe_sub(Y3, Y3, tmp);
    fe_add(tmp, p.Z, H); fe_sqr(Z3, tmp); fe_sub(Z3, Z3, Z1Z1); fe_sub(Z3, Z3, HH);
    JacPt res = { X3, Y3, Z3, 0 };
    JacPt dbl; jac_double_ct(dbl, p);
    JacPt inf_pt = { {{0,0,0,0}}, {{1,0,0,0}}, {{0,0,0,0}}, 1 };
    JacPt q_jac  = { q.x, q.y, {{1,0,0,0}}, 0 };
    jac_cmov(res, inf_pt, h_zero & (1ULL ^ r_zero));
    jac_cmov(res, dbl,    h_zero & r_zero);
    jac_cmov(res, q_jac,  p.inf);
    r = res;
}
static inline void jac_double_var(JacPt& r, const JacPt& p) noexcept {
    if (p.inf || u256_is_zero_ct(p.Y)) { r = {{{0}},{{1}},{{0}},1}; return; }
    U256 A, B, C, D, E, F, X3, Y3, Z3, tmp;
    fe_sqr(A, p.X); fe_sqr(B, p.Y); fe_sqr(C, B);
    fe_add(tmp, p.X, B); fe_sqr(D, tmp); fe_sub(D, D, A); fe_sub(D, D, C); fe_add(D, D, D);
    fe_add(E, A, A); fe_add(E, E, A); fe_sqr(F, E);
    fe_add(tmp, D, D); fe_sub(X3, F, tmp);
    fe_sub(tmp, D, X3); fe_mul(Y3, E, tmp);
    fe_add(tmp, C, C); fe_add(tmp, tmp, tmp); fe_add(tmp, tmp, tmp); fe_sub(Y3, Y3, tmp);
    fe_mul(Z3, p.Y, p.Z); fe_add(Z3, Z3, Z3);
    r = { X3, Y3, Z3, 0 };
}
static inline void jac_add_mixed_var(JacPt& r, const JacPt& p, const AffXY& q) noexcept {
    if (p.inf) { r = { q.x, q.y, {{1,0,0,0}}, 0 }; return; }
    U256 Z1Z1, U2, S2, H, HH, I, J, rr, V, X3, Y3, Z3, tmp;
    fe_sqr(Z1Z1, p.Z); fe_mul(U2, q.x, Z1Z1); fe_mul(tmp, p.Z, Z1Z1); fe_mul(S2, q.y, tmp);
    fe_sub(H, U2, p.X); fe_sub(rr, S2, p.Y);
    if (u256_is_zero_ct(H)) {
        if (u256_is_zero_ct(rr)) { jac_double_var(r, p); return; }
        r = {{{0}},{{1}},{{0}},1}; return;
    }
    fe_sqr(HH, H); fe_add(I, HH, HH); fe_add(I, I, I); fe_mul(J, H, I);
    fe_add(rr, rr, rr); fe_mul(V, p.X, I);
    fe_sqr(X3, rr); fe_sub(X3, X3, J); fe_add(tmp, V, V); fe_sub(X3, X3, tmp);
    fe_sub(tmp, V, X3); fe_mul(Y3, rr, tmp);
    fe_mul(tmp, p.Y, J); fe_add(tmp, tmp, tmp); fe_sub(Y3, Y3, tmp);
    fe_add(tmp, p.Z, H); fe_sqr(Z3, tmp); fe_sub(Z3, Z3, Z1Z1); fe_sub(Z3, Z3, HH);
    r = { X3, Y3, Z3, 0 };
}
static void jac_add_general(JacPt& r, const JacPt& p, const JacPt& q) noexcept {
    if (p.inf) { r = q; return; }
    if (q.inf) { r = p; return; }
    U256 Z1Z1, Z2Z2, U1, U2, S1, S2, H, I, J, rr, V, X3, Y3, Z3, tmp;
    fe_sqr(Z1Z1, p.Z); fe_sqr(Z2Z2, q.Z);
    fe_mul(U1, p.X, Z2Z2); fe_mul(U2, q.X, Z1Z1);
    fe_mul(tmp, q.Z, Z2Z2); fe_mul(S1, p.Y, tmp);
    fe_mul(tmp, p.Z, Z1Z1); fe_mul(S2, q.Y, tmp);
    fe_sub(H, U2, U1); fe_sub(rr, S2, S1);
    if (u256_is_zero_ct(H)) {
        if (u256_is_zero_ct(rr)) { jac_double_var(r, p); return; }
        r = {{{0}},{{1}},{{0}},1}; return;
    }
    fe_add(tmp, H, H); fe_sqr(I, tmp); fe_mul(J, H, I);
    fe_add(rr, rr, rr); fe_mul(V, U1, I);
    fe_sqr(X3, rr); fe_sub(X3, X3, J); fe_add(tmp, V, V); fe_sub(X3, X3, tmp);
    fe_sub(tmp, V, X3); fe_mul(Y3, rr, tmp);
    fe_mul(tmp, S1, J); fe_add(tmp, tmp, tmp); fe_sub(Y3, Y3, tmp);
    fe_add(tmp, p.Z, q.Z); fe_sqr(Z3, tmp); fe_sub(Z3, Z3, Z1Z1); fe_sub(Z3, Z3, Z2Z2); fe_mul(Z3, Z3, H);
    r = { X3, Y3, Z3, 0 };
}
static void jac_to_affine(AffinePt& r, const JacPt& p, bool use_ct_fermat) noexcept {
    U256 zi, zi2, zi3;
    if (use_ct_fermat) fe_inv_ct_fermat(zi, p.Z);
    else               fe_inv_var_gcd(zi, p.Z);
    fe_sqr(zi2, zi); fe_mul(zi3, zi2, zi);
    fe_mul(r.x, p.X, zi2); fe_mul(r.y, p.Y, zi3);
    r.inf = (bool)(p.inf | u256_is_zero_ct(p.Z));
}

alignas(64) static AffXY G_WIN4_TABLE[16];
static_assert(sizeof(G_WIN4_TABLE) == 1024, "G_WIN4_TABLE must be exactly 1,024 bytes");

static void init_g_win4_table() {
    AffXY G = { SECP_GX, SECP_GY };
    G_WIN4_TABLE[0] = G; G_WIN4_TABLE[1] = G;
    JacPt cur = { G.x, G.y, {{1,0,0,0}}, 0 };
    for (int i = 2; i < 16; ++i) {
        jac_add_mixed_ct(cur, cur, G);
        AffinePt tmp; jac_to_affine(tmp, cur, true);
        G_WIN4_TABLE[i] = { tmp.x, tmp.y };
    }
}

static void scalar_mul_jac_vartime(AffinePt& r, const U256& k, const AffXY& base) noexcept {
    JacPt acc = {{{0}},{{1}},{{0}},1};
    for (int i = 255; i >= 0; --i) {
        if (!acc.inf) jac_double_var(acc, acc);
        if ((k.d[i >> 6] >> (i & 63)) & 1ULL) jac_add_mixed_var(acc, acc, base);
    }
    jac_to_affine(r, acc, false);
}
static void scalar_mul_jac_ct_daa(AffinePt& r, const U256& k, const AffXY& base) noexcept {
    DitGuard dit;
    JacPt acc = {{{0}},{{1}},{{0}},1};
    for (int i = 255; i >= 0; --i) {
        jac_double_ct(acc, acc);
        JacPt added; jac_add_mixed_ct(added, acc, base);
        uint64_t bit = ct_barrier_u64((k.d[i >> 6] >> (i & 63)) & 1ULL);
        jac_cmov(acc, added, bit);
    }
    jac_to_affine(r, acc, true);
}
static void scalar_mul_g_ct_win4(AffinePt& r, const U256& k) noexcept {
    DitGuard dit;
    JacPt acc = {{{0}},{{1}},{{0}},1};
    for (int w = 63; w >= 0; --w) {
        jac_double_ct(acc, acc); jac_double_ct(acc, acc);
        jac_double_ct(acc, acc); jac_double_ct(acc, acc);
        uint64_t nib = ct_barrier_u64((k.d[w >> 4] >> ((w & 15) * 4)) & 0xFULL);
        AffXY sel = G_WIN4_TABLE[0];
        for (uint64_t j = 1; j < 16; ++j) {
            uint64_t diff = ct_barrier_u64(nib ^ j);
            uint64_t eq = ct_barrier_u64(1ULL ^ ((diff | (0ULL - diff)) >> 63));
            affxy_cmov(sel, G_WIN4_TABLE[j], eq);
        }
        JacPt added; jac_add_mixed_ct(added, acc, sel);
        uint64_t nz = ct_barrier_u64((nib | (0ULL - nib)) >> 63);
        jac_cmov(acc, added, nz);
    }
    jac_to_affine(r, acc, true);
}

// ============================================================================
// 5. RFC 6979 DETERMINISTIC & HEDGED ECDSA SIGNING + STRICT VERIFICATION
// ============================================================================
struct Rfc6979State {
    uint8_t V[32], K[32];
    ~Rfc6979State() { secure_zero(V, sizeof(V)); secure_zero(K, sizeof(K)); }
    void init(const U256& priv, const uint8_t msg_hash[32], const uint8_t* aux32) noexcept {
        U256 z; u256_from_be(z, msg_hash); sc_reduce_once(z);
        uint8_t x_be[32], h1_be[32], buf[129];
        u256_to_be(x_be, priv); u256_to_be(h1_be, z);
        memset(V, 0x01, 32); memset(K, 0x00, 32);
        size_t blen = 97;
        memcpy(buf, V, 32); buf[32] = 0x00; memcpy(buf+33, x_be, 32); memcpy(buf+65, h1_be, 32);
        if (aux32) { memcpy(buf+97, aux32, 32); blen += 32; }
        hmac_sha256(K, 32, buf, blen, K); hmac_sha256(K, 32, V, 32, V);
        memcpy(buf, V, 32); buf[32] = 0x01;
        hmac_sha256(K, 32, buf, blen, K); hmac_sha256(K, 32, V, 32, V);
        secure_zero(x_be, 32); secure_zero(h1_be, 32); secure_zero(buf, sizeof(buf));
    }
    void next_k(U256& k_out) noexcept {
        while (true) {
            hmac_sha256(K, 32, V, 32, V);
            U256 cand; u256_from_be(cand, V);
            if (!u256_is_zero_ct(cand) && u256_cmp(cand, SECP_N) < 0) { k_out = cand; return; }
            step_retry();
        }
    }
    void step_retry() noexcept {
        uint8_t retry[33]; memcpy(retry, V, 32); retry[32] = 0x00;
        hmac_sha256(K, 32, retry, 33, K); hmac_sha256(K, 32, V, 32, V);
        secure_zero(retry, sizeof(retry));
    }
};

struct EcdsaSig { U256 r, s; };
enum class SignMode { AFFINE, JAC_VARTIME, JAC_CT_DAA, JAC_CT_WIN4 };

static bool ecdsa_sign(EcdsaSig& sig, const U256& priv, const uint8_t msg_hash[32],
                       SignMode mode, const uint8_t* aux_entropy32 = nullptr) noexcept {
    if (u256_is_zero_ct(priv) || u256_cmp(priv, SECP_N) >= 0) return false;
    DitGuard dit;

    U256 z; u256_from_be(z, msg_hash); sc_reduce_once(z);
    Rfc6979State drbg; drbg.init(priv, msg_hash, aux_entropy32);

    AffinePt G_aff = { SECP_GX, SECP_GY, false };
    AffXY G_xy = { SECP_GX, SECP_GY };
    U256 k, r, rd, num, kinv, s;

    for (int attempt = 0; attempt < 16; ++attempt) {
        drbg.next_k(k);
        AffinePt R;
        switch (mode) {
            case SignMode::AFFINE:      scalar_mul_affine(R, k, G_aff); break;
            case SignMode::JAC_VARTIME: scalar_mul_jac_vartime(R, k, G_xy); break;
            case SignMode::JAC_CT_DAA:  scalar_mul_jac_ct_daa(R, k, G_xy); break;
            case SignMode::JAC_CT_WIN4: scalar_mul_g_ct_win4(R, k); break;
        }
        if (!R.inf) {
            r = R.x; sc_reduce_once(r);
            if (!u256_is_zero_ct(r)) {
                sc_mul(rd, r, priv); sc_add(num, z, rd);
                sc_inv_ct(kinv, k); sc_mul(s, kinv, num);
                if (!u256_is_zero_ct(s)) {
                    sc_normalize_low_s_ct(s);
                    sig.r = r; sig.s = s;
                    secure_zero(&k, sizeof(k)); secure_zero(&rd, sizeof(rd));
                    secure_zero(&num, sizeof(num)); secure_zero(&kinv, sizeof(kinv));
                    return true;
                }
            }
        }
        drbg.step_retry();
    }
    secure_zero(&k, sizeof(k)); secure_zero(&rd, sizeof(rd));
    secure_zero(&num, sizeof(num)); secure_zero(&kinv, sizeof(kinv));
    return false;
}

static bool ecdsa_verify(const AffinePt& pub, const uint8_t msg_hash[32], const EcdsaSig& sig) noexcept {
    if (!point_is_on_curve(pub)) return false;
    if (u256_is_zero_ct(sig.r) || u256_is_zero_ct(sig.s)) return false;
    if (u256_cmp(sig.r, SECP_N) >= 0 || u256_cmp(sig.s, SECP_N) >= 0) return false;

    U256 z, w, u1, u2;
    u256_from_be(z, msg_hash); sc_reduce_once(z);
    sc_inv_ct(w, sig.s);
    sc_mul(u1, z, w);
    sc_mul(u2, sig.r, w);

    AffinePt p1_aff, p2_aff;
    scalar_mul_g_ct_win4(p1_aff, u1);
    AffXY pub_xy = { pub.x, pub.y };
    scalar_mul_jac_vartime(p2_aff, u2, pub_xy);

    JacPt j1 = { p1_aff.x, p1_aff.y, {{1,0,0,0}}, (uint64_t)p1_aff.inf };
    JacPt j2 = { p2_aff.x, p2_aff.y, {{1,0,0,0}}, (uint64_t)p2_aff.inf };
    JacPt sum; jac_add_general(sum, j1, j2);
    AffinePt res; jac_to_affine(res, sum, false);
    if (res.inf) return false;

    U256 v = res.x; sc_reduce_once(v);
    return u256_eq(v, sig.r);
}

static bool run_crypto_selftests(DualLog& log) {
    bool ok = true;
    bool h_ok = verify_sha256_and_hmac();
    log << " [1] FIPS 180-4 SHA-256 & RFC 2104 HMAC       : " << (h_ok ? "PASS" : "FAIL") << "\n";
    ok &= h_ok;

    U256 inv1, inv2, prod, sq1, sq2;
    fe_inv_var_gcd(inv1, SECP_GX);
    fe_inv_ct_fermat(inv2, SECP_GX);
    fe_mul(prod, SECP_GX, inv2);
    fe_sqr(sq1, SECP_GX); fe_mul(sq2, SECP_GX, SECP_GX);
    AffinePt G = { SECP_GX, SECP_GY, false }, twoG;
    U256 two = {{2,0,0,0}};
    scalar_mul_g_ct_win4(twoG, two);
    bool curve_ok = u256_eq(inv1, inv2) && u256_eq(prod, {{1,0,0,0}})
                 && u256_eq(sq1, sq2) && point_is_on_curve(G) && point_is_on_curve(twoG)
                 && u256_to_hex(twoG.x) == "c6047f9441ed7d6d3045406e95c07cd85c778e4b8cef3ca7abac09b95c709ee5"
                 && u256_to_hex(twoG.y) == "1ae168fea63dc339a3c58419466ceaeef7f632653266d0e1236431a950cfe52a";
    log << " [2] F_p (GCD==Fermat, sqr==mul), G & 2*G     : " << (curve_ok ? "PASS" : "FAIL") << "\n";
    ok &= curve_ok;

    uint8_t d2_be[32] = {
        0xC9,0xAF,0xA9,0xD8,0x45,0xBA,0x75,0x16, 0x6B,0x5C,0x21,0x57,0x67,0xB1,0xD6,0x93,
        0x4E,0x50,0xC3,0xDB,0x36,0xE8,0x9B,0x12, 0x7B,0x8A,0x62,0x2B,0x12,0x0F,0x67,0x21
    };
    U256 priv2; u256_from_be(priv2, d2_be);
    AffinePt pub2; scalar_mul_g_ct_win4(pub2, priv2);
    uint8_t h_sample[32];
    { Sha256 s; s.update(reinterpret_cast<const uint8_t*>("sample"), 6); s.finalize(h_sample); }

    EcdsaSig s_aff, s_jv, s_jct, s_jw4;
    bool sigs_ok = ecdsa_sign(s_aff, priv2, h_sample, SignMode::AFFINE)
                && ecdsa_sign(s_jv,  priv2, h_sample, SignMode::JAC_VARTIME)
                && ecdsa_sign(s_jct, priv2, h_sample, SignMode::JAC_CT_DAA)
                && ecdsa_sign(s_jw4, priv2, h_sample, SignMode::JAC_CT_WIN4);

    bool vec_ok = sigs_ok
               && u256_to_hex(pub2.x) == "2c8c31fc9f990c6b55e3865a184a4ce50e09481f2eaeb3e60ec1cea13a6ae645"
               && u256_to_hex(s_jw4.r) == "432310e32cb80eb6503a26ce83cc165c783b870845fb8aad6d970889fcd7a6c8"
               && u256_to_hex(s_jw4.s) == "530128b6b81c548874a6305d93ed071ca6e05074d85863d4056ce89b02bfab69"
               && u256_eq(s_aff.r, s_jw4.r) && u256_eq(s_aff.s, s_jw4.s)
               && u256_eq(s_jv.r,  s_jw4.r) && u256_eq(s_jv.s,  s_jw4.s)
               && u256_eq(s_jct.r, s_jw4.r) && u256_eq(s_jct.s, s_jw4.s);
    log << " [3] RFC 6979 Cross-Verified + 4-Engine Match : " << (vec_ok ? "PASS (bit-exact, low-S)" : "FAIL") << "\n";
    ok &= vec_ok;

    bool ver_pos = ecdsa_verify(pub2, h_sample, s_jw4);
    uint8_t h_bad[32]; memcpy(h_bad, h_sample, 32); h_bad[0] ^= 0x01;
    bool ver_neg1 = !ecdsa_verify(pub2, h_bad, s_jw4);
    EcdsaSig s_bad = s_jw4; s_bad.r.d[0] ^= 1ULL;
    bool ver_neg2 = !ecdsa_verify(pub2, h_sample, s_bad);
    AffinePt off_curve = pub2; off_curve.y.d[0] ^= 1ULL;
    bool ver_neg3 = !ecdsa_verify(off_curve, h_sample, s_jw4);
    U256 zero_key = {{0,0,0,0}};
    EcdsaSig dummy_sig;
    bool bad_key_rej = !ecdsa_sign(dummy_sig, zero_key, h_sample, SignMode::JAC_CT_WIN4);
    uint8_t phys_aux[32]; harvest_physical_seed256(0, phys_aux, 1024);
    EcdsaSig s_hedged; ecdsa_sign(s_hedged, priv2, h_sample, SignMode::JAC_CT_WIN4, phys_aux);
    bool hedged_ok = ecdsa_verify(pub2, h_sample, s_hedged) && !u256_eq(s_hedged.r, s_jw4.r);
    secure_zero(phys_aux, sizeof(phys_aux));
    bool ver_ok = ver_pos && ver_neg1 && ver_neg2 && ver_neg3 && bad_key_rej && hedged_ok;
    log << " [4] Verify (+/-/OffCurve/BadKey/Hedged)      : " << (ver_ok ? "PASS" : "FAIL") << "\n";
    ok &= ver_ok;
    return ok;
}

// ============================================================================
// 6. COMPONENT MICROBENCHMARKS (DEDICATED PINNED THREAD, 31 REPS + 97.1% CI)
// ============================================================================
static void run_component_microbench(DualLog& log, int pin_core) {
    // Run inside a dedicated thread so main thread's CPU affinity is NEVER altered!
    thread worker([&]() {
        if (pin_core >= 0) pin_current_thread(pin_core);
        DitGuard dit;
        U256 a = SECP_GX, b = SECP_GY, c;
        AffinePt G_aff = { SECP_GX, SECP_GY, false }, ap = G_aff;
        AffXY G_xy = { SECP_GX, SECP_GY };
        JacPt jp = { SECP_GX, SECP_GY, {{1,0,0,0}}, 0 };
        volatile uint64_t sink = 0;

        auto bench = [&](const char* name, size_t iters, auto fn) {
            for (size_t i = 0; i < min<size_t>(iters / 5, 1000); ++i) fn();
            vector<double> rates; rates.reserve(REPS);
            for (int r = 0; r < REPS; ++r) {
                auto t0 = high_resolution_clock::now();
                for (size_t i = 0; i < iters; ++i) fn();
                double s = duration<double>(high_resolution_clock::now() - t0).count();
                rates.push_back((double)iters / s);
            }
            sort(rates.begin(), rates.end());
            double med = rates[REPS / 2], lo = rates[9], hi = rates[21];
            log << "  " << left << setw(28) << name << ": " << right << setw(10) << fixed << setprecision(0)
                << med << " ops/s  [" << setw(10) << lo << ", " << setw(10) << hi << "]  ("
                << setprecision(3) << (1e6 / med) << " us)\n";
        };

        log << "\n[A] COMPONENT MICROBENCHMARKS (1-Thread"
            << (pin_core >= 0 ? ", Pinned Core " + to_string(pin_core) : "")
            << ", " << REPS << " reps, exact 97.1% CI, DIT=" << (g_has_feat_dit ? "ON" : "N/A") << ")\n";
        bench("fe_mul (F_p, 16-mul)",         100000, [&]() { fe_mul(a, a, b); sink ^= a.d[0]; });
        bench("fe_sqr (F_p, 10-mul sym)",     100000, [&]() { fe_sqr(a, a); sink ^= a.d[0]; });
        bench("fe_inv_var_gcd (Binary)",        2000, [&]() { fe_inv_var_gcd(c, a); a.d[0] ^= c.d[0]; });
        bench("fe_inv_ct_fermat (a^p-2)",       2000, [&]() { fe_inv_ct_fermat(c, a); a.d[0] ^= c.d[0]; });
        bench("aff_double (GCD)",               1000, [&]() { aff_double(ap, ap); sink ^= ap.x.d[0]; });
        bench("jac_double_ct (dbl-2009-l)",    40000, [&]() { jac_double_ct(jp, jp); sink ^= jp.X.d[0]; });
        bench("jac_add_mixed_ct (madd-07)",    20000, [&]() { jac_add_mixed_ct(jp, jp, G_xy); sink ^= jp.X.d[0]; });
    });
    worker.join();
}

// ============================================================================
// 7. COMPLETE ECDSA SIGNING & VERIFICATION SUITE (PER-CORE + 8-THREAD AGG)
// ============================================================================
struct EcdsaBenchDef {
    string name;
    int ops_per_thread;
    int kind; // 0=Aff, 1=JacVar, 2=JacCT_DAA, 3=JacCT_Win4, 4=Verify
};

static void run_ecdsa_suite(DualLog& log, int nt, int pin_core, const string& label,
                            const uint8_t master_phys_seed[32]) {
    vector<EcdsaBenchDef> defs = {
        {"Affine (Var, GCD)",        30,  0},
        {"Jacobian (Var, GCD)",     250,  1},
        {"Jacobian (CT-DAA+Ferm)",  150,  2},
        {"Jacobian (CT-4b+Hedged)", 300,  3},
        {"ECDSA Verify (Full)",     200,  4}
    };
    const int E = (int)defs.size();

    uint8_t d_be[32] = {
        0xC9,0xAF,0xA9,0xD8,0x45,0xBA,0x75,0x16, 0x6B,0x5C,0x21,0x57,0x67,0xB1,0xD6,0x93,
        0x4E,0x50,0xC3,0xDB,0x36,0xE8,0x9B,0x12, 0x7B,0x8A,0x62,0x2B,0x12,0x0F,0x67,0x21
    };
    U256 priv; u256_from_be(priv, d_be);
    AffinePt pub; scalar_mul_g_ct_win4(pub, priv);
    uint8_t base_hash[32];
    { Sha256 s; s.update(reinterpret_cast<const uint8_t*>("bc8j_hardened_bench"), 19); s.finalize(base_hash); }
    EcdsaSig ref_sig; ecdsa_sign(ref_sig, priv, base_hash, SignMode::JAC_CT_WIN4);

    vector<vector<double>> rates(E);
    mt19937 order_rng(20261208 + (unsigned)(pin_core + 10) * 41U + (unsigned)nt);
    vector<int> order(E); for (int i = 0; i < E; ++i) order[i] = i;

    atomic<uint64_t> sink{0};

    // Warmup
    for (int e = 0; e < E; ++e) {
        EcdsaSig sig; uint8_t h[32]; memcpy(h, base_hash, 32);
        if (defs[e].kind < 4) ecdsa_sign(sig, priv, h, (SignMode)defs[e].kind);
        else sink.fetch_add(ecdsa_verify(pub, h, ref_sig), memory_order_relaxed);
    }

    for (int rep = 0; rep < REPS; ++rep) {
        shuffle(order.begin(), order.end(), order_rng);
        for (int e : order) {
            atomic<int> ready{0}; atomic<bool> go{false};
            vector<thread> tv;
            int nops = defs[e].ops_per_thread;
            int kind = defs[e].kind;
            for (int t = 0; t < nt; ++t) {
                tv.emplace_back([&, t, nops, kind, rep]() {
                    if (nt == 1 && pin_core >= 0) pin_current_thread(pin_core);
                    ChaChaAuxRng aux; aux.seed(master_phys_seed, (uint32_t)(t * 1000 + rep));
                    uint8_t h[32], aux32[32];
                    memcpy(h, base_hash, 32);
                    uint64_t local_sink = 0;
                    ready.fetch_add(1, memory_order_release);
                    while (!go.load(memory_order_acquire)) {}
                    for (int i = 0; i < nops; ++i) {
                        if (kind < 4) {
                            h[0] = (uint8_t)(i + rep + t);
                            EcdsaSig sig;
                            if (kind == 3) {
                                aux.next32(aux32);
                                ecdsa_sign(sig, priv, h, SignMode::JAC_CT_WIN4, aux32);
                            } else {
                                ecdsa_sign(sig, priv, h, (SignMode)kind, nullptr);
                            }
                            local_sink ^= sig.r.d[0];
                        } else {
                            local_sink += ecdsa_verify(pub, base_hash, ref_sig) ? 1ULL : 0ULL;
                        }
                    }
                    secure_zero(aux32, sizeof(aux32));
                    sink.fetch_xor(local_sink, memory_order_relaxed);
                });
            }
            while (ready.load(memory_order_acquire) < nt) {}
            auto t0 = high_resolution_clock::now();
            go.store(true, memory_order_release);
            for (auto& th : tv) th.join();
            double secs = duration<double>(high_resolution_clock::now() - t0).count();
            rates[e].push_back((double)(nt * nops) / secs);
        }
    }

    vector<double> meds(E);
    for (int e = 0; e < E; ++e) {
        sort(rates[e].begin(), rates[e].end());
        meds[e] = rates[e][REPS / 2];
    }
    double aff_med = meds[0];

    log << "\n--- " << label << " (" << REPS << " interleaved reps, exact 97.1% CI) ---\n";
    log << "Engine                   |  Median  |    97.1% CI (Med)   |    IQR  | us/op  | vs Aff\n";
    log << "-------------------------|----------|---------------------|---------|--------|-------\n";
    for (int e = 0; e < E; ++e) {
        double med = meds[e], ci_lo = rates[e][9], ci_hi = rates[e][21];
        double iqr = rates[e][23] - rates[e][7];
        double us_op = (1e6 * (double)nt) / med;
        log << left << setw(25) << defs[e].name
            << "| " << right << setw(8) << fixed << setprecision(1) << med
            << " | [" << setw(8) << ci_lo << ", " << setw(8) << ci_hi << "]"
            << " | " << setw(7) << iqr
            << " | " << setw(6) << setprecision(1) << us_op
            << " | " << setw(5) << setprecision(2) << (med / aff_med) << "x\n";
    }
    if (sink.load() == 0xDEAD) cout << "";
}

int main() {
    DualLog log;
    g_has_feat_dit = detect_arm64_dit();
    int hw_cores = (int)thread::hardware_concurrency();
    if (hw_cores <= 0) hw_cores = 8;

#ifdef __linux__
    cpu_set_t orig_mask;
    CPU_ZERO(&orig_mask);
    sched_getaffinity(0, sizeof(orig_mask), &orig_mask);
#endif

    init_g_win4_table();
    string model = read_cmd_line("getprop ro.product.model");
    string soc   = read_cmd_line("getprop ro.soc.model");

    log << "================================================================================================\n";
    log << " SECP256K1 HARDENED CT JACOBIAN ECDSA ENGINE (VALUE-BARRIER + ARM64 FEAT_DIT + HEDGED RFC 6979)\n";
    log << " Concept DOI: 10.5281/zenodo.24964109 | G_WIN4_TABLE: " << sizeof(G_WIN4_TABLE) << " bytes\n";
    log << " Timestamp: " << now_timestamp() << " | HW threads: " << hw_cores
#if defined(__aarch64__)
        << " | Arch: ARM64 | FEAT_DIT: " << (g_has_feat_dit ? "ENABLED" : "UNAVAILABLE") << "\n";
#else
        << " | Arch: x86-64 / Generic | FEAT_DIT: N/A\n";
#endif
    if (!model.empty() || !soc.empty())
        log << " Device: " << model << " | SoC: " << soc << "\n";
    log << "================================================================================================\n";

    if (!run_crypto_selftests(log)) {
        log << " [FATAL] Cryptographic self-test FAILED. Aborting.\n";
        return 1;
    }

    uint8_t master_phys_seed[32];
    auto ts0 = high_resolution_clock::now();
    HealthGateResult hg = harvest_physical_seed256(0, master_phys_seed, PRIV_B_FAST_SAMPLES_2X);
    double seed_ms = duration<double, milli>(high_resolution_clock::now() - ts0).count();
    log << " [5] Mode 1 Physical Seed (" << PRIV_B_FAST_SAMPLES_2X << " samples, RCT/APT="
        << (hg.passed ? "PASS" : "WARN") << ", max_run=" << hg.rct_max_run
        << ", max_apt=" << hg.apt_max_count << "/512): "
        << fixed << setprecision(2) << seed_ms << " ms (seed redacted)\n";

    // Component microbenchmarks on dedicated Core 7 thread (does not alter main affinity)
    run_component_microbench(log, hw_cores >= 8 ? 7 : -1);

    // Per-core + 8-thread ECDSA throughput
    log << "\n[B] COMPLETE ECDSA SIGNING & VERIFICATION BENCHMARK (ops/sec)\n";
    vector<pair<int, string>> cores = {
        {0, "1-THREAD PINNED CORE 0"},
        {4, "1-THREAD PINNED CORE 4"},
        {7, "1-THREAD PINNED CORE 7"}
    };
    for (auto& kv : cores) {
        if (kv.first < hw_cores) run_ecdsa_suite(log, 1, kv.first, kv.second, master_phys_seed);
    }

#ifdef __linux__
    sched_setaffinity(0, sizeof(orig_mask), &orig_mask);
    cpu_set_t cur_mask; CPU_ZERO(&cur_mask);
    sched_getaffinity(0, sizeof(cur_mask), &cur_mask);
    log << "\n Available CPUs for 8-thread aggregate: " << CPU_COUNT(&cur_mask) << "\n";
#endif
    run_ecdsa_suite(log, NUM_THREADS, -1, "8-THREAD AGGREGATE (All Cores)", master_phys_seed);

    secure_zero(master_phys_seed, sizeof(master_phys_seed));
    log << "================================================================================================\n";
    log << " Saved logs to: results_bc8j_hardened.txt\n";
    log.flush_to_file("results_bc8j_hardened.txt");
    return 0;
}
