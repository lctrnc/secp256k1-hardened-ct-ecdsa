// ============================================================================
// SECP256K1 BRANCHLESS JACOBIAN ECDSA — DUDECT TIMING LEAKAGE AUDIT SUITE
// Author: Andres Sebastian Pirolo (ORCID: 0009-0004-3899-1222)
// Concept DOI: 10.5281/zenodo.24964109
// License: PolyForm Noncommercial License 1.0.0
//
// Methodology: Reparaz, Balasch, Verbauwhede (DATE 2017) "Dude, is my code
// constant time?" — randomly interleaved two-class Welch's t-test with
// multi-percentile upper-tail cropping (rejecting OS preemption spikes).
//
// Tests executed (pinned to a single core to minimize heterogeneous noise):
//  [T0] POSITIVE CONTROL: Variable-time Jacobian (MUST DETECT LEAK, |t|>>4.5)
//  [T1] BL-4b Scalar Mul: Fixed scalar vs. Random 256-bit scalars
//  [T2] BL-4b Minerva Stress: 128 leading zero bits vs. Full-width scalars
//  [T3] BL-4b Sparsity Stress: 48 zero nibbles vs. Dense (no zero nibbles)
//  [T4] BL-DAA Minerva Stress: 128 leading zero bits vs. Full-width scalars
//  [T5] Full ECDSA Sign (BL-4b, RFC 6979 + sc_inv_ct + low-S + secure_zero):
//       Fixed (priv, hash) vs. Random (priv, hash)
//
// Compile:
//   g++ -O3 -std=c++17 bc8j_dudect.cpp -o bc8j_dudect && ./bc8j_dudect
// ============================================================================
#include <iostream>
#include <vector>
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
#endif

using namespace std;
using namespace chrono;

#ifndef DUDECT_SAMPLES_PER_CLASS
#define DUDECT_SAMPLES_PER_CLASS 20000
#endif
#ifndef DUDECT_PIN_CORE
#define DUDECT_PIN_CORE 4
#endif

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

static inline uint64_t hw_ticks() noexcept {
#if defined(__aarch64__)
    uint64_t v; asm volatile("isb\n\tmrs %0, cntvct_el0" : "=r"(v) :: "memory"); return v;
#elif defined(__x86_64__)
    unsigned lo, hi; __asm__ __volatile__("lfence\n\trdtsc" : "=a"(lo), "=d"(hi) :: "memory");
    return ((uint64_t)hi << 32) | lo;
#else
    return (uint64_t)high_resolution_clock::now().time_since_epoch().count();
#endif
}

static inline uint64_t hw_freq_hz() noexcept {
#if defined(__aarch64__)
    uint64_t f; asm volatile("mrs %0, cntfrq_el0" : "=r"(f)); return f;
#else
    return 0;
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
// 1. SHA-256 & HMAC-SHA256 (FIPS 180-4 / RFC 2104)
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

// ============================================================================
// 2. SECP256K1 BRANCHLESS ARITHMETIC (IDENTICAL TO bc8j_ecdsa_v3.cpp)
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
static inline uint64_t u256_is_zero_ct(const U256& a) noexcept {
    uint64_t x = a.d[0] | a.d[1] | a.d[2] | a.d[3];
    return 1ULL ^ ((x | (0ULL - x)) >> 63);
}
static inline bool u256_eq(const U256& a, const U256& b) noexcept {
    return ((a.d[0]^b.d[0]) | (a.d[1]^b.d[1]) | (a.d[2]^b.d[2]) | (a.d[3]^b.d[3])) == 0;
}
static inline void u256_cmov(U256& r, const U256& a, uint64_t flag) noexcept {
    uint64_t mask = 0ULL - (flag & 1ULL);
    for (int i = 0; i < 4; ++i) r.d[i] = (r.d[i] & ~mask) | (a.d[i] & mask);
}
static inline uint64_t u256_add_raw(U256& r, const U256& a, const U256& b) noexcept {
    __uint128_t c = 0;
    for (int i = 0; i < 4; ++i) { c = (__uint128_t)a.d[i] + b.d[i] + c; r.d[i] = (uint64_t)c; c >>= 64; }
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
    uint64_t s[5]; __uint128_t c = 0;
    for (int i = 0; i < 4; ++i) { c += (__uint128_t)t[i] + (__uint128_t)t[i+4]*SECP_K; s[i]=(uint64_t)c; c>>=64; }
    s[4] = (uint64_t)c;
    __uint128_t hi = (__uint128_t)s[4] * SECP_K;
    c = (__uint128_t)s[0] + (uint64_t)hi; r.d[0]=(uint64_t)c; c>>=64;
    c += (__uint128_t)s[1] + (uint64_t)(hi>>64); r.d[1]=(uint64_t)c; c>>=64;
    c += (__uint128_t)s[2]; r.d[2]=(uint64_t)c; c>>=64;
    c += (__uint128_t)s[3]; r.d[3]=(uint64_t)c; c>>=64;
    uint64_t carry = (uint64_t)c;
    U256 k_add = {{ SECP_K & (0ULL - carry), 0ULL, 0ULL, 0ULL }};
    u256_add_raw(r, r, k_add);
    U256 sub; uint64_t bw = u256_sub_raw(sub, r, SECP_P);
    u256_cmov(r, sub, 1ULL ^ bw);
}
static inline void fe_mul(U256& r, const U256& a, const U256& b) noexcept {
    uint64_t t[8] = {};
    for (int i = 0; i < 4; ++i) {
        __uint128_t c = 0;
        for (int j = 0; j < 4; ++j) { c += (__uint128_t)a.d[i]*b.d[j] + t[i+j]; t[i+j]=(uint64_t)c; c>>=64; }
        t[i+4] = (uint64_t)c;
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
    U256 dummy; uint64_t is_high = u256_sub_raw(dummy, SECP_N_HALF, s);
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

struct AffinePt { U256 x, y; bool inf = true; };
struct AffXY    { U256 x, y; };
struct JacPt    { U256 X, Y, Z; uint64_t inf = 1; };

static inline void jac_cmov(JacPt& r, const JacPt& a, uint64_t flag) noexcept {
    u256_cmov(r.X, a.X, flag); u256_cmov(r.Y, a.Y, flag); u256_cmov(r.Z, a.Z, flag);
    uint64_t m = 0ULL - (flag & 1ULL); r.inf = (r.inf & ~m) | (a.inf & m);
}
static inline void affxy_cmov(AffXY& r, const AffXY& a, uint64_t flag) noexcept {
    u256_cmov(r.x, a.x, flag); u256_cmov(r.y, a.y, flag);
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
    uint64_t out_inf = p.inf | u256_is_zero_ct(p.Y);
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
static void jac_to_affine(AffinePt& r, const JacPt& p, bool use_ct_fermat) noexcept {
    U256 zi, zi2, zi3;
    if (use_ct_fermat) fe_inv_ct_fermat(zi, p.Z);
    else               fe_inv_var_gcd(zi, p.Z);
    fe_sqr(zi2, zi); fe_mul(zi3, zi2, zi);
    fe_mul(r.x, p.X, zi2); fe_mul(r.y, p.Y, zi3);
    r.inf = (bool)(p.inf | u256_is_zero_ct(p.Z));
}

alignas(64) static AffXY G_WIN4_TABLE[16];
static_assert(sizeof(G_WIN4_TABLE) == 1024, "G_WIN4_TABLE must be 1,024 bytes");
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
    JacPt acc = {{{0}},{{1}},{{0}},1};
    for (int i = 255; i >= 0; --i) {
        jac_double_ct(acc, acc);
        JacPt added; jac_add_mixed_ct(added, acc, base);
        jac_cmov(acc, added, (k.d[i >> 6] >> (i & 63)) & 1ULL);
    }
    jac_to_affine(r, acc, true);
}
static void scalar_mul_g_ct_win4(AffinePt& r, const U256& k) noexcept {
    JacPt acc = {{{0}},{{1}},{{0}},1};
    for (int w = 63; w >= 0; --w) {
        jac_double_ct(acc, acc); jac_double_ct(acc, acc);
        jac_double_ct(acc, acc); jac_double_ct(acc, acc);
        uint32_t nib = (uint32_t)((k.d[w >> 4] >> ((w & 15) * 4)) & 0xFULL);
        AffXY sel = G_WIN4_TABLE[0];
        for (uint32_t j = 1; j < 16; ++j) {
            uint64_t eq = 1ULL ^ (((uint64_t)(nib ^ j) | (0ULL - (uint64_t)(nib ^ j))) >> 63);
            affxy_cmov(sel, G_WIN4_TABLE[j], eq);
        }
        JacPt added; jac_add_mixed_ct(added, acc, sel);
        uint64_t nz = ((uint64_t)nib | (0ULL - (uint64_t)nib)) >> 63;
        jac_cmov(acc, added, nz);
    }
    jac_to_affine(r, acc, true);
}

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
static bool ecdsa_sign_bl4b(EcdsaSig& sig, const U256& priv, const uint8_t msg_hash[32],
                            const uint8_t* aux32 = nullptr) noexcept {
    if (u256_is_zero_ct(priv) || u256_cmp(priv, SECP_N) >= 0) return false;
    U256 z; u256_from_be(z, msg_hash); sc_reduce_once(z);
    Rfc6979State drbg; drbg.init(priv, msg_hash, aux32);
    U256 k, r, rd, num, kinv, s;
    for (int attempt = 0; attempt < 16; ++attempt) {
        drbg.next_k(k);
        AffinePt R; scalar_mul_g_ct_win4(R, k);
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

// ============================================================================
// 3. DUDECT WELCH'S T-TEST HARNESS (REPARAZ ET AL., DATE 2017)
// ============================================================================
struct Welford {
    double n = 0.0, mean = 0.0, m2 = 0.0;
    inline void push(double x) noexcept {
        n += 1.0;
        double d = x - mean;
        mean += d / n;
        m2 += d * (x - mean);
    }
    inline double var() const noexcept { return (n > 1.0) ? (m2 / (n - 1.0)) : 0.0; }
};

static double welch_t(const Welford& a, const Welford& b) noexcept {
    if (a.n < 2.0 || b.n < 2.0) return 0.0;
    double denom = sqrt(a.var() / a.n + b.var() / b.n);
    if (denom == 0.0) return 0.0;
    return (a.mean - b.mean) / denom;
}

static U256 rand_scalar(mt19937_64& rng) {
    U256 k;
    do {
        k.d[0] = rng(); k.d[1] = rng(); k.d[2] = rng(); k.d[3] = rng();
    } while (u256_is_zero_ct(k) || u256_cmp(k, SECP_N) >= 0);
    return k;
}

struct DudectResult {
    double t_raw;
    double max_abs_t_cropped;
    double mean0_ticks, mean1_ticks;
    double worst_pct;
};

template <typename Fn0, typename Fn1>
static DudectResult run_dudect_test(DualLog& log, const string& title, size_t n_per_class,
                                    mt19937_64& rng, Fn0&& fn0, Fn1&& fn1, bool expect_leak = false) {
    const size_t total = 2 * n_per_class;
    vector<uint8_t> cls(total);
    for (size_t i = 0; i < n_per_class; ++i) { cls[2*i] = 0; cls[2*i+1] = 1; }
    shuffle(cls.begin(), cls.end(), rng);

    // Warmup
    for (size_t i = 0; i < 200; ++i) { fn0(i % n_per_class); fn1(i % n_per_class); }

    vector<uint64_t> ticks(total);
    size_t idx0 = 0, idx1 = 0;
    for (size_t i = 0; i < total; ++i) {
        if (cls[i] == 0) {
            size_t j = idx0++;
            uint64_t t0 = hw_ticks();
            fn0(j);
            uint64_t t1 = hw_ticks();
            ticks[i] = t1 - t0;
        } else {
            size_t j = idx1++;
            uint64_t t0 = hw_ticks();
            fn1(j);
            uint64_t t1 = hw_ticks();
            ticks[i] = t1 - t0;
        }
    }

    // Compute upper-tail crop thresholds on combined distribution (Reparaz et al. 2017)
    vector<uint64_t> sorted_all = ticks;
    sort(sorted_all.begin(), sorted_all.end());

    const double pcts[] = { 0.50, 0.75, 0.90, 0.95, 0.99, 1.00 };
    double max_abs_t = 0.0, t_raw = 0.0, worst_pct = 1.00;
    double m0_95 = 0.0, m1_95 = 0.0;

    for (double p : pcts) {
        size_t cutoff_idx = min(total - 1, (size_t)(p * (double)(total - 1)));
        uint64_t cutoff = sorted_all[cutoff_idx];
        Welford w0, w1;
        for (size_t i = 0; i < total; ++i) {
            if (ticks[i] <= cutoff) {
                if (cls[i] == 0) w0.push((double)ticks[i]);
                else             w1.push((double)ticks[i]);
            }
        }
        double tv = welch_t(w0, w1);
        if (p == 1.00) t_raw = tv;
        if (p == 0.95) { m0_95 = w0.mean; m1_95 = w1.mean; }
        if (fabs(tv) > max_abs_t) { max_abs_t = fabs(tv); worst_pct = p; }
    }

    bool leaked = (max_abs_t > 4.5);
    string verdict = expect_leak ? (leaked ? "LEAK DETECTED (Control OK)" : "NO LEAK (Control FAIL!)")
                                 : (leaked ? "LEAK DETECTED (FAIL)"       : "NO LEAK DETECTED (PASS)");

    log << left << setw(38) << title
        << " | max|t|=" << right << setw(7) << fixed << setprecision(2) << max_abs_t
        << " (p" << setw(3) << (int)(worst_pct * 100) << ")"
        << " | raw t=" << setw(7) << setprecision(2) << t_raw
        << " | m0/m1(p95)=" << setw(6) << setprecision(1) << m0_95
        << "/" << setw(6) << m1_95
        << " | " << verdict << "\n";

    return { t_raw, max_abs_t, m0_95, m1_95, worst_pct };
}

int main() {
    DualLog log;
    init_g_win4_table();

    bool pinned = pin_current_thread(DUDECT_PIN_CORE);
    string model = read_cmd_line("getprop ro.product.model");
    string soc   = read_cmd_line("getprop ro.soc.model");
    uint64_t freq = hw_freq_hz();

    log << "================================================================================================================\n";
    log << " SECP256K1 BRANCHLESS JACOBIAN ECDSA — DUDECT TIMING LEAKAGE AUDIT (Reparaz et al., DATE 2017)\n";
    log << " Concept DOI: 10.5281/zenodo.24964109 | Samples/class: " << DUDECT_SAMPLES_PER_CLASS
        << " (" << (2 * DUDECT_SAMPLES_PER_CLASS) << " interleaved traces/test)\n";
    log << " Timestamp: " << now_timestamp()
        << " | Pinned Core: " << DUDECT_PIN_CORE << (pinned ? " (OK)" : " (not pinned)")
        << " | Timer freq: " << freq << " Hz\n";
    if (!model.empty() || !soc.empty())
        log << " Device: " << model << " | SoC: " << soc << "\n";
    log << " Threshold: |t| <= 4.5 => no statistically detectable leakage at N=" << DUDECT_SAMPLES_PER_CLASS << "/class\n";
    log << "================================================================================================================\n";

    const size_t N = DUDECT_SAMPLES_PER_CLASS;
    mt19937_64 rng(20261208ULL);

    // Pre-generate all inputs so RNG overhead never enters timing measurements
    U256 k_fixed = {{0x9A8B7C6D5E4F3A2BULL, 0x1F2E3D4C5B6A7988ULL, 0xFEDCBA9876543211ULL, 0xABCDEF1234567899ULL}};
    vector<U256> k_rand(N), k_lead0(N), k_full_msb(N), k_sparse(N), k_dense(N);
    vector<U256> priv_rand(N);
    vector<uint8_t> hash_rand(N * 32), aux_rand(N * 32);

    for (size_t i = 0; i < N; ++i) {
        k_rand[i] = rand_scalar(rng);

        // 128 leading zero bits (32 zero nibbles)
        k_lead0[i] = {{ rng() | 1ULL, rng(), 0ULL, 0ULL }};

        // Full-width 256-bit (top nibble >= 8, < N)
        k_full_msb[i] = rand_scalar(rng);
        k_full_msb[i].d[3] |= 0x8000000000000000ULL;
        if (u256_cmp(k_full_msb[i], SECP_N) >= 0) k_full_msb[i].d[3] &= 0xEFFFFFFFFFFFFFFFULL;

        // 48 zero nibbles (only 16 non-zero nibbles)
        k_sparse[i] = {{ 0ULL, 0ULL, 0ULL, (rng() & 0x7FFFFFFFFFFFFFFFULL) | 0x1111111111111111ULL }};

        // Dense (every nibble in 1..15, zero nibbles replaced by 1)
        U256 d = rand_scalar(rng);
        for (int limb = 0; limb < 4; ++limb) {
            uint64_t v = d.d[limb];
            for (int nb = 0; nb < 16; ++nb) {
                if (((v >> (nb * 4)) & 0xFULL) == 0ULL) v |= (1ULL << (nb * 4));
            }
            d.d[limb] = v;
        }
        if (u256_cmp(d, SECP_N) >= 0) d.d[3] = (d.d[3] & 0x0FFFFFFFFFFFFFFFULL) | 0x7000000000000000ULL;
        k_dense[i] = d;

        priv_rand[i] = rand_scalar(rng);
        for (int b = 0; b < 32; ++b) {
            hash_rand[i*32 + b] = (uint8_t)(rng() & 0xFF);
            aux_rand[i*32 + b]  = (uint8_t)(rng() & 0xFF);
        }
    }

    uint8_t hash_fixed[32] = {0x11,0x22,0x33,0x44,0x55,0x66,0x77,0x88,0x99,0xaa,0xbb,0xcc,0xdd,0xee,0xff,0x01,
                              0x10,0x20,0x30,0x40,0x50,0x60,0x70,0x80,0x90,0xa0,0xb0,0xc0,0xd0,0xe0,0xf0,0x02};
    uint8_t aux_fixed[32]  = {0xa1,0xb2,0xc3,0xd4,0xe5,0xf6,0x07,0x18,0x29,0x3a,0x4b,0x5c,0x6d,0x7e,0x8f,0x90,
                              0x0f,0x1e,0x2d,0x3c,0x4b,0x5a,0x69,0x78,0x87,0x96,0xa5,0xb4,0xc3,0xd2,0xe1,0xf0};

    AffXY G_xy = { SECP_GX, SECP_GY };
    volatile uint64_t sink = 0;

    // [T0] Positive Control: Variable-time Jacobian (128 leading zeros vs full width) — MUST LEAK
    run_dudect_test(log, "[T0] Control: JacVar (128-z0 vs full)", N / 4, rng,
        [&](size_t j) { AffinePt R; scalar_mul_jac_vartime(R, k_lead0[j], G_xy); sink ^= R.x.d[0]; },
        [&](size_t j) { AffinePt R; scalar_mul_jac_vartime(R, k_full_msb[j], G_xy); sink ^= R.x.d[0]; },
        true);

    // [T1] BL-4b: Fixed vs Random 256-bit scalar
    run_dudect_test(log, "[T1] BL-4b: Fixed vs Random scalar", N, rng,
        [&](size_t)   { AffinePt R; scalar_mul_g_ct_win4(R, k_fixed); sink ^= R.x.d[0]; },
        [&](size_t j) { AffinePt R; scalar_mul_g_ct_win4(R, k_rand[j]); sink ^= R.x.d[0]; });

    // [T2] BL-4b: Minerva/TPM-Fail stress (128 leading zero bits vs full-width)
    run_dudect_test(log, "[T2] BL-4b: 128-lead-zero vs Full", N, rng,
        [&](size_t j) { AffinePt R; scalar_mul_g_ct_win4(R, k_lead0[j]); sink ^= R.x.d[0]; },
        [&](size_t j) { AffinePt R; scalar_mul_g_ct_win4(R, k_full_msb[j]); sink ^= R.x.d[0]; });

    // [T3] BL-4b: Sparsity stress (48 zero nibbles vs dense)
    run_dudect_test(log, "[T3] BL-4b: 48-zero-nib vs Dense", N, rng,
        [&](size_t j) { AffinePt R; scalar_mul_g_ct_win4(R, k_sparse[j]); sink ^= R.x.d[0]; },
        [&](size_t j) { AffinePt R; scalar_mul_g_ct_win4(R, k_dense[j]); sink ^= R.x.d[0]; });

    // [T4] BL-DAA: Minerva stress (128 leading zero bits vs full-width)
    run_dudect_test(log, "[T4] BL-DAA: 128-lead-zero vs Full", N / 2, rng,
        [&](size_t j) { AffinePt R; scalar_mul_jac_ct_daa(R, k_lead0[j], G_xy); sink ^= R.x.d[0]; },
        [&](size_t j) { AffinePt R; scalar_mul_jac_ct_daa(R, k_full_msb[j], G_xy); sink ^= R.x.d[0]; });

    // [T5] Full ECDSA Sign (BL-4b + Hedged RFC 6979 + sc_inv_ct + low-S + secure_zero)
    run_dudect_test(log, "[T5] Full Sign (BL-4b): Fix vs Rand", N, rng,
        [&](size_t)   { EcdsaSig s; ecdsa_sign_bl4b(s, k_fixed, hash_fixed, aux_fixed); sink ^= s.r.d[0]; },
        [&](size_t j) { EcdsaSig s; ecdsa_sign_bl4b(s, priv_rand[j], &hash_rand[j*32], &aux_rand[j*32]); sink ^= s.r.d[0]; });

    log << "================================================================================================================\n";
    log << " Saved logs to: results_bc8j_dudect.txt (sink=" << hex << sink << dec << ")\n";
    log.flush_to_file("results_bc8j_dudect.txt");
    return 0;
}
