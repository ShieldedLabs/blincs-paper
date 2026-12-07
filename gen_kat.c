#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Minimal self-contained standard BLAKE3 (v2021-11-02) supporting hash, keyed_hash (any outlen <= 64), and derive_key.
 * Note: gen_kat.c is a deterministic KAT generator and conformance test driver, not a production RNG or key-management library. */
static uint64_t g_b3_compress_calls = 0;

static const uint32_t B3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};
static const uint8_t B3_PERM[16] = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};

enum {
    CHUNK_START         = 1u << 0,
    CHUNK_END           = 1u << 1,
    PARENT              = 1u << 2,
    ROOT                = 1u << 3,
    KEYED_HASH          = 1u << 4,
    DERIVE_KEY_CONTEXT  = 1u << 5,
    DERIVE_KEY_MATERIAL = 1u << 6
};

static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static inline void g_fn(uint32_t s[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7);
}

static void b3_compress(const uint32_t cv[8], const uint32_t m_in[16],
                        uint64_t counter, uint32_t block_len, uint32_t flags,
                        uint32_t out[16]) {
    g_b3_compress_calls++;
    uint32_t s[16] = {
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        B3_IV[0], B3_IV[1], B3_IV[2], B3_IV[3],
        (uint32_t)counter, (uint32_t)(counter >> 32), block_len, flags
    };
    uint32_t m[16], tmp[16];
    memcpy(m, m_in, sizeof(m));
    for (int r = 0; r < 7; r++) {
        g_fn(s, 0,4, 8,12, m[0],  m[1]);  g_fn(s, 1,5, 9,13, m[2],  m[3]);
        g_fn(s, 2,6,10,14, m[4],  m[5]);  g_fn(s, 3,7,11,15, m[6],  m[7]);
        g_fn(s, 0,5,10,15, m[8],  m[9]);  g_fn(s, 1,6,11,12, m[10], m[11]);
        g_fn(s, 2,7, 8,13, m[12], m[13]); g_fn(s, 3,4, 9,14, m[14], m[15]);
        if (r < 6) {
            for (int i = 0; i < 16; i++) tmp[i] = m[B3_PERM[i]];
            memcpy(m, tmp, sizeof(m));
        }
    }
    for (int i = 0; i < 8; i++) {
        out[i]     = s[i] ^ s[i + 8];
        out[i + 8] = s[i + 8] ^ cv[i];
    }
}

static void bytes_to_words(const uint8_t *b, size_t len, uint32_t *w, size_t nwords) {
    uint8_t buf[64];
    memset(buf, 0, sizeof(buf));
    if (len > 0) memcpy(buf, b, len);
    for (size_t i = 0; i < nwords; i++) {
        w[i] = (uint32_t)buf[4*i] | ((uint32_t)buf[4*i+1] << 8)
             | ((uint32_t)buf[4*i+2] << 16) | ((uint32_t)buf[4*i+3] << 24);
    }
}

static void words_to_bytes(const uint32_t *w, uint8_t *out, size_t outlen) {
    for (size_t i = 0; i < outlen; i++) {
        out[i] = (uint8_t)((w[i >> 2] >> ((i & 3) * 8)) & 0xFFu);
    }
}

static void b3_chunk_cv(const uint32_t key[8], const uint8_t *data, size_t len,
                        uint64_t chunk_counter, uint32_t flags, int is_root,
                        uint32_t out16[16]) {
    uint32_t cv[8];
    memcpy(cv, key, 32);
    size_t pos = 0;
    if (len == 0) {
        uint32_t m[16] = {0};
        b3_compress(cv, m, chunk_counter, 0, flags | CHUNK_START | CHUNK_END | (is_root ? ROOT : 0), out16);
        return;
    }
    while (pos < len) {
        size_t take = (len - pos > 64) ? 64 : (len - pos);
        uint32_t fl = flags;
        if (pos == 0) fl |= CHUNK_START;
        if (pos + take == len) fl |= CHUNK_END | (is_root ? ROOT : 0);
        uint32_t m[16];
        bytes_to_words(data + pos, take, m, 16);
        b3_compress(cv, m, chunk_counter, (uint32_t)take, fl, out16);
        memcpy(cv, out16, 32);
        pos += take;
    }
}

static void b3_hash_mode(const uint32_t key[8], const uint8_t *data, size_t len,
                         uint32_t flags, uint8_t *out, size_t outlen) {
    uint32_t out16[16];
    if (len <= 1024) {
        b3_chunk_cv(key, data, len, 0, flags, 1, out16);
        words_to_bytes(out16, out, outlen);
        return;
    }
    uint32_t stack[55][8];
    int sp = 0;
    uint64_t total_chunks = ((uint64_t)(len - 1) / 1024ULL) + 1ULL;
    for (uint64_t c = 0; c < total_chunks; c++) {
        size_t off = (size_t)(c * 1024);
        size_t take = (len - off > 1024) ? 1024 : (len - off);
        b3_chunk_cv(key, data + off, take, c, flags, 0, out16);
        uint32_t cur[8];
        memcpy(cur, out16, 32);
        uint64_t t = c + 1;
        int is_last = (c + 1 == total_chunks);
        while (!is_last && (t & 1u) == 0u) {
            uint32_t m[16];
            memcpy(m, stack[sp - 1], 32);
            memcpy(m + 8, cur, 32);
            sp--;
            b3_compress(key, m, 0, 64, flags | PARENT, out16);
            memcpy(cur, out16, 32);
            t >>= 1;
        }
        memcpy(stack[sp++], cur, 32);
    }
    while (sp > 1) {
        uint32_t m[16];
        memcpy(m, stack[sp - 2], 32);
        memcpy(m + 8, stack[sp - 1], 32);
        sp -= 2;
        uint32_t fl = flags | PARENT | ((sp == 0) ? ROOT : 0);
        b3_compress(key, m, 0, 64, fl, out16);
        if (sp == 0) {
            words_to_bytes(out16, out, outlen);
            return;
        }
        memcpy(stack[sp++], out16, 32);
    }
}

static void b3_keyed_xof(const uint32_t key[8], const uint8_t *in, size_t inlen, uint8_t *out, size_t outlen) {
    b3_hash_mode(key, in, inlen, KEYED_HASH, out, outlen);
}
static void b3_hash_std(const uint8_t *in, size_t inlen, uint8_t out[32]) {
    b3_hash_mode(B3_IV, in, inlen, 0, out, 32);
}
static void b3_derive_key(const char *ctx, const uint8_t *mat, size_t matlen, uint8_t out[32]) {
    uint8_t ctx_key_bytes[32];
    b3_hash_mode(B3_IV, (const uint8_t *)ctx, strlen(ctx), DERIVE_KEY_CONTEXT, ctx_key_bytes, 32);
    uint32_t ctx_key[8];
    bytes_to_words(ctx_key_bytes, 32, ctx_key, 8);
    b3_hash_mode(ctx_key, mat, matlen, DERIVE_KEY_MATERIAL, out, 32);
}
static inline void b3_keyed_1blk(const uint32_t key[8], const uint8_t *in, uint32_t inlen, uint8_t *out, size_t outlen) {
    uint32_t m[16], out16[16];
    bytes_to_words(in, inlen, m, 16);
    b3_compress(key, m, 0, inlen, KEYED_HASH | CHUNK_START | CHUNK_END | ROOT, out16);
    words_to_bytes(out16, out, outlen);
}

/* Minimal standalone SHA-256 (FIPS 180-4) */
static void sha256_hash(const uint8_t *data, size_t len, uint8_t out[32]) {
    static const uint32_t K[64] = {
        0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
        0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
        0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
        0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
        0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
        0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
        0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
        0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
    };
    uint32_t h[8] = {
        0x6a09e667u,0xbb67ae85u,0x3c6ef372u,0xa54ff53au,
        0x510e527fu,0x9b05688cu,0x1f83d9abu,0x5be0cd19u
    };
    uint64_t bitlen = (uint64_t)len * 8ULL;
    size_t padded = ((len + 9 + 63) / 64) * 64;
    uint8_t *buf = (uint8_t *)calloc(padded, 1);
    if (!buf) { fprintf(stderr, "FATAL OOM in sha256_hash\n"); exit(1); }
    if (len > 0) memcpy(buf, data, len);
    buf[len] = 0x80u;
    for (int i = 0; i < 8; i++) buf[padded - 1 - (size_t)i] = (uint8_t)(bitlen >> (8 * i));
    for (size_t off = 0; off < padded; off += 64) {
        uint32_t w[64];
        for (int i = 0; i < 16; i++) {
            const uint8_t *p = buf + off + (size_t)i * 4;
            w[i] = ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | (uint32_t)p[3];
        }
        for (int i = 16; i < 64; i++) {
            uint32_t s0 = rotr32(w[i-15], 7) ^ rotr32(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr32(w[i-2], 17) ^ rotr32(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
        for (int i = 0; i < 64; i++) {
            uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t t1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t t2 = S0 + maj;
            hh=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        }
        h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
    }
    free(buf);
    for (int i = 0; i < 8; i++) {
        out[4*i+0]=(uint8_t)(h[i]>>24); out[4*i+1]=(uint8_t)(h[i]>>16);
        out[4*i+2]=(uint8_t)(h[i]>>8);  out[4*i+3]=(uint8_t)(h[i]&0xFFu);
    }
}

/* ===== Exact 224-bit unsigned integer arithmetic (pure ISO C11, zero overflow on T[L][S] and Q[L-1][S]) ===== */
typedef struct { uint32_t w[7]; } U224;

static inline U224 u224_zero(void) { U224 r = {{0,0,0,0,0,0,0}}; return r; }
static inline U224 u224_one(void)  { U224 r = {{1,0,0,0,0,0,0}}; return r; }

static inline U224 u224_from_le(const uint8_t *b, int nbytes) {
    U224 r = u224_zero();
    for (int i = 0; i < nbytes; i++) {
        r.w[i >> 2] |= ((uint32_t)b[i]) << ((i & 3) * 8);
    }
    return r;
}

static inline U224 u224_add(U224 a, U224 b) {
    U224 r;
    uint64_t c = 0;
    for (int i = 0; i < 7; i++) {
        uint64_t s = (uint64_t)a.w[i] + (uint64_t)b.w[i] + c;
        r.w[i] = (uint32_t)s;
        c = s >> 32;
    }
    return r;
}

static inline U224 u224_sub(U224 a, U224 b) {
    U224 r;
    uint64_t borrow = 0;
    for (int i = 0; i < 7; i++) {
        uint64_t ai = a.w[i];
        uint64_t bi = (uint64_t)b.w[i] + borrow;
        if (ai >= bi) { r.w[i] = (uint32_t)(ai - bi); borrow = 0; }
        else { r.w[i] = (uint32_t)((1ULL << 32) + ai - bi); borrow = 1; }
    }
    return r;
}

static inline int u224_lt(U224 a, U224 b) {
    for (int i = 6; i >= 0; i--) {
        if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
    }
    return 0;
}

static inline int u224_eq(U224 a, U224 b) {
    for (int i = 0; i < 7; i++) if (a.w[i] != b.w[i]) return 0;
    return 1;
}

/* ===== Parameterized Hypercube BLINCS Suite Engine (PID = 0x58..0x5D, 0x5F) ===== */
#define MAX_N    24
#define MAX_L    52
#define MAX_S    270
#define MAX_K    19
#define MAX_SIG  13232

typedef struct {
    const char *suite_name;
    uint8_t pid;
    int nB;           /* 16, 20, or 24 */
    int w_hc;         /* 16 (HC16) or 8 (HC8) */
    int L;            /* 36, 44, 48, or 52 (even) */
    int S_fix;        /* 108, 169, 219, or 270 */
    int k_fors;       /* 12/14/16/15/17/19 */
    int a_fors;       /* 12 (t=4096) or 10 (t=1024) */
    int d_layers;     /* 5 ([7,7,7,7,14]) or 4 ([7,7,7,14]) */
    int H_total;      /* 42 or 35 */
    int fors_soa;     /* 0 (AoS interleaved HT) or 1 (SoA FORS + section-grouped HT) */
    int fold_ternary; /* 0 (binary 48 B) or 1 (3-ary 64 B / final 2-ary 48 B) */
    int has_kdf_vk;   /* 0 (0x58) or 1 (0x59..0x5F) */
    int has_kj;       /* 1 (0x58..0x5A) or 0 (0x5B..0x5F: joint (J, X) := H_SUBSET(K_v; mu)) */
    int hsub_le48;    /* 0 or 1 (0x5A: 5A 05 || le48(J) || K_J(24) || mu(32) = 64 B) */
    size_t v_len;     /* 32, 40, or 48 */
    size_t sig_len;   /* 6480 (0x5F), 6080/8912/12272 (0x5B..0x5D), 6720/9712/13232 (0x58..0x5A) */
    U224 T[MAX_L + 1][MAX_S + 1];
    U224 Q[MAX_L][MAX_S + 1];
} Suite;

static void suite_init(Suite *st, int mode) {
    memset(st, 0, sizeof(*st));
    st->w_hc = 16; st->a_fors = 12; st->d_layers = 5; st->H_total = 42;
    st->fors_soa = 0; st->fold_ternary = 0;
    if (mode == 0) {
        st->suite_name = "BLINCS-BLAKE3-q1e12-128-hc16-7-7-7-7-14";
        st->pid = 0x58u; st->nB = 16; st->L = 36; st->S_fix = 169;
        st->k_fors = 15; st->has_kdf_vk = 0; st->has_kj = 1; st->hsub_le48 = 0; st->v_len = 32; st->sig_len = 6720;
    } else if (mode == 1) {
        st->suite_name = "BLINCS-BLAKE3-q1e12-160-hc16-7-7-7-7-14";
        st->pid = 0x59u; st->nB = 20; st->L = 44; st->S_fix = 219;
        st->k_fors = 17; st->has_kdf_vk = 1; st->has_kj = 1; st->hsub_le48 = 0; st->v_len = 40; st->sig_len = 9712;
    } else if (mode == 2) {
        st->suite_name = "BLINCS-BLAKE3-q1e12-192-hc16-7-7-7-7-14";
        st->pid = 0x5Au; st->nB = 24; st->L = 52; st->S_fix = 270;
        st->k_fors = 19; st->has_kdf_vk = 1; st->has_kj = 1; st->hsub_le48 = 1; st->v_len = 48; st->sig_len = 13232;
    } else if (mode == 3) {
        st->suite_name = "BLINCS-BLAKE3-q1e12-128-hc16-f12-7-7-7-7-14";
        st->pid = 0x5Bu; st->nB = 16; st->L = 36; st->S_fix = 169;
        st->k_fors = 12; st->has_kdf_vk = 1; st->has_kj = 0; st->hsub_le48 = 0; st->v_len = 32; st->sig_len = 6080;
    } else if (mode == 4) {
        st->suite_name = "BLINCS-BLAKE3-q1e12-160-hc16-f14-7-7-7-7-14";
        st->pid = 0x5Cu; st->nB = 20; st->L = 44; st->S_fix = 219;
        st->k_fors = 14; st->has_kdf_vk = 1; st->has_kj = 0; st->hsub_le48 = 0; st->v_len = 40; st->sig_len = 8912;
    } else if (mode == 5) {
        st->suite_name = "BLINCS-BLAKE3-q1e12-192-hc16-f16-7-7-7-7-14";
        st->pid = 0x5Du; st->nB = 24; st->L = 52; st->S_fix = 270;
        st->k_fors = 16; st->has_kdf_vk = 1; st->has_kj = 0; st->hsub_le48 = 0; st->v_len = 48; st->sig_len = 12272;
    } else {
        st->suite_name = "BLINCS-BLAKE3-q1e10-128-hc8-f16a10-soa-t3-7-7-7-14";
        st->pid = 0x5Fu; st->nB = 16; st->w_hc = 8; st->L = 48; st->S_fix = 108;
        st->k_fors = 16; st->a_fors = 10; st->d_layers = 4; st->H_total = 35;
        st->fors_soa = 1; st->fold_ternary = 1;
        st->has_kdf_vk = 1; st->has_kj = 0; st->hsub_le48 = 0; st->v_len = 32; st->sig_len = 6480;
    }
    st->T[0][0] = u224_one();
    for (int c = 1; c <= st->L; c++) {
        U224 acc = u224_zero();
        for (int s = 0; s <= st->S_fix; s++) {
            acc = u224_add(acc, st->T[c - 1][s]);
            if (s >= st->w_hc) acc = u224_sub(acc, st->T[c - 1][s - st->w_hc]);
            st->T[c][s] = acc;
        }
    }
    for (int m = 0; m < st->L; m++) {
        U224 acc = u224_zero();
        for (int s = 0; s <= st->S_fix; s++) {
            acc = u224_add(acc, st->T[m][s]);
            st->Q[m][s] = acc;
        }
    }
    /* Verify |S_{L,w,S}| >= 2^(8*nB) and every T[L-1][s] and Q[0..L-2][s] fits in 8*nB bits (and < 2^127 for 0x5F). */
    U224 two_n = u224_zero();
    two_n.w[st->nB / 4] = 1u;
    U224 cap_row = two_n;
    if (st->pid == 0x5Fu) {
        cap_row = u224_zero();
        cap_row.w[3] = 0x80000000u; /* 2^127 */
    }
    if (u224_lt(st->T[st->L][st->S_fix], two_n)) {
        fprintf(stderr, "FATAL slice size < 2^(8*nB)\n"); exit(1);
    }
    for (int s = 0; s <= st->S_fix; s++) {
        if (!u224_lt(st->T[st->L - 1][s], cap_row)) {
            fprintf(stderr, "FATAL T[L-1][%d] overflow\n", s); exit(1);
        }
        for (int m = 0; m < st->L - 1; m++) {
            if (!u224_lt(st->Q[m][s], cap_row)) {
                fprintf(stderr, "FATAL Q[%d][%d] overflow\n", m, s); exit(1);
            }
        }
    }
}

/* Method 1 (full DP) + Method 2 (in-place 1-row M33 inverse recurrence) + Method 3 (SNARK Rank_Q check) */
static void encode_hc_checked(const Suite *st, const uint8_t *y_bytes, int digits[MAX_L]) {
    U224 y = u224_from_le(y_bytes, st->nB);
    int w = st->w_hc;

    /* Method 1: Full DP table T[m][s] */
    U224 r = y;
    int rem = st->S_fix;
    for (int c = 0; c < st->L; c++) {
        int m = st->L - 1 - c;
        int hi = (rem < w - 1) ? rem : (w - 1);
        int chosen = -1;
        for (int d = 0; d <= hi; d++) {
            U224 cnt = st->T[m][rem - d];
            if (u224_lt(r, cnt)) { chosen = d; break; }
            r = u224_sub(r, cnt);
        }
        if (chosen < 0) { fprintf(stderr, "FATAL Unrank failed\n"); exit(1); }
        digits[c] = chosen;
        rem -= chosen;
    }
    if (rem != 0 || !u224_eq(r, u224_zero())) { fprintf(stderr, "FATAL Unrank postcondition\n"); exit(1); }

    /* Method 2: In-place 1-row inverse recurrence (Cortex-M33 algorithm, starting ONLY from row = T[L-1][0..S]) */
    U224 row[MAX_S + 1];
    memcpy(row, st->T[st->L - 1], (size_t)(st->S_fix + 1) * sizeof(U224));
    U224 r2 = y;
    int rem2 = st->S_fix;
    for (int c = 0; c < st->L; c++) {
        int m = st->L - 1 - c;
        int hi = (rem2 < w - 1) ? rem2 : (w - 1);
        int chosen = -1;
        for (int d = 0; d <= hi; d++) {
            U224 cnt = row[rem2 - d];
            if (u224_lt(r2, cnt)) { chosen = d; break; }
            r2 = u224_sub(r2, cnt);
        }
        if (chosen != digits[c]) { fprintf(stderr, "FATAL 1-row peel mismatch at c=%d\n", c); exit(1); }
        rem2 -= chosen;
        if (m > 0) {
            U224 old_prev = u224_zero();
            for (int s = 0; s <= rem2; s++) {
                U224 old_cur = row[s];
                U224 v = (s >= w) ? u224_add(old_cur, row[s - w]) : old_cur;
                v = u224_sub(v, old_prev);
                row[s] = v;
                old_prev = old_cur;
            }
        }
    }
    if (rem2 != 0 || !u224_eq(r2, u224_zero())) {
        fprintf(stderr, "FATAL 1-row peel postcondition failed\n"); exit(1);
    }

    /* Method 3: SNARK prefix-sum Rank_Q(digits) == y */
    U224 rank = u224_zero();
    int rem3 = st->S_fix;
    int dsum = 0;
    for (int c = 0; c < st->L - 1; c++) {
        int m = st->L - 1 - c;
        U224 diff = u224_sub(st->Q[m][rem3], st->Q[m][rem3 - digits[c]]);
        rank = u224_add(rank, diff);
        rem3 -= digits[c];
        dsum += digits[c];
    }
    dsum += digits[st->L - 1];
    if (dsum != st->S_fix || rem3 != digits[st->L - 1] || !u224_eq(rank, y)) {
        fprintf(stderr, "FATAL SNARK Rank_Q mismatch\n"); exit(1);
    }
}

static inline void put_le32(uint8_t *p, uint32_t v) {
    p[0]=v&0xFFu; p[1]=(v>>8)&0xFFu; p[2]=(v>>16)&0xFFu; p[3]=(v>>24)&0xFFu;
}
static inline void put_le48(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 6; i++) p[i] = (uint8_t)((v >> (8*i)) & 0xFFu);
}
static inline void put_le64(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> (8*i)) & 0xFFu);
}
static inline uint64_t get_le64(const uint8_t *p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v |= ((uint64_t)p[i]) << (8*i);
    return v;
}
static inline void pack_hdr16(uint8_t pid, uint8_t out[16], uint8_t tag, uint8_t a, uint8_t b, uint64_t idx, uint32_t w3) {
    out[0] = pid; out[1] = tag; out[2] = a; out[3] = b;
    put_le64(out + 4, idx);
    put_le32(out + 12, w3);
}
static inline uint32_t pack_hsubset(const Suite *st, uint8_t out[64], uint64_t J,
                                    const uint8_t *kj, const uint8_t *mu) {
    memset(out, 0, 64);
    out[0] = st->pid;
    out[1] = 0x05;
    if (!st->has_kj) {
        /* 0x5B..0x5D joint finalizer: PID || 05 || 0^30 || mu(32) = 64 B */
        memcpy(out + 32, mu, 32);
        return 64u;
    } else if (st->hsub_le48) {
        put_le48(out + 2, J);
        memcpy(out + 8, kj, (size_t)st->nB);
        memcpy(out + 8 + st->nB, mu, 32);
        return (uint32_t)(8 + st->nB + 32);
    } else {
        put_le64(out + 4, J);
        memcpy(out + 12, kj, (size_t)st->nB);
        memcpy(out + 12 + st->nB, mu, 32);
        return (uint32_t)(12 + st->nB + 32);
    }
}

static void fold_nodes(const Suite *st, const uint32_t P[8], uint8_t tag, uint8_t lbyte, uint64_t idx,
                       const uint8_t *leaves, int count, uint8_t *root_out) {
    uint8_t cur[MAX_L][MAX_N], nxt[MAX_L][MAX_N];
    for (int i = 0; i < count; i++) memcpy(cur[i], leaves + (size_t)i * (size_t)st->nB, (size_t)st->nB);
    int n = count, h = 0;
    uint8_t buf[64];
    if (st->fold_ternary) {
        while (n > 1) {
            int m = 0;
            if (n >= 3) {
                int triples = n / 3;
                for (int u = 0; u < triples; u++) {
                    pack_hdr16(st->pid, buf, tag, lbyte, (uint8_t)h, idx, (uint32_t)u);
                    memcpy(buf + 16,              cur[3 * u],     (size_t)st->nB);
                    memcpy(buf + 16 + st->nB,     cur[3 * u + 1], (size_t)st->nB);
                    memcpy(buf + 16 + 2 * st->nB, cur[3 * u + 2], (size_t)st->nB);
                    b3_keyed_1blk(P, buf, (uint32_t)(16 + 3 * st->nB), nxt[m++], (size_t)st->nB);
                }
                for (int r = 3 * triples; r < n; r++) {
                    memcpy(nxt[m++], cur[r], (size_t)st->nB);
                }
            } else {
                pack_hdr16(st->pid, buf, tag, lbyte, (uint8_t)h, idx, 0u);
                memcpy(buf + 16,          cur[0], (size_t)st->nB);
                memcpy(buf + 16 + st->nB, cur[1], (size_t)st->nB);
                b3_keyed_1blk(P, buf, (uint32_t)(16 + 2 * st->nB), nxt[m++], (size_t)st->nB);
            }
            for (int i = 0; i < m; i++) memcpy(cur[i], nxt[i], (size_t)st->nB);
            n = m;
            h++;
        }
        memcpy(root_out, cur[0], (size_t)st->nB);
        return;
    }
    uint32_t inlen = (uint32_t)(16 + 2 * st->nB);
    while (n > 1) {
        int m = 0;
        for (int k = 0; k + 1 < n; k += 2) {
            pack_hdr16(st->pid, buf, tag, lbyte, (uint8_t)h, idx, (uint32_t)m);
            memcpy(buf + 16, cur[k], (size_t)st->nB);
            memcpy(buf + 16 + st->nB, cur[k + 1], (size_t)st->nB);
            b3_keyed_1blk(P, buf, inlen, nxt[m], (size_t)st->nB);
            m++;
        }
        if (n & 1) {
            memcpy(nxt[m], cur[n - 1], (size_t)st->nB);
            m++;
        }
        for (int i = 0; i < m; i++) memcpy(cur[i], nxt[i], (size_t)st->nB);
        n = m;
        h++;
    }
    memcpy(root_out, cur[0], (size_t)st->nB);
}

static void wots_pk_and_sign(const Suite *st, const uint32_t S[8], const uint32_t P[8],
                             uint8_t l, uint64_t i,
                             const uint8_t *msg_opt, uint8_t *sig_out_opt, uint8_t *out_pk) {
    int digits[MAX_L];
    int max_p = st->w_hc - 1;
    if (msg_opt && sig_out_opt) encode_hc_checked(st, msg_opt, digits);
    uint8_t endpoints[MAX_L][MAX_N], hdr[16], pairbuf[48], cbuf[40];
    uint32_t c_inlen = (uint32_t)(16 + st->nB);
    for (int pair = 0; pair < st->L / 2; pair++) {
        pack_hdr16(st->pid, hdr, 0x01, l, 1, i, (uint32_t)pair);
        b3_keyed_1blk(S, hdr, 16, pairbuf, (size_t)(2 * st->nB));
        for (int half = 0; half < 2; half++) {
            int c = 2 * pair + half;
            uint8_t z[MAX_N];
            memcpy(z, pairbuf + (size_t)(half * st->nB), (size_t)st->nB);
            int cut = (msg_opt && sig_out_opt) ? (max_p - digits[c]) : -1;
            if (cut == 0) memcpy(sig_out_opt + (size_t)(c * st->nB), z, (size_t)st->nB);
            for (int p = 0; p < max_p; p++) {
                pack_hdr16(st->pid, cbuf, 0x07, l, (uint8_t)c, i, (uint32_t)p);
                memcpy(cbuf + 16, z, (size_t)st->nB);
                b3_keyed_1blk(P, cbuf, c_inlen, z, (size_t)st->nB);
                if (p + 1 == cut) memcpy(sig_out_opt + (size_t)(c * st->nB), z, (size_t)st->nB);
            }
            memcpy(endpoints[c], z, (size_t)st->nB);
        }
    }
    uint8_t flat[MAX_L * MAX_N];
    for (int c = 0; c < st->L; c++) memcpy(flat + (size_t)(c * st->nB), endpoints[c], (size_t)st->nB);
    fold_nodes(st, P, 0x08, l, i, flat, st->L, out_pk);
}

static void wots_sign(const Suite *st, const uint32_t S[8], const uint32_t P[8],
                      uint8_t l, uint64_t i, const uint8_t *msg, uint8_t *sig_out) {
    int digits[MAX_L];
    int max_p = st->w_hc - 1;
    encode_hc_checked(st, msg, digits);
    uint8_t hdr[16], pairbuf[48], cbuf[40];
    uint32_t c_inlen = (uint32_t)(16 + st->nB);
    for (int pair = 0; pair < st->L / 2; pair++) {
        pack_hdr16(st->pid, hdr, 0x01, l, 1, i, (uint32_t)pair);
        b3_keyed_1blk(S, hdr, 16, pairbuf, (size_t)(2 * st->nB));
        for (int half = 0; half < 2; half++) {
            int c = 2 * pair + half;
            uint8_t z[MAX_N];
            memcpy(z, pairbuf + (size_t)(half * st->nB), (size_t)st->nB);
            int steps = max_p - digits[c];
            for (int p = 0; p < steps; p++) {
                pack_hdr16(st->pid, cbuf, 0x07, l, (uint8_t)c, i, (uint32_t)p);
                memcpy(cbuf + 16, z, (size_t)st->nB);
                b3_keyed_1blk(P, cbuf, c_inlen, z, (size_t)st->nB);
            }
            memcpy(sig_out + (size_t)(c * st->nB), z, (size_t)st->nB);
        }
    }
}

static void wots_verify_pk(const Suite *st, const uint32_t P[8], uint8_t l, uint64_t i,
                           const uint8_t *msg, const uint8_t *sig_in, uint8_t *out_pk, int *steps_out) {
    int digits[MAX_L];
    int max_p = st->w_hc - 1;
    encode_hc_checked(st, msg, digits);
    if (steps_out) *steps_out = st->S_fix;
    uint8_t flat[MAX_L * MAX_N], cbuf[40];
    uint32_t c_inlen = (uint32_t)(16 + st->nB);
    for (int c = 0; c < st->L; c++) {
        uint8_t z[MAX_N];
        memcpy(z, sig_in + (size_t)(c * st->nB), (size_t)st->nB);
        int start = max_p - digits[c];
        for (int p = start; p < max_p; p++) {
            pack_hdr16(st->pid, cbuf, 0x07, l, (uint8_t)c, i, (uint32_t)p);
            memcpy(cbuf + 16, z, (size_t)st->nB);
            b3_keyed_1blk(P, cbuf, c_inlen, z, (size_t)st->nB);
        }
        memcpy(flat + (size_t)(c * st->nB), z, (size_t)st->nB);
    }
    fold_nodes(st, P, 0x08, l, i, flat, st->L, out_pk);
}

static void climb_merkle(const Suite *st, const uint32_t P[8], uint8_t lbyte, uint64_t tree_id,
                         uint32_t start_idx, int height, const uint8_t *leaf,
                         const uint8_t *auth, uint8_t *root_out) {
    uint8_t cur[MAX_N], buf[64];
    memcpy(cur, leaf, (size_t)st->nB);
    uint32_t inlen = (uint32_t)(16 + 2 * st->nB);
    for (int h = 0; h < height; h++) {
        uint32_t u = start_idx >> (h + 1);
        int bit = (int)((start_idx >> h) & 1u);
        pack_hdr16(st->pid, buf, 0x09, lbyte, (uint8_t)h, tree_id, u);
        if (bit == 0) {
            memcpy(buf + 16, cur, (size_t)st->nB);
            memcpy(buf + 16 + st->nB, auth + (size_t)(h * st->nB), (size_t)st->nB);
        } else {
            memcpy(buf + 16, auth + (size_t)(h * st->nB), (size_t)st->nB);
            memcpy(buf + 16 + st->nB, cur, (size_t)st->nB);
        }
        b3_keyed_1blk(P, buf, inlen, cur, (size_t)st->nB);
    }
    memcpy(root_out, cur, (size_t)st->nB);
}

static void build_sub_tree(const Suite *st, const uint32_t P[8], uint8_t lbyte, uint64_t tree_id,
                           uint32_t base_g, int height, const uint8_t *leaves,
                           uint32_t active_local, uint8_t *auth_out, uint8_t *root_out) {
    int n = 1 << height;
    uint8_t *cur = (uint8_t *)malloc((size_t)n * (size_t)st->nB);
    uint8_t *nxt = (uint8_t *)malloc((size_t)(n / 2) * (size_t)st->nB);
    if (!cur || !nxt) { fprintf(stderr, "FATAL OOM in build_sub_tree\n"); exit(1); }
    memcpy(cur, leaves, (size_t)n * (size_t)st->nB);
    uint8_t buf[64];
    uint32_t inlen = (uint32_t)(16 + 2 * st->nB);
    for (int h = 0; h < height; h++) {
        if (auth_out) {
            uint32_t sib = (active_local >> h) ^ 1u;
            memcpy(auth_out + (size_t)(h * st->nB), cur + (size_t)sib * (size_t)st->nB, (size_t)st->nB);
        }
        int half = n >> 1;
        uint32_t parent_base = base_g >> (h + 1);
        for (int u = 0; u < half; u++) {
            pack_hdr16(st->pid, buf, 0x09, lbyte, (uint8_t)h, tree_id, parent_base + (uint32_t)u);
            memcpy(buf + 16, cur + (size_t)(2*u) * (size_t)st->nB, (size_t)st->nB);
            memcpy(buf + 16 + st->nB, cur + (size_t)(2*u + 1) * (size_t)st->nB, (size_t)st->nB);
            b3_keyed_1blk(P, buf, inlen, nxt + (size_t)u * (size_t)st->nB, (size_t)st->nB);
        }
        memcpy(cur, nxt, (size_t)half * (size_t)st->nB);
        n = half;
    }
    memcpy(root_out, cur, (size_t)st->nB);
    free(cur); free(nxt);
}

static uint8_t g_top_leaves[16384][MAX_N];
static uint8_t g_top_cache[16384][MAX_N];

typedef struct {
    uint8_t pid;
    uint8_t v[48];
    size_t v_len;
    size_t handle_len; /* expected: 16383 * st->nB */
    uint8_t (*nodes)[MAX_N];
} TopCacheHandle;

static TopCacheHandle g_top_cache_handle;

static void keygen_internal(const Suite *st, const uint8_t S_b[32], const uint8_t *pk_seed,
                            uint8_t *v_out, uint8_t kv_out[32]) {
    uint32_t S[8], P[8];
    uint8_t P_b[32] = {0};
    memcpy(P_b, pk_seed, (size_t)st->nB);
    bytes_to_words(S_b, 32, S, 8);
    bytes_to_words(P_b, 32, P, 8);
    uint8_t top_l = (uint8_t)(st->d_layers - 1);

    for (uint32_t i = 0; i < 16384; i++) {
        wots_pk_and_sign(st, S, P, top_l, i, NULL, NULL, g_top_leaves[i]);
    }
    uint8_t buf[64];
    uint32_t inlen = (uint32_t)(16 + 2 * st->nB);
    for (uint32_t u = 0; u < 8192; u++) {
        pack_hdr16(st->pid, buf, 0x09, top_l, 0, 0, u);
        memcpy(buf + 16, g_top_leaves[2*u], (size_t)st->nB);
        memcpy(buf + 16 + st->nB, g_top_leaves[2*u + 1], (size_t)st->nB);
        b3_keyed_1blk(P, buf, inlen, g_top_cache[8192 + u], (size_t)st->nB);
    }
    for (int h = 1; h < 14; h++) {
        uint32_t cnt = 1u << (13 - h);
        uint32_t dst_base = 1u << (13 - h);
        uint32_t src_base = 1u << (14 - h);
        for (uint32_t u = 0; u < cnt; u++) {
            pack_hdr16(st->pid, buf, 0x09, top_l, (uint8_t)h, 0, u);
            memcpy(buf + 16, g_top_cache[src_base + 2*u], (size_t)st->nB);
            memcpy(buf + 16 + st->nB, g_top_cache[src_base + 2*u + 1], (size_t)st->nB);
            b3_keyed_1blk(P, buf, inlen, g_top_cache[dst_base + u], (size_t)st->nB);
        }
    }
    memcpy(v_out, pk_seed, (size_t)st->nB);
    memcpy(v_out + st->nB, g_top_cache[1], (size_t)st->nB);
    memset(&g_top_cache_handle, 0, sizeof(g_top_cache_handle));
    g_top_cache_handle.pid = st->pid;
    memcpy(g_top_cache_handle.v, v_out, st->v_len);
    g_top_cache_handle.v_len = st->v_len;
    g_top_cache_handle.handle_len = 16383u * (size_t)st->nB;
    g_top_cache_handle.nodes = g_top_cache;
    if (st->has_kdf_vk) {
        uint8_t kv_in[40] = {0};
        kv_in[0] = st->pid; kv_in[1] = 0x0B;
        memcpy(kv_in + 16, g_top_cache[1], (size_t)st->nB);
        b3_keyed_1blk(P, kv_in, (uint32_t)(16 + st->nB), kv_out, 32);
    } else {
        memcpy(kv_out, v_out, 32);
    }
}

static uint64_t b3_comps_u64(size_t msglen) {
    if (msglen == 0) return 1ULL;
    uint64_t blks = ((uint64_t)(msglen - 1) / 64ULL) + 1ULL;
    uint64_t chunks = ((uint64_t)(msglen - 1) / 1024ULL) + 1ULL;
    return blks + chunks - 1ULL;
}

static int unpack_fors_idx(const uint8_t *x_bits, int x_bytes, int a_fors, int r) {
    int bit = a_fors * r;
    int bi = bit >> 3, bo = bit & 7;
    uint32_t w = (uint32_t)x_bits[bi]
               | ((bi + 1 < x_bytes) ? ((uint32_t)x_bits[bi + 1] << 8) : 0u)
               | ((bi + 2 < x_bytes) ? ((uint32_t)x_bits[bi + 2] << 16) : 0u);
    return (int)((w >> bo) & ((1u << a_fors) - 1u));
}

static int fold_call_count(const Suite *st, int count) {
    if (!st->fold_ternary) return count - 1;
    int n = count, calls = 0;
    while (n > 1) {
        if (n >= 3) { calls += n / 3; n = (n / 3) + (n % 3); }
        else { calls += 1; n = 1; }
    }
    return calls;
}

static int verify_sig(const Suite *st, const uint8_t *v, size_t v_len,
                      const uint8_t *ctx32, size_t ctx_len,
                      const uint8_t *msg, size_t msglen,
                      const uint8_t *sig, size_t sig_len,
                      uint64_t *comps_out) {
    if (!v || !ctx32 || !sig || v_len != st->v_len || ctx_len != 32 || sig_len != st->sig_len) {
        return 0;
    }
    uint64_t comps_before = g_b3_compress_calls;
    uint8_t P_b[32] = {0};
    memcpy(P_b, v, (size_t)st->nB);
    uint32_t P[8], Kv[8], K1[8];
    bytes_to_words(P_b, 32, P, 8);

    uint8_t kv_b[32];
    if (st->has_kdf_vk) {
        uint8_t kv_in[40] = {0};
        kv_in[0] = st->pid; kv_in[1] = 0x0B;
        memcpy(kv_in + 16, v + st->nB, (size_t)st->nB);
        b3_keyed_1blk(P, kv_in, (uint32_t)(16 + st->nB), kv_b, 32);
    } else {
        memcpy(kv_b, v, 32);
    }
    bytes_to_words(kv_b, 32, Kv, 8);

    uint8_t kmsg_in[96] = {0}, k1_b[32];
    kmsg_in[0] = st->pid; kmsg_in[1] = 0x04;
    memcpy(kmsg_in + 32, sig, 32);
    memcpy(kmsg_in + 64, ctx32, 32);
    b3_keyed_xof(Kv, kmsg_in, 96, k1_b, 32);
    bytes_to_words(k1_b, 32, K1, 8);

    uint8_t mu[32];
    b3_keyed_xof(K1, msg, msglen, mu, 32);

    uint8_t hsub_in[64], X[32];
    uint64_t J;
    uint64_t j_mask = (1ULL << st->H_total) - 1ULL;
    if (st->has_kj) {
        J = get_le64(mu) & j_mask;
        uint32_t hsub_len = pack_hsubset(st, hsub_in, J, sig + 32, mu);
        b3_keyed_1blk(Kv, hsub_in, hsub_len, X, 32);
    } else {
        uint32_t hsub_len = pack_hsubset(st, hsub_in, 0, NULL, mu);
        b3_keyed_1blk(Kv, hsub_in, hsub_len, X, 32);
        J = get_le64(X) & j_mask;
    }

    uint8_t commit_leaves[(MAX_K + 1) * MAX_N];
    size_t off = 32;
    int leaf_base = 0;
    if (st->has_kj) {
        memcpy(commit_leaves, sig + 32, (size_t)st->nB);
        off += (size_t)st->nB;
        leaf_base = 1;
    }
    const uint8_t *x_bits = st->has_kj ? X : (X + 8);
    int x_bytes = st->has_kj ? 32 : 24;
    uint32_t t_fors = 1u << st->a_fors;
    if (st->fors_soa) {
        size_t strip_sz = (size_t)(st->k_fors * st->nB);
        for (int r = 0; r < st->k_fors; r++) {
            int xr = unpack_fors_idx(x_bits, x_bytes, st->a_fors, r);
            uint32_t g = t_fors * (uint32_t)r + (uint32_t)xr;
            uint8_t lbuf[40], leaf[MAX_N], auth_r[12 * MAX_N];
            pack_hdr16(st->pid, lbuf, 0x06, 0, 0, J, g);
            memcpy(lbuf + 16, sig + off + (size_t)(r * st->nB), (size_t)st->nB);
            b3_keyed_1blk(P, lbuf, (uint32_t)(16 + st->nB), leaf, (size_t)st->nB);
            for (int h = 0; h < st->a_fors; h++) {
                memcpy(auth_r + (size_t)(h * st->nB),
                       sig + off + (size_t)(h + 1) * strip_sz + (size_t)(r * st->nB),
                       (size_t)st->nB);
            }
            climb_merkle(st, P, 0xFF, J, g, st->a_fors, leaf, auth_r,
                         commit_leaves + (size_t)((r + leaf_base) * st->nB));
        }
        off += (size_t)(st->a_fors + 1) * strip_sz;
    } else {
        for (int r = 0; r < st->k_fors; r++) {
            int xr = unpack_fors_idx(x_bits, x_bytes, st->a_fors, r);
            uint32_t g = t_fors * (uint32_t)r + (uint32_t)xr;
            uint8_t lbuf[40], leaf[MAX_N];
            pack_hdr16(st->pid, lbuf, 0x06, 0, 0, J, g);
            memcpy(lbuf + 16, sig + off, (size_t)st->nB);
            b3_keyed_1blk(P, lbuf, (uint32_t)(16 + st->nB), leaf, (size_t)st->nB);
            climb_merkle(st, P, 0xFF, J, g, st->a_fors, leaf, sig + off + st->nB,
                         commit_leaves + (size_t)((r + leaf_base) * st->nB));
            off += (size_t)((st->a_fors + 1) * st->nB);
        }
    }
    uint8_t val[MAX_N];
    fold_nodes(st, P, 0x0A, 0, J, commit_leaves, st->k_fors + leaf_base, val);

    int hs[5], shifts[5];
    for (int l = 0; l < st->d_layers; l++) {
        hs[l] = (l == st->d_layers - 1) ? 14 : 7;
        shifts[l] = 7 * l;
    }
    int v_steps_sum = 0;
    if (st->fors_soa) {
        /* Section-grouped HT: [WOTS x d contiguous | HT_SIBS x d contiguous] */
        size_t wots_base = off;
        size_t sibs_off = wots_base + (size_t)(st->d_layers * st->L * st->nB);
        for (int l = 0; l < st->d_layers; l++) {
            uint64_t idx = J >> shifts[l];
            uint64_t tree_id = idx >> hs[l];
            uint32_t kl = (uint32_t)(idx & ((1ULL << hs[l]) - 1ULL));
            uint8_t leaf[MAX_N];
            int steps = 0;
            wots_verify_pk(st, P, (uint8_t)l, idx, val,
                           sig + wots_base + (size_t)(l * st->L * st->nB), leaf, &steps);
            v_steps_sum += steps;
            climb_merkle(st, P, (uint8_t)l, tree_id, kl, hs[l], leaf, sig + sibs_off, val);
            sibs_off += (size_t)(hs[l] * st->nB);
        }
        off = sibs_off;
    } else {
        for (int l = 0; l < st->d_layers; l++) {
            uint64_t idx = J >> shifts[l];
            uint64_t tree_id = idx >> hs[l];
            uint32_t kl = (uint32_t)(idx & ((1ULL << hs[l]) - 1ULL));
            uint8_t leaf[MAX_N];
            int steps = 0;
            wots_verify_pk(st, P, (uint8_t)l, idx, val, sig + off, leaf, &steps);
            v_steps_sum += steps;
            off += (size_t)(st->L * st->nB);
            climb_merkle(st, P, (uint8_t)l, tree_id, kl, hs[l], leaf, sig + off, val);
            off += (size_t)(hs[l] * st->nB);
        }
    }
    if (off != st->sig_len) return 0;
    uint64_t measured_comps = g_b3_compress_calls - comps_before;
    uint64_t pre = (st->has_kdf_vk ? 4ULL : 3ULL) + b3_comps_u64(msglen);
    uint64_t fors_c = (uint64_t)(st->k_fors * (1 + st->a_fors) + fold_call_count(st, st->k_fors + leaf_base));
    uint64_t otk_c = (uint64_t)(st->d_layers * fold_call_count(st, st->L));
    uint64_t formula_comps = pre + fors_c + otk_c + (uint64_t)st->H_total + (uint64_t)v_steps_sum;
    if (measured_comps != formula_comps) {
        fprintf(stderr, "FATAL verify measured comps %llu != formula %llu\n",
                (unsigned long long)measured_comps, (unsigned long long)formula_comps);
        exit(1);
    }
    if (comps_out) *comps_out = measured_comps;
    return memcmp(val, v + st->nB, (size_t)st->nB) == 0;
}

static void compute_top_auth_uncached(const Suite *st, const uint32_t S[8], const uint32_t P[8],
                                      uint32_t k_top, const uint8_t *target, uint8_t *wots_sig_out,
                                      uint8_t *auth_out, uint8_t *root_out) {
    uint8_t top_l = (uint8_t)(st->d_layers - 1);
    uint8_t *leaves = (uint8_t *)malloc(16384u * (size_t)st->nB);
    if (!leaves) { fprintf(stderr, "FATAL OOM\n"); exit(1); }
    for (uint32_t u = 0; u < 16384; u++) {
        if (u == k_top) {
            wots_pk_and_sign(st, S, P, top_l, u, target, wots_sig_out, leaves + (size_t)u * (size_t)st->nB);
        } else {
            wots_pk_and_sign(st, S, P, top_l, u, NULL, NULL, leaves + (size_t)u * (size_t)st->nB);
        }
    }
    build_sub_tree(st, P, top_l, 0, 0, 14, leaves, k_top, auth_out, root_out);
    free(leaves);
}

typedef struct {
    uint8_t K_salt[32], R[32], K_v[32], K_1[32], mu[32], K_J[MAX_N], X[32];
    uint64_t J;
    int xs[MAX_K];
    uint8_t fors_root_0[MAX_N], fors_root_last[MAX_N];
    uint8_t vals[6][MAX_N];
    int l0_digits[MAX_L];
    uint64_t ver_total_comps;
    uint8_t sig[MAX_SIG];
    uint8_t sig_b3[32];
    uint8_t sig_sha256[32];
} SignTrace;

static int sign_internal_mode(const Suite *st, const uint8_t S_b[32], const uint8_t *v,
                              const uint8_t opt_rand[32], const uint8_t ctx32[32],
                              const uint8_t *msg, size_t msglen, const TopCacheHandle *cache_opt, SignTrace *tr) {
    memset(tr, 0, sizeof(*tr));
    if (cache_opt) {
        if (cache_opt->handle_len != 16383u * (size_t)st->nB ||
            cache_opt->pid != st->pid ||
            cache_opt->v_len != st->v_len ||
            memcmp(cache_opt->v, v, st->v_len) != 0 ||
            !cache_opt->nodes ||
            memcmp(cache_opt->nodes[1], v + st->nB, (size_t)st->nB) != 0) {
            return -1;
        }
    }
    uint8_t P_b[32] = {0};
    memcpy(P_b, v, (size_t)st->nB);
    uint32_t S[8], P[8], Ksalt[8], Kv[8], K1[8];
    bytes_to_words(S_b, 32, S, 8);
    bytes_to_words(P_b, 32, P, 8);

    uint8_t ksalt_in[128] = {0};
    ksalt_in[0] = st->pid; ksalt_in[1] = 0x03;
    size_t v_off = 64 - st->v_len;
    memcpy(ksalt_in + v_off, v, st->v_len);
    memcpy(ksalt_in + 64, opt_rand, 32);
    memcpy(ksalt_in + 96, ctx32, 32);
    b3_keyed_xof(S, ksalt_in, 128, tr->K_salt, 32);
    bytes_to_words(tr->K_salt, 32, Ksalt, 8);
    b3_keyed_xof(Ksalt, msg, msglen, tr->R, 32);

    if (st->has_kdf_vk) {
        uint8_t kv_in[40] = {0};
        kv_in[0] = st->pid; kv_in[1] = 0x0B;
        memcpy(kv_in + 16, v + st->nB, (size_t)st->nB);
        b3_keyed_1blk(P, kv_in, (uint32_t)(16 + st->nB), tr->K_v, 32);
    } else {
        memcpy(tr->K_v, v, 32);
    }
    bytes_to_words(tr->K_v, 32, Kv, 8);

    uint8_t kmsg_in[96] = {0};
    kmsg_in[0] = st->pid; kmsg_in[1] = 0x04;
    memcpy(kmsg_in + 32, tr->R, 32);
    memcpy(kmsg_in + 64, ctx32, 32);
    b3_keyed_xof(Kv, kmsg_in, 96, tr->K_1, 32);
    bytes_to_words(tr->K_1, 32, K1, 8);

    b3_keyed_xof(K1, msg, msglen, tr->mu, 32);

    uint8_t hsub_in[64];
    uint64_t j_mask = (1ULL << st->H_total) - 1ULL;
    if (st->has_kj) {
        tr->J = get_le64(tr->mu) & j_mask;
        uint8_t prfk_in[16];
        pack_hdr16(st->pid, prfk_in, 0x02, 0, 0, tr->J, 0);
        b3_keyed_1blk(S, prfk_in, 16, tr->K_J, (size_t)st->nB);
        uint32_t hsub_len = pack_hsubset(st, hsub_in, tr->J, tr->K_J, tr->mu);
        b3_keyed_1blk(Kv, hsub_in, hsub_len, tr->X, 32);
    } else {
        uint32_t hsub_len = pack_hsubset(st, hsub_in, 0, NULL, tr->mu);
        b3_keyed_1blk(Kv, hsub_in, hsub_len, tr->X, 32);
        tr->J = get_le64(tr->X) & j_mask;
    }

    size_t off = 0;
    memcpy(tr->sig + off, tr->R, 32); off += 32;
    uint8_t commit_leaves[(MAX_K + 1) * MAX_N];
    int leaf_base = 0;
    if (st->has_kj) {
        memcpy(tr->sig + off, tr->K_J, (size_t)st->nB); off += (size_t)st->nB;
        memcpy(commit_leaves, tr->K_J, (size_t)st->nB);
        leaf_base = 1;
    }
    uint32_t t_fors = 1u << st->a_fors;
    uint8_t *fors_leaves = (uint8_t *)malloc((size_t)t_fors * (size_t)st->nB);
    if (!fors_leaves) { fprintf(stderr, "FATAL OOM\n"); exit(1); }

    const uint8_t *x_bits = st->has_kj ? tr->X : (tr->X + 8);
    int x_bytes = st->has_kj ? 32 : 24;
    size_t fors_base = off;
    size_t strip_sz = (size_t)(st->k_fors * st->nB);
    for (int r = 0; r < st->k_fors; r++) {
        int xr = unpack_fors_idx(x_bits, x_bytes, st->a_fors, r);
        tr->xs[r] = xr;
        uint32_t base_g = t_fors * (uint32_t)r;
        uint8_t hdr[16], pairbuf[48], lbuf[40], active_sec[MAX_N], auth_r[12 * MAX_N];
        for (uint32_t pair = 0; pair < t_fors / 2u; pair++) {
            pack_hdr16(st->pid, hdr, 0x01, 0xFF, 0, tr->J, (base_g >> 1) + pair);
            b3_keyed_1blk(S, hdr, 16, pairbuf, (size_t)(2 * st->nB));
            for (int half = 0; half < 2; half++) {
                uint32_t loc = 2 * pair + (uint32_t)half;
                const uint8_t *sec = pairbuf + (size_t)(half * st->nB);
                if (loc == (uint32_t)xr) memcpy(active_sec, sec, (size_t)st->nB);
                pack_hdr16(st->pid, lbuf, 0x06, 0, 0, tr->J, base_g + loc);
                memcpy(lbuf + 16, sec, (size_t)st->nB);
                b3_keyed_1blk(P, lbuf, (uint32_t)(16 + st->nB), fors_leaves + (size_t)loc * (size_t)st->nB, (size_t)st->nB);
            }
        }
        build_sub_tree(st, P, 0xFF, tr->J, base_g, st->a_fors, fors_leaves, (uint32_t)xr,
                       auth_r, commit_leaves + (size_t)((r + leaf_base) * st->nB));
        if (st->fors_soa) {
            memcpy(tr->sig + fors_base + (size_t)(r * st->nB), active_sec, (size_t)st->nB);
            for (int h = 0; h < st->a_fors; h++) {
                memcpy(tr->sig + fors_base + (size_t)(h + 1) * strip_sz + (size_t)(r * st->nB),
                       auth_r + (size_t)(h * st->nB), (size_t)st->nB);
            }
        } else {
            memcpy(tr->sig + off, active_sec, (size_t)st->nB); off += (size_t)st->nB;
            memcpy(tr->sig + off, auth_r, (size_t)(st->a_fors * st->nB)); off += (size_t)(st->a_fors * st->nB);
        }
    }
    if (st->fors_soa) off = fors_base + (size_t)(st->a_fors + 1) * strip_sz;
    free(fors_leaves);
    memcpy(tr->fors_root_0, commit_leaves + (size_t)(leaf_base * st->nB), (size_t)st->nB);
    memcpy(tr->fors_root_last, commit_leaves + (size_t)((st->k_fors - 1 + leaf_base) * st->nB), (size_t)st->nB);
    fold_nodes(st, P, 0x0A, 0, tr->J, commit_leaves, st->k_fors + leaf_base, tr->vals[0]);
    encode_hc_checked(st, tr->vals[0], tr->l0_digits);

    uint8_t top_l = (uint8_t)(st->d_layers - 1);
    size_t wots_base = off;
    size_t sibs_off = st->fors_soa ? (wots_base + (size_t)(st->d_layers * st->L * st->nB)) : 0u;
    for (int l = 0; l < (int)top_l; l++) {
        uint64_t idx = tr->J >> (7 * l);
        uint64_t tree_id = idx >> 7;
        uint32_t kl = (uint32_t)(idx & 127u);
        uint8_t sub_leaves[128 * MAX_N];
        uint8_t *wots_dst = st->fors_soa ? (tr->sig + wots_base + (size_t)(l * st->L * st->nB)) : (tr->sig + off);
        for (uint32_t u = 0; u < 128; u++) {
            if (u == kl) {
                wots_pk_and_sign(st, S, P, (uint8_t)l, (tree_id << 7) | u, tr->vals[l], wots_dst,
                                 sub_leaves + (size_t)(u * (uint32_t)st->nB));
            } else {
                wots_pk_and_sign(st, S, P, (uint8_t)l, (tree_id << 7) | u, NULL, NULL,
                                 sub_leaves + (size_t)(u * (uint32_t)st->nB));
            }
        }
        if (st->fors_soa) {
            build_sub_tree(st, P, (uint8_t)l, tree_id, 0, 7, sub_leaves, kl, tr->sig + sibs_off, tr->vals[l + 1]);
            sibs_off += (size_t)(7 * st->nB);
        } else {
            off += (size_t)(st->L * st->nB);
            build_sub_tree(st, P, (uint8_t)l, tree_id, 0, 7, sub_leaves, kl, tr->sig + off, tr->vals[l + 1]);
            off += (size_t)(7 * st->nB);
        }
    }
    uint32_t k_top = (uint32_t)(tr->J >> (7 * (int)top_l));
    uint8_t *top_wots_dst = st->fors_soa ? (tr->sig + wots_base + (size_t)((int)top_l * st->L * st->nB)) : (tr->sig + off);
    uint8_t *top_sib_dst = st->fors_soa ? (tr->sig + sibs_off) : (tr->sig + off + (size_t)(st->L * st->nB));
    if (cache_opt) {
        wots_sign(st, S, P, top_l, k_top, tr->vals[top_l], top_wots_dst);
        wots_pk_and_sign(st, S, P, top_l, k_top ^ 1u, NULL, NULL, top_sib_dst);
        for (int h = 1; h < 14; h++) {
            uint32_t cidx = (1u << (14 - h)) + ((k_top >> h) ^ 1u);
            memcpy(top_sib_dst + (size_t)(h * st->nB), cache_opt->nodes[cidx], (size_t)st->nB);
        }
        memcpy(tr->vals[st->d_layers], cache_opt->nodes[1], (size_t)st->nB);
    } else {
        compute_top_auth_uncached(st, S, P, k_top, tr->vals[top_l], top_wots_dst,
                                  top_sib_dst, tr->vals[st->d_layers]);
        if (memcmp(tr->vals[st->d_layers], v + st->nB, (size_t)st->nB) != 0) {
            memset(tr->sig, 0, st->sig_len);
            return -1;
        }
    }
    off = st->fors_soa ? (sibs_off + (size_t)(14 * st->nB)) : (off + (size_t)((st->L + 14) * st->nB));
    if (off != st->sig_len) { fprintf(stderr, "FATAL off=%zu != %zu\n", off, st->sig_len); exit(1); }
    int ok = verify_sig(st, v, st->v_len, ctx32, 32, msg, msglen, tr->sig, st->sig_len, &tr->ver_total_comps);
    if (!ok) {
        memset(tr->sig, 0, st->sig_len);
        return -1;
    }
    b3_hash_std(tr->sig, st->sig_len, tr->sig_b3);
    sha256_hash(tr->sig, st->sig_len, tr->sig_sha256);
    return 0;
}

static int run_c_negative_checks(const Suite *st, const uint8_t S_b[32], const uint8_t *v,
                                 const uint8_t opt_rand[32], const uint8_t ctx32[32],
                                 const uint8_t *msg, size_t msglen, const SignTrace *tr) {
    const uint8_t *sig = tr->sig;
    int count = 0;
    uint8_t ext[MAX_SIG + 1], v_ext[49] = {0}, ctx_ext[33] = {0};
    memcpy(ext, sig, st->sig_len); ext[st->sig_len] = 0;
    memcpy(v_ext, v, st->v_len);
    memcpy(ctx_ext, ctx32, 32);
    /* 6 length-mismatch checks (short/long sig, v, ctx32) */
    if (verify_sig(st, v, st->v_len, ctx32, 32, msg, msglen, sig, st->sig_len - 1, NULL) != 0) exit(2);
    count++;
    if (verify_sig(st, v, st->v_len, ctx32, 32, msg, msglen, ext, st->sig_len + 1, NULL) != 0) exit(2);
    count++;
    if (verify_sig(st, v, st->v_len - 1, ctx32, 32, msg, msglen, sig, st->sig_len, NULL) != 0) exit(2);
    count++;
    if (verify_sig(st, v_ext, st->v_len + 1, ctx32, 32, msg, msglen, sig, st->sig_len, NULL) != 0) exit(2);
    count++;
    if (verify_sig(st, v, st->v_len, ctx32, 31, msg, msglen, sig, st->sig_len, NULL) != 0) exit(2);
    count++;
    if (verify_sig(st, v, st->v_len, ctx_ext, 33, msg, msglen, sig, st->sig_len, NULL) != 0) exit(2);
    count++;
    /* Wire-section single-bit mutations: all 13 normative offsets for 0x5F, 6 representative offsets for legacy modes */
    if (st->pid == 0x5Fu) {
        static const size_t flip_0x5f[13] = {
            0, 32, 272, 288, 2832, 2848, 3616, 4384, 5152, 5920, 6032, 6144, 6479
        };
        for (int i = 0; i < 13; i++) {
            uint8_t bad[MAX_SIG]; memcpy(bad, sig, st->sig_len); bad[flip_0x5f[i]] ^= 1u;
            if (verify_sig(st, v, st->v_len, ctx32, 32, msg, msglen, bad, st->sig_len, NULL) != 0) exit(2);
            count++;
        }
    } else {
        size_t fors_off = st->has_kj ? (size_t)(32 + st->nB) : 32u;
        size_t ht0_off = fors_off + (size_t)(st->k_fors * (st->a_fors + 1) * st->nB);
        size_t ht_top_off = st->fors_soa
            ? (ht0_off + (size_t)((st->d_layers - 1) * st->L * st->nB))
            : (st->sig_len - (size_t)((st->L + 14) * st->nB));
        size_t flip_offs[6] = {0, 32, fors_off + (size_t)st->nB, ht0_off, ht_top_off, st->sig_len - 1};
        for (int i = 0; i < 6; i++) {
            uint8_t bad[MAX_SIG]; memcpy(bad, sig, st->sig_len); bad[flip_offs[i]] ^= 1u;
            if (verify_sig(st, v, st->v_len, ctx32, 32, msg, msglen, bad, st->sig_len, NULL) != 0) exit(2);
            count++;
        }
    }
    /* 3 key/context mutations + 1 message mutation */
    uint8_t bctx[32]; memcpy(bctx, ctx32, 32); bctx[0] ^= 1u;
    if (verify_sig(st, v, st->v_len, bctx, 32, msg, msglen, sig, st->sig_len, NULL) != 0) exit(2);
    count++;
    uint8_t bv[48]; memcpy(bv, v, st->v_len); bv[0] ^= 1u;
    if (verify_sig(st, bv, st->v_len, ctx32, 32, msg, msglen, sig, st->sig_len, NULL) != 0) exit(2);
    count++;
    memcpy(bv, v, st->v_len); bv[st->v_len - 1] ^= 1u;
    if (verify_sig(st, bv, st->v_len, ctx32, 32, msg, msglen, sig, st->sig_len, NULL) != 0) exit(2);
    count++;
    uint8_t *bm = (uint8_t *)malloc(msglen + 1);
    if (!bm) exit(1);
    if (msglen == 0) { bm[0] = 0; if (verify_sig(st, v, st->v_len, ctx32, 32, bm, 1, sig, st->sig_len, NULL) != 0) exit(2); }
    else { memcpy(bm, msg, msglen); bm[0] ^= 1u; if (verify_sig(st, v, st->v_len, ctx32, 32, bm, msglen, sig, st->sig_len, NULL) != 0) exit(2); }
    count++;
    free(bm);
    /* 5 cache-handle negative checks (Table 5 / Algorithm 3): length, PID, (v) binding, stored root, and corrupt used interior sibling with unchanged root */
    SignTrace tr_bad;
    TopCacheHandle bad_h = g_top_cache_handle;
    bad_h.handle_len -= (size_t)st->nB;
    if (sign_internal_mode(st, S_b, v, opt_rand, ctx32, msg, msglen, &bad_h, &tr_bad) == 0) exit(2);
    count++;
    bad_h = g_top_cache_handle;
    bad_h.pid ^= 1u;
    if (sign_internal_mode(st, S_b, v, opt_rand, ctx32, msg, msglen, &bad_h, &tr_bad) == 0) exit(2);
    count++;
    bad_h = g_top_cache_handle;
    bad_h.v[0] ^= 1u; /* wrong pk_seed with matching root */
    if (sign_internal_mode(st, S_b, v, opt_rand, ctx32, msg, msglen, &bad_h, &tr_bad) == 0) exit(2);
    count++;
    g_top_cache[1][0] ^= 1u;
    int rc_root = sign_internal_mode(st, S_b, v, opt_rand, ctx32, msg, msglen, &g_top_cache_handle, &tr_bad);
    g_top_cache[1][0] ^= 1u;
    if (rc_root == 0) { fprintf(stderr, "FATAL corrupted cache root accepted!\n"); exit(2); }
    count++;
    uint32_t k_top = (uint32_t)(tr->J >> (7 * (st->d_layers - 1)));
    uint32_t used_interior_idx = (1u << 13) + ((k_top >> 1) ^ 1u); /* h=1 used interior sibling, root unchanged */
    g_top_cache[used_interior_idx][0] ^= 1u;
    int rc_sib = sign_internal_mode(st, S_b, v, opt_rand, ctx32, msg, msglen, &g_top_cache_handle, &tr_bad);
    g_top_cache[used_interior_idx][0] ^= 1u;
    if (rc_sib == 0) { fprintf(stderr, "FATAL corrupted interior cache sibling accepted!\n"); exit(2); }
    count++;
    return count;
}

static int sign_internal_checked(const Suite *st, const uint8_t S_b[32], const uint8_t *v,
                                 const uint8_t opt_rand[32], const uint8_t ctx32[32],
                                 const uint8_t *msg, size_t msglen, SignTrace *tr) {
    SignTrace tr_uncached;
    if (sign_internal_mode(st, S_b, v, opt_rand, ctx32, msg, msglen, &g_top_cache_handle, tr) != 0) {
        fprintf(stderr, "FATAL cached sign failed!\n"); exit(1);
    }
    if (sign_internal_mode(st, S_b, v, opt_rand, ctx32, msg, msglen, NULL, &tr_uncached) != 0) {
        fprintf(stderr, "FATAL uncached sign failed!\n"); exit(1);
    }
    if (memcmp(tr->sig, tr_uncached.sig, st->sig_len) != 0 ||
        memcmp(tr->vals[st->d_layers], tr_uncached.vals[st->d_layers], (size_t)st->nB) != 0) {
        fprintf(stderr, "FATAL cached vs uncached mismatch!\n"); exit(1);
    }
    return run_c_negative_checks(st, S_b, v, opt_rand, ctx32, msg, msglen, tr);
}

static void print_hex(FILE *f, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) fprintf(f, "%02x", b[i]);
}

static void emit_vec_json(FILE *f, const Suite *st, const char *name, const char *desc,
                          const uint8_t *msg, size_t msglen,
                          const uint8_t opt[32], const uint8_t ctx[32],
                          const SignTrace *tr, int comma) {
    fprintf(f, "    \"%s\": {\n", name);
    fprintf(f, "      \"description\": \"%s\",\n", desc);
    fprintf(f, "      \"message_hex\": \""); print_hex(f, msg, msglen); fprintf(f, "\",\n");
    fprintf(f, "      \"opt_rand\": \""); print_hex(f, opt, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"ctx32\": \""); print_hex(f, ctx, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"K_salt\": \""); print_hex(f, tr->K_salt, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"R\": \""); print_hex(f, tr->R, 32); fprintf(f, "\",\n");
    if (st->has_kdf_vk) {
        fprintf(f, "      \"K_v\": \""); print_hex(f, tr->K_v, 32); fprintf(f, "\",\n");
    }
    fprintf(f, "      \"K_1\": \""); print_hex(f, tr->K_1, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"mu\": \""); print_hex(f, tr->mu, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"J\": %llu,\n", (unsigned long long)tr->J);
    fprintf(f, "      \"J_hex\": \"0x%llx\",\n", (unsigned long long)tr->J);
    if (st->has_kj) {
        fprintf(f, "      \"K_J\": \""); print_hex(f, tr->K_J, (size_t)st->nB); fprintf(f, "\",\n");
    }
    fprintf(f, "      \"X\": \""); print_hex(f, tr->X, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"xs\": [");
    for (int r = 0; r < st->k_fors; r++) fprintf(f, "%d%s", tr->xs[r], r < st->k_fors - 1 ? ", " : "");
    fprintf(f, "],\n");
    fprintf(f, "      \"fors_root_0\": \""); print_hex(f, tr->fors_root_0, (size_t)st->nB); fprintf(f, "\",\n");
    fprintf(f, "      \"fors_root_last\": \""); print_hex(f, tr->fors_root_last, (size_t)st->nB); fprintf(f, "\",\n");
    fprintf(f, "      \"vals\": [");
    for (int l = 0; l <= st->d_layers; l++) {
        fprintf(f, "\""); print_hex(f, tr->vals[l], (size_t)st->nB); fprintf(f, "\"%s", l < st->d_layers ? ", " : "");
    }
    fprintf(f, "],\n");
    fprintf(f, "      \"l0_digits\": [");
    for (int c = 0; c < st->L; c++) fprintf(f, "%d%s", tr->l0_digits[c], c < st->L - 1 ? ", " : "");
    fprintf(f, "],\n");
    fprintf(f, "      \"l0_V\": %d,\n", st->S_fix);
    fprintf(f, "      \"verify_comps\": %llu,\n", (unsigned long long)tr->ver_total_comps);
    fprintf(f, "      \"sig_blake3\": \""); print_hex(f, tr->sig_b3, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"sig_sha256\": \""); print_hex(f, tr->sig_sha256, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"sig_hex\": \""); print_hex(f, tr->sig, st->sig_len); fprintf(f, "\"\n");
    fprintf(f, "    }%s\n", comma ? "," : "");
}

static int generate_suite_json(int mode, const char *outpath) {
    Suite st;
    suite_init(&st, mode);
    FILE *f = fopen(outpath, "wb");
    if (!f) { perror("fopen"); return 1; }

    uint8_t A[MAX_N], B[MAX_N], E[MAX_N], Vbuf[48], O32[32], C32[32], S0[32], P0[32] = {0}, Kv0[32];
    for (int i = 0; i < st.nB; i++) {
        A[i] = (uint8_t)i;
        B[i] = (uint8_t)(st.nB + i);
        E[i] = (uint8_t)(2 * st.nB + i);
    }
    memcpy(Vbuf, A, (size_t)st.nB); memcpy(Vbuf + st.nB, B, (size_t)st.nB);
    uint8_t o_base = (mode == 0) ? 0x20u : ((mode == 1) ? 0x28u : 0x30u);
    uint8_t c_base = (mode == 0) ? 0x40u : ((mode == 1) ? 0x48u : 0x50u);
    for (int i = 0; i < 32; i++) {
        O32[i] = (uint8_t)(o_base + i);
        C32[i] = (uint8_t)(c_base + i);
        S0[i]  = (uint8_t)(0x80u + i);
    }
    memcpy(P0, A, (size_t)st.nB);
    uint32_t S0w[8], P0w[8], O32w[8], C32w[8], Kv0w[8];
    bytes_to_words(S0, 32, S0w, 8);
    bytes_to_words(P0, 32, P0w, 8);
    bytes_to_words(O32, 32, O32w, 8);
    bytes_to_words(C32, 32, C32w, 8);

    uint8_t kv0_in[40] = {0};
    if (st.has_kdf_vk) {
        kv0_in[0] = st.pid; kv0_in[1] = 0x0B; memcpy(kv0_in + 16, B, (size_t)st.nB);
        b3_keyed_1blk(P0w, kv0_in, (uint32_t)(16 + st.nB), Kv0, 32);
    } else {
        memcpy(Kv0, Vbuf, 32);
    }
    bytes_to_words(Kv0, 32, Kv0w, 8);

    uint64_t J = 0x12345ULL, i_l1 = J >> 7;
    uint32_t g = (1u << st.a_fors) * 2u + 5u;
    uint8_t M0[3] = {0x00, 0x80, 0xFF};

    fprintf(f, "{\n");
    fprintf(f, "  \"suite\": \"%s\",\n", st.suite_name);
    fprintf(f, "  \"pid\": \"0x%02x\",\n", st.pid);

    struct { const char *desc; const uint8_t *key; const uint32_t *kw; uint8_t inp[128]; size_t inlen; size_t outlen; } dk[16];
    memset(dk, 0, sizeof(dk));
    int nd = 0;
    dk[nd].desc = (st.a_fors == 10) ? "PRF_PAIR (FORS g=0x0805)" : "PRF_PAIR (FORS g=0x2005)"; dk[nd].key = S0; dk[nd].kw = S0w;
    pack_hdr16(st.pid, dk[nd].inp, 0x01, 0xFF, 0, J, g >> 1); dk[nd].inlen = 16; dk[nd].outlen = (size_t)(2 * st.nB); nd++;

    dk[nd].desc = "PRF_PAIR (WOTS l=1, c=5)"; dk[nd].key = S0; dk[nd].kw = S0w;
    pack_hdr16(st.pid, dk[nd].inp, 0x01, 0x01, 1, i_l1, 5 >> 1); dk[nd].inlen = 16; dk[nd].outlen = (size_t)(2 * st.nB); nd++;

    if (st.has_kj) {
        dk[nd].desc = "PRF_KEY (J=0x12345)"; dk[nd].key = S0; dk[nd].kw = S0w;
        pack_hdr16(st.pid, dk[nd].inp, 0x02, 0, 0, J, 0); dk[nd].inlen = 16; dk[nd].outlen = (size_t)st.nB; nd++;
    }

    dk[nd].desc = "KDF_SALT (128 B)"; dk[nd].key = S0; dk[nd].kw = S0w;
    dk[nd].inp[0] = st.pid; dk[nd].inp[1] = 0x03;
    memcpy(dk[nd].inp + (64 - st.v_len), Vbuf, st.v_len);
    memcpy(dk[nd].inp + 64, O32, 32); memcpy(dk[nd].inp + 96, C32, 32);
    dk[nd].inlen = 128; dk[nd].outlen = 32; nd++;

    dk[nd].desc = "H_SALT (raw M0)"; dk[nd].key = O32; dk[nd].kw = O32w;
    memcpy(dk[nd].inp, M0, 3); dk[nd].inlen = 3; dk[nd].outlen = 32; nd++;

    if (st.has_kdf_vk) {
        dk[nd].desc = (st.nB == 16) ? "KDF_VK (32 B)" : ((st.nB == 20) ? "KDF_VK (36 B)" : "KDF_VK (40 B)");
        dk[nd].key = P0; dk[nd].kw = P0w;
        memcpy(dk[nd].inp, kv0_in, (size_t)(16 + st.nB)); dk[nd].inlen = (size_t)(16 + st.nB); dk[nd].outlen = 32; nd++;
    }

    dk[nd].desc = "KDF_MSG (96 B)"; dk[nd].key = Kv0; dk[nd].kw = Kv0w;
    dk[nd].inp[0] = st.pid; dk[nd].inp[1] = 0x04;
    memcpy(dk[nd].inp + 32, O32, 32); memcpy(dk[nd].inp + 64, C32, 32);
    dk[nd].inlen = 96; dk[nd].outlen = 32; nd++;

    dk[nd].desc = (st.has_kj && st.nB == 16) ? "H_SUBSET (60 B)" : "H_SUBSET (64 B)"; dk[nd].key = Kv0; dk[nd].kw = Kv0w;
    dk[nd].inlen = (size_t)pack_hsubset(&st, dk[nd].inp, J, A, O32); dk[nd].outlen = 32; nd++;

    dk[nd].desc = "H_MSG (raw M0)"; dk[nd].key = C32; dk[nd].kw = C32w;
    memcpy(dk[nd].inp, M0, 3); dk[nd].inlen = 3; dk[nd].outlen = 32; nd++;

    dk[nd].desc = (st.nB == 16) ? "FORS_LEAF (32 B)" : ((st.nB == 20) ? "FORS_LEAF (36 B)" : "FORS_LEAF (40 B)"); dk[nd].key = P0; dk[nd].kw = P0w;
    pack_hdr16(st.pid, dk[nd].inp, 0x06, 0, 0, J, g);
    memcpy(dk[nd].inp + 16, A, (size_t)st.nB); dk[nd].inlen = (size_t)(16 + st.nB); dk[nd].outlen = (size_t)st.nB; nd++;

    uint32_t kat_p = (st.w_hc == 8) ? 4u : 9u;
    dk[nd].desc = (st.w_hc == 8) ? "CHAIN_STEP (l=1, c=5, p=4)" : "CHAIN_STEP (l=1, c=5, p=9)"; dk[nd].key = P0; dk[nd].kw = P0w;
    pack_hdr16(st.pid, dk[nd].inp, 0x07, 1, 5, i_l1, kat_p);
    memcpy(dk[nd].inp + 16, A, (size_t)st.nB); dk[nd].inlen = (size_t)(16 + st.nB); dk[nd].outlen = (size_t)st.nB; nd++;

    if (st.fold_ternary) {
        dk[nd].desc = "WOTS_OTK_NODE (3-ary 64 B, l=1, h=0, u=2)"; dk[nd].key = P0; dk[nd].kw = P0w;
        pack_hdr16(st.pid, dk[nd].inp, 0x08, 1, 0, i_l1, 2);
        memcpy(dk[nd].inp + 16, A, (size_t)st.nB);
        memcpy(dk[nd].inp + 16 + st.nB, B, (size_t)st.nB);
        memcpy(dk[nd].inp + 16 + 2 * st.nB, E, (size_t)st.nB);
        dk[nd].inlen = (size_t)(16 + 3 * st.nB); dk[nd].outlen = (size_t)st.nB; nd++;

        dk[nd].desc = "WOTS_OTK_NODE (2-ary root 48 B, l=1, h=3, u=0)"; dk[nd].key = P0; dk[nd].kw = P0w;
        pack_hdr16(st.pid, dk[nd].inp, 0x08, 1, 3, i_l1, 0);
        memcpy(dk[nd].inp + 16, A, (size_t)st.nB);
        memcpy(dk[nd].inp + 16 + st.nB, B, (size_t)st.nB);
        dk[nd].inlen = (size_t)(16 + 2 * st.nB); dk[nd].outlen = (size_t)st.nB; nd++;
    } else {
        dk[nd].desc = "WOTS_OTK_NODE (l=1, h=5, u=0)"; dk[nd].key = P0; dk[nd].kw = P0w;
        pack_hdr16(st.pid, dk[nd].inp, 0x08, 1, 5, i_l1, 0);
        memcpy(dk[nd].inp + 16, A, (size_t)st.nB); memcpy(dk[nd].inp + 16 + st.nB, B, (size_t)st.nB);
        dk[nd].inlen = (size_t)(16 + 2 * st.nB); dk[nd].outlen = (size_t)st.nB; nd++;
    }

    dk[nd].desc = "NODE (FORS h=2)"; dk[nd].key = P0; dk[nd].kw = P0w;
    pack_hdr16(st.pid, dk[nd].inp, 0x09, 0xFF, 2, J, g >> 3);
    memcpy(dk[nd].inp + 16, A, (size_t)st.nB); memcpy(dk[nd].inp + 16 + st.nB, B, (size_t)st.nB);
    dk[nd].inlen = (size_t)(16 + 2 * st.nB); dk[nd].outlen = (size_t)st.nB; nd++;

    if (st.fold_ternary) {
        dk[nd].desc = "NODE (HT l=1, h=2)"; dk[nd].key = P0; dk[nd].kw = P0w;
        pack_hdr16(st.pid, dk[nd].inp, 0x09, 0x01, 2, i_l1 >> 7, (uint32_t)((i_l1 & 127u) >> 3));
        memcpy(dk[nd].inp + 16, A, (size_t)st.nB); memcpy(dk[nd].inp + 16 + st.nB, B, (size_t)st.nB);
        dk[nd].inlen = (size_t)(16 + 2 * st.nB); dk[nd].outlen = (size_t)st.nB; nd++;

        dk[nd].desc = "H_COMMIT_NODE (3-ary 64 B, h=0, u=1)"; dk[nd].key = P0; dk[nd].kw = P0w;
        pack_hdr16(st.pid, dk[nd].inp, 0x0A, 0, 0, J, 1);
        memcpy(dk[nd].inp + 16, A, (size_t)st.nB);
        memcpy(dk[nd].inp + 16 + st.nB, B, (size_t)st.nB);
        memcpy(dk[nd].inp + 16 + 2 * st.nB, E, (size_t)st.nB);
        dk[nd].inlen = (size_t)(16 + 3 * st.nB); dk[nd].outlen = (size_t)st.nB; nd++;

        dk[nd].desc = "H_COMMIT_NODE (2-ary root 48 B, h=2, u=0)"; dk[nd].key = P0; dk[nd].kw = P0w;
        pack_hdr16(st.pid, dk[nd].inp, 0x0A, 0, 2, J, 0);
        memcpy(dk[nd].inp + 16, A, (size_t)st.nB);
        memcpy(dk[nd].inp + 16 + st.nB, B, (size_t)st.nB);
        dk[nd].inlen = (size_t)(16 + 2 * st.nB); dk[nd].outlen = (size_t)st.nB; nd++;
    } else {
        int h_com_top = ((st.k_fors + (st.has_kj ? 1 : 0)) <= 16) ? 3 : 4;
        dk[nd].desc = (h_com_top == 3) ? "H_COMMIT_NODE (h=3, u=0)" : "H_COMMIT_NODE (h=4, u=0)"; dk[nd].key = P0; dk[nd].kw = P0w;
        pack_hdr16(st.pid, dk[nd].inp, 0x0A, 0, (uint8_t)h_com_top, J, 0);
        memcpy(dk[nd].inp + 16, A, (size_t)st.nB); memcpy(dk[nd].inp + 16 + st.nB, B, (size_t)st.nB);
        dk[nd].inlen = (size_t)(16 + 2 * st.nB); dk[nd].outlen = (size_t)st.nB; nd++;
    }

    fprintf(f, "  \"domain_kats\": {\n    \"rows\": [\n");
    for (int r = 0; r < nd; r++) {
        uint8_t out[48];
        b3_keyed_xof(dk[r].kw, dk[r].inp, dk[r].inlen, out, dk[r].outlen);
        fprintf(f, "      {\"num\": \"%d\", \"desc\": \"%s\", \"key\": \"", r + 1, dk[r].desc);
        print_hex(f, dk[r].key, 32);
        fprintf(f, "\", \"inp\": \""); print_hex(f, dk[r].inp, dk[r].inlen);
        fprintf(f, "\", \"outlen\": %zu, \"out\": \"", dk[r].outlen);
        print_hex(f, out, dk[r].outlen);
        fprintf(f, "\"}%s\n", r < nd - 1 ? "," : "");
    }
    fprintf(f, "    ]\n  },\n");

    uint8_t ctx_ex[32];
    b3_derive_key("BLINCS-ctx32-v1", (const uint8_t *)"example-context", 15, ctx_ex);
    fprintf(f, "  \"ctx_hash\": {\n");
    fprintf(f, "    \"empty\": \"0000000000000000000000000000000000000000000000000000000000000000\",\n");
    fprintf(f, "    \"example_context_ctx32\": \""); print_hex(f, ctx_ex, 32); fprintf(f, "\"\n  },\n");

    fprintf(f, "  \"multi_chunk_kats\": [\n");
    const size_t mlens[5] = {0, 64, 65, 1024, 1025};
    uint8_t mpat[1025];
    for (int k = 0; k < 1025; k++) mpat[k] = (uint8_t)(k % 251);
    for (int j = 0; j < 5; j++) {
        uint8_t out[32];
        b3_keyed_xof(C32w, mpat, mlens[j], out, 32);
        uint64_t cm = b3_comps_u64(mlens[j]);
        fprintf(f, "    {\"len\": %zu, \"comps\": %llu, \"key\": \"", mlens[j], (unsigned long long)cm);
        print_hex(f, C32, 32);
        fprintf(f, "\", \"out\": \""); print_hex(f, out, 32);
        fprintf(f, "\"}%s\n", j < 4 ? "," : "");
    }
    fprintf(f, "  ],\n");

    uint8_t S_kp[32], pks_kp[MAX_N], v_kp[48], kv_kp[32];
    for (int i = 0; i < 32; i++) S_kp[i] = (uint8_t)i;
    for (int i = 0; i < st.nB; i++) pks_kp[i] = (uint8_t)(0x20 + i);
    keygen_internal(&st, S_kp, pks_kp, v_kp, kv_kp);

    fprintf(f, "  \"keypair\": {\n");
    fprintf(f, "    \"S\": \""); print_hex(f, S_kp, 32); fprintf(f, "\",\n");
    fprintf(f, "    \"pk_seed\": \""); print_hex(f, pks_kp, (size_t)st.nB); fprintf(f, "\",\n");
    fprintf(f, "    \"leaf_0\": \""); print_hex(f, g_top_leaves[0], (size_t)st.nB); fprintf(f, "\",\n");
    fprintf(f, "    \"leaf_1\": \""); print_hex(f, g_top_leaves[1], (size_t)st.nB); fprintf(f, "\",\n");
    fprintf(f, "    \"root\": \""); print_hex(f, v_kp + st.nB, (size_t)st.nB); fprintf(f, "\",\n");
    fprintf(f, "    \"v\": \""); print_hex(f, v_kp, st.v_len); fprintf(f, "\"");
    if (st.has_kdf_vk) {
        fprintf(f, ",\n    \"K_v\": \""); print_hex(f, kv_kp, 32); fprintf(f, "\"\n");
    } else {
        fprintf(f, "\n");
    }
    fprintf(f, "  },\n");

    uint8_t opt_a[32], ctx_a[32], z32[32] = {0};
    uint8_t opt_base = (uint8_t)(0x30u + 4u * (unsigned)mode);
    uint8_t ctx_base = (uint8_t)(0x50u + 4u * (unsigned)mode);
    for (int i = 0; i < 32; i++) { opt_a[i] = (uint8_t)(opt_base + i); ctx_a[i] = (uint8_t)(ctx_base + i); }
    char msg_a_buf[96];
    snprintf(msg_a_buf, sizeof(msg_a_buf), "%s test vector", st.suite_name);
    const char *msg_a = msg_a_buf;
    SignTrace tr_a, tr_b, tr_c;
    int neg_total = 0;
    neg_total += sign_internal_checked(&st, S_kp, v_kp, opt_a, ctx_a, (const uint8_t *)msg_a, strlen(msg_a), &tr_a);
    neg_total += sign_internal_checked(&st, S_kp, v_kp, z32, z32, (const uint8_t *)"", 0, &tr_b);
    neg_total += sign_internal_checked(&st, S_kp, v_kp, z32, ctx_ex, mpat, 1025, &tr_c);

    char desc_a[96];
    snprintf(desc_a, sizeof(desc_a), "Hedged + explicit ctx32 + %zu B ASCII message", strlen(msg_a));
    fprintf(f, "  \"end_to_end\": {\n");
    emit_vec_json(f, &st, "vec_a", desc_a, (const uint8_t *)msg_a, strlen(msg_a), opt_a, ctx_a, &tr_a, 1);
    emit_vec_json(f, &st, "vec_b",
                  (mode == 6) ? "Fixed opt_rand (0^32) + empty ctx32 (0^32) + empty message"
                              : "Deterministic + empty ctx32 (0^32) + empty message",
                  (const uint8_t *)"", 0, z32, z32, &tr_b, 1);
    emit_vec_json(f, &st, "vec_c",
                  (mode == 6) ? "Fixed opt_rand (0^32) + CtxHash(example-context) + 1,025 B multi-chunk message"
                              : "Deterministic + CtxHash(example-context) + 1,025 B multi-chunk message",
                  mpat, 1025, z32, ctx_ex, &tr_c, 0);
    fprintf(f, "  },\n");

    uint8_t wy0[MAX_N] = {0}, wy1[MAX_N], wy2[MAX_N];
    memset(wy1, 0xFF, (size_t)st.nB);
    for (int i = 0; i < st.nB; i++) wy2[i] = (uint8_t)i;
    const uint8_t *wys[3] = {wy0, wy1, wy2};
    const char *wlabels[3] = {"zero", "max", "endianness"};
    fprintf(f, "  \"winternitz_vectors\": {\n");
    for (int w = 0; w < 3; w++) {
        int digs[MAX_L];
        encode_hc_checked(&st, wys[w], digs);
        fprintf(f, "    \"%s\": {\"y\": \"", wlabels[w]);
        print_hex(f, wys[w], (size_t)st.nB);
        fprintf(f, "\", \"V\": %d, \"digits\": [", st.S_fix);
        for (int c = 0; c < st.L; c++) fprintf(f, "%d%s", digs[c], c < st.L - 1 ? ", " : "");
        fprintf(f, "]}%s\n", w < 2 ? "," : "");
    }
    fprintf(f, "  }\n}\n");
    if (ferror(f) != 0 || fclose(f) != 0) {
        perror("write/fclose");
        return 1;
    }
    printf("GENERATED %s cleanly (PID=0x%02x, sig=%zu B, KeyGen + 3 full cached==uncached sigs + %d C negative checks + 3-way Hypercube cross-checks PASSED!)\n",
           outpath, st.pid, st.sig_len, neg_total);
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 1) {
        return generate_suite_json(6, "blincs_0x5f_kat.json");
    }
    if (argc == 3 && strcmp(argv[1], "--0x58") == 0) return generate_suite_json(0, argv[2]);
    if (argc == 3 && strcmp(argv[1], "--0x59") == 0) return generate_suite_json(1, argv[2]);
    if (argc == 3 && strcmp(argv[1], "--0x5A") == 0) return generate_suite_json(2, argv[2]);
    if (argc == 3 && strcmp(argv[1], "--0x5B") == 0) return generate_suite_json(3, argv[2]);
    if (argc == 3 && strcmp(argv[1], "--0x5C") == 0) return generate_suite_json(4, argv[2]);
    if (argc == 3 && strcmp(argv[1], "--0x5D") == 0) return generate_suite_json(5, argv[2]);
    if (argc == 3 && strcmp(argv[1], "--0x5F") == 0) return generate_suite_json(6, argv[2]);
    fprintf(stderr, "Usage: %s [--0x58|--0x59|--0x5A|--0x5B|--0x5C|--0x5D|--0x5F out.json]\n", argv[0]);
    return 1;
}
