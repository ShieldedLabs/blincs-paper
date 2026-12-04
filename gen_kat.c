#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Minimal self-contained standard BLAKE3 (v2021-11-02) supporting hash, keyed_hash (any outlen <= 64), and derive_key. */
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
    /* Supports arbitrary len, outlen <= 64 */
    uint32_t out16[16];
    if (len <= 1024) {
        b3_chunk_cv(key, data, len, 0, flags, 1, out16);
        words_to_bytes(out16, out, outlen);
        return;
    }
    uint32_t stack[55][8]; /* 54 left-subtree CVs + 1 final unmerged chunk CV for up to 2^54 chunks */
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

/* ===== BLINCS-144 (PID = 0x57, n = 20, w = 32, L = 34, FORS = 17 x 2^12, HT = [7,7,7,7,14]) ===== */
#define PID144 0x57u
#define N144   20
#define W144   32
#define L144   34
#define K144   17
#define A144   12
#define T144   4096
#define SIGLEN 8712

static inline void put_le32(uint8_t *p, uint32_t v) {
    p[0]=v&0xFF; p[1]=(v>>8)&0xFF; p[2]=(v>>16)&0xFF; p[3]=(v>>24)&0xFF;
}
static inline void put_le64(uint8_t *p, uint64_t v) {
    for (int i = 0; i < 8; i++) p[i] = (uint8_t)((v >> (8*i)) & 0xFFu);
}
static inline uint64_t get_le64(const uint8_t *p) {
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v |= ((uint64_t)p[i]) << (8*i);
    return v;
}
static inline void pack_hdr16(uint8_t out[16], uint8_t tag, uint8_t a, uint8_t b, uint64_t idx, uint32_t w3) {
    out[0] = PID144; out[1] = tag; out[2] = a; out[3] = b;
    put_le64(out + 4, idx);
    put_le32(out + 12, w3);
}

static void encode_w32(const uint8_t y[20], int digits[34], int *s_out, int *v_out) {
    int s = 0, vsum = 0;
    for (int c = 0; c < 32; c++) {
        int bit = 5 * c;
        int byte_idx = bit >> 3;
        int bit_off = bit & 7;
        uint32_t val = (uint32_t)y[byte_idx] | ((byte_idx + 1 < 20) ? ((uint32_t)y[byte_idx + 1] << 8) : 0u);
        int d = (int)((val >> bit_off) & 31u);
        digits[c] = d;
        s += (31 - d);
        vsum += d;
    }
    digits[32] = s & 31;
    digits[33] = s >> 5;
    vsum += digits[32] + digits[33];
    if (s_out) *s_out = s;
    if (v_out) *v_out = vsum;
}

static void fold_nodes(const uint32_t P[8], uint8_t tag, uint8_t lbyte, uint64_t idx,
                       const uint8_t *leaves, int count, uint8_t root_out[20]) {
    uint8_t cur[34][20], nxt[34][20];
    memcpy(cur, leaves, (size_t)count * 20);
    int n = count, h = 0;
    uint8_t buf[56];
    while (n > 1) {
        int m = 0;
        for (int k = 0; k + 1 < n; k += 2) {
            pack_hdr16(buf, tag, lbyte, (uint8_t)h, idx, (uint32_t)m);
            memcpy(buf + 16, cur[k], 20);
            memcpy(buf + 36, cur[k + 1], 20);
            b3_keyed_1blk(P, buf, 56, nxt[m], 20);
            m++;
        }
        if (n & 1) {
            memcpy(nxt[m], cur[n - 1], 20);
            m++;
        }
        memcpy(cur, nxt, (size_t)m * 20);
        n = m;
        h++;
    }
    memcpy(root_out, cur[0], 20);
}

static void wots_pk(const uint32_t S[8], const uint32_t P[8], uint8_t l, uint64_t i, uint8_t out_pk[20]) {
    uint8_t endpoints[34][20];
    uint8_t hdr[16], pair40[40], cbuf[36];
    for (int pair = 0; pair < 17; pair++) {
        pack_hdr16(hdr, 0x01, l, 1, i, (uint32_t)pair);
        b3_keyed_1blk(S, hdr, 16, pair40, 40);
        for (int half = 0; half < 2; half++) {
            int c = 2 * pair + half;
            uint8_t z[20];
            memcpy(z, pair40 + 20 * half, 20);
            for (int p = 0; p < 31; p++) {
                pack_hdr16(cbuf, 0x07, l, (uint8_t)c, i, (uint32_t)p);
                memcpy(cbuf + 16, z, 20);
                b3_keyed_1blk(P, cbuf, 36, z, 20);
            }
            memcpy(endpoints[c], z, 20);
        }
    }
    fold_nodes(P, 0x08, l, i, &endpoints[0][0], 34, out_pk);
}

static void wots_pk_and_sign(const uint32_t S[8], const uint32_t P[8], uint8_t l, uint64_t i,
                             const uint8_t *msg_opt, uint8_t *sig_out_opt, uint8_t out_pk[20]) {
    int digits[34];
    if (msg_opt && sig_out_opt) encode_w32(msg_opt, digits, NULL, NULL);
    uint8_t endpoints[34][20], hdr[16], pair40[40], cbuf[36];
    for (int pair = 0; pair < 17; pair++) {
        pack_hdr16(hdr, 0x01, l, 1, i, (uint32_t)pair);
        b3_keyed_1blk(S, hdr, 16, pair40, 40);
        for (int half = 0; half < 2; half++) {
            int c = 2 * pair + half;
            uint8_t z[20];
            memcpy(z, pair40 + 20 * half, 20);
            int cut = (msg_opt && sig_out_opt) ? (31 - digits[c]) : -1;
            if (cut == 0) memcpy(sig_out_opt + c * 20, z, 20);
            for (int p = 0; p < 31; p++) {
                pack_hdr16(cbuf, 0x07, l, (uint8_t)c, i, (uint32_t)p);
                memcpy(cbuf + 16, z, 20);
                b3_keyed_1blk(P, cbuf, 36, z, 20);
                if (p + 1 == cut) memcpy(sig_out_opt + c * 20, z, 20);
            }
            memcpy(endpoints[c], z, 20);
        }
    }
    fold_nodes(P, 0x08, l, i, &endpoints[0][0], 34, out_pk);
}

static void wots_sign(const uint32_t S[8], const uint32_t P[8], uint8_t l, uint64_t i,
                      const uint8_t msg[20], uint8_t sig_out[34 * 20]) {
    int digits[34];
    encode_w32(msg, digits, NULL, NULL);
    uint8_t hdr[16], pair40[40], cbuf[36];
    for (int pair = 0; pair < 17; pair++) {
        pack_hdr16(hdr, 0x01, l, 1, i, (uint32_t)pair);
        b3_keyed_1blk(S, hdr, 16, pair40, 40);
        for (int half = 0; half < 2; half++) {
            int c = 2 * pair + half;
            uint8_t z[20];
            memcpy(z, pair40 + 20 * half, 20);
            int steps = 31 - digits[c];
            for (int p = 0; p < steps; p++) {
                pack_hdr16(cbuf, 0x07, l, (uint8_t)c, i, (uint32_t)p);
                memcpy(cbuf + 16, z, 20);
                b3_keyed_1blk(P, cbuf, 36, z, 20);
            }
            memcpy(sig_out + c * 20, z, 20);
        }
    }
}

static void wots_verify_pk(const uint32_t P[8], uint8_t l, uint64_t i,
                           const uint8_t msg[20], const uint8_t sig_in[34 * 20],
                           uint8_t out_pk[20], int *steps_out) {
    int digits[34], vsum = 0;
    encode_w32(msg, digits, NULL, &vsum);
    if (steps_out) *steps_out = vsum;
    uint8_t endpoints[34][20], cbuf[36];
    for (int c = 0; c < 34; c++) {
        uint8_t z[20];
        memcpy(z, sig_in + c * 20, 20);
        int start = 31 - digits[c];
        for (int p = start; p < 31; p++) {
            pack_hdr16(cbuf, 0x07, l, (uint8_t)c, i, (uint32_t)p);
            memcpy(cbuf + 16, z, 20);
            b3_keyed_1blk(P, cbuf, 36, z, 20);
        }
        memcpy(endpoints[c], z, 20);
    }
    fold_nodes(P, 0x08, l, i, &endpoints[0][0], 34, out_pk);
}

static void climb_merkle(const uint32_t P[8], uint8_t lbyte, uint64_t tree_id,
                         uint32_t start_idx, int height, const uint8_t leaf[20],
                         const uint8_t *auth, uint8_t root_out[20]) {
    uint8_t cur[20], buf[56];
    memcpy(cur, leaf, 20);
    for (int h = 0; h < height; h++) {
        uint32_t u = start_idx >> (h + 1);
        int bit = (int)((start_idx >> h) & 1u);
        pack_hdr16(buf, 0x09, lbyte, (uint8_t)h, tree_id, u);
        if (bit == 0) {
            memcpy(buf + 16, cur, 20);
            memcpy(buf + 36, auth + h * 20, 20);
        } else {
            memcpy(buf + 16, auth + h * 20, 20);
            memcpy(buf + 36, cur, 20);
        }
        b3_keyed_1blk(P, buf, 56, cur, 20);
    }
    memcpy(root_out, cur, 20);
}

static void build_sub_tree(const uint32_t P[8], uint8_t lbyte, uint64_t tree_id,
                           uint32_t base_g, int height, const uint8_t *leaves,
                           uint32_t active_local, uint8_t *auth_out, uint8_t root_out[20]) {
    int n = 1 << height;
    uint8_t *cur = (uint8_t *)malloc((size_t)n * 20);
    uint8_t *nxt = (uint8_t *)malloc((size_t)(n / 2) * 20);
    if (!cur || !nxt) { fprintf(stderr, "FATAL OOM in build_sub_tree\n"); exit(1); }
    memcpy(cur, leaves, (size_t)n * 20);
    uint8_t buf[56];
    for (int h = 0; h < height; h++) {
        if (auth_out) {
            uint32_t sib = (active_local >> h) ^ 1u;
            memcpy(auth_out + h * 20, cur + (size_t)sib * 20, 20);
        }
        int half = n >> 1;
        uint32_t parent_base = base_g >> (h + 1);
        for (int u = 0; u < half; u++) {
            pack_hdr16(buf, 0x09, lbyte, (uint8_t)h, tree_id, parent_base + (uint32_t)u);
            memcpy(buf + 16, cur + (size_t)(2*u) * 20, 20);
            memcpy(buf + 36, cur + (size_t)(2*u + 1) * 20, 20);
            b3_keyed_1blk(P, buf, 56, nxt + (size_t)u * 20, 20);
        }
        memcpy(cur, nxt, (size_t)half * 20);
        n = half;
    }
    memcpy(root_out, cur, 20);
    free(cur); free(nxt);
}

static void print_hex(FILE *f, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) fprintf(f, "%02x", b[i]);
}

/* Global layer-4 cache (1-indexed 16,384 x 20B) + leaves */
static uint8_t g_l4_leaves[16384][20];
static uint8_t g_l4_cache[16384][20];

static void keygen_internal(const uint8_t S_b[32], const uint8_t pk_seed[20],
                            uint8_t v_out[40], uint8_t kv_out[32]) {
    uint32_t S[8], P[8];
    uint8_t P_b[32] = {0};
    memcpy(P_b, pk_seed, 20);
    bytes_to_words(S_b, 32, S, 8);
    bytes_to_words(P_b, 32, P, 8);

    for (uint32_t i = 0; i < 16384; i++) {
        wots_pk(S, P, 4, i, g_l4_leaves[i]);
    }
    /* Fold into 1-indexed internal cache: height 1 at [8192..16383], ..., height 14 at [1] */
    uint8_t buf[56];
    for (uint32_t u = 0; u < 8192; u++) {
        pack_hdr16(buf, 0x09, 4, 0, 0, u);
        memcpy(buf + 16, g_l4_leaves[2*u], 20);
        memcpy(buf + 36, g_l4_leaves[2*u + 1], 20);
        b3_keyed_1blk(P, buf, 56, g_l4_cache[8192 + u], 20);
    }
    for (int h = 1; h < 14; h++) {
        uint32_t cnt = 1u << (13 - h);
        uint32_t dst_base = 1u << (13 - h);
        uint32_t src_base = 1u << (14 - h);
        for (uint32_t u = 0; u < cnt; u++) {
            pack_hdr16(buf, 0x09, 4, (uint8_t)h, 0, u);
            memcpy(buf + 16, g_l4_cache[src_base + 2*u], 20);
            memcpy(buf + 36, g_l4_cache[src_base + 2*u + 1], 20);
            b3_keyed_1blk(P, buf, 56, g_l4_cache[dst_base + u], 20);
        }
    }
    memcpy(v_out, pk_seed, 20);
    memcpy(v_out + 20, g_l4_cache[1], 20);
    uint8_t kv_in[36] = {0};
    kv_in[0] = PID144; kv_in[1] = 0x0B;
    memcpy(kv_in + 16, g_l4_cache[1], 20);
    b3_keyed_1blk(P, kv_in, 36, kv_out, 32);
}

/* Minimal standalone SHA-256 (FIPS 180-4) so gen_kat.c emits complete JSON directly */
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

typedef struct {
    uint8_t K_salt[32], R[32], K_v[32], K_1[32], mu[32], K_J[20], X[32];
    uint64_t J;
    int xs[17];
    uint8_t fors_root_0[20], fors_root_16[20];
    uint8_t vals[6][20];
    int l0_digits[34], l0_s, l0_V;
    uint64_t ver_total_comps;
    uint8_t sig[SIGLEN];
    uint8_t sig_b3[32];
    uint8_t sig_sha256[32];
} SignTrace;

static uint64_t b3_comps_u64(size_t msglen) {
    if (msglen == 0) return 1ULL;
    uint64_t blks = ((uint64_t)(msglen - 1) / 64ULL) + 1ULL;
    uint64_t chunks = ((uint64_t)(msglen - 1) / 1024ULL) + 1ULL;
    return blks + chunks - 1ULL;
}

static int verify_sig(const uint8_t *v, size_t v_len,
                      const uint8_t *ctx32, size_t ctx_len,
                      const uint8_t *msg, size_t msglen,
                      const uint8_t *sig, size_t sig_len,
                      uint64_t *comps_out) {
    if (!v || !ctx32 || !sig || v_len != 40 || ctx_len != 32 || sig_len != SIGLEN) {
        return 0;
    }
    uint8_t P_b[32] = {0};
    memcpy(P_b, v, 20);
    uint32_t P[8], Kv[8], K1[8];
    bytes_to_words(P_b, 32, P, 8);

    uint8_t kv_in[36] = {0}, kv_b[32];
    kv_in[0] = PID144; kv_in[1] = 0x0B;
    memcpy(kv_in + 16, v + 20, 20);
    b3_keyed_1blk(P, kv_in, 36, kv_b, 32);
    bytes_to_words(kv_b, 32, Kv, 8);

    uint8_t kmsg_in[96] = {0}, k1_b[32];
    kmsg_in[0] = PID144; kmsg_in[1] = 0x04;
    memcpy(kmsg_in + 32, sig, 32);
    memcpy(kmsg_in + 64, ctx32, 32);
    b3_keyed_xof(Kv, kmsg_in, 96, k1_b, 32);
    bytes_to_words(k1_b, 32, K1, 8);

    uint8_t mu[32];
    b3_keyed_xof(K1, msg, msglen, mu, 32);
    uint64_t J = get_le64(mu) & ((1ULL << 42) - 1ULL);

    uint8_t hsub_in[64] = {0}, X[32];
    hsub_in[0] = PID144; hsub_in[1] = 0x05;
    put_le64(hsub_in + 4, J);
    memcpy(hsub_in + 12, sig + 32, 20);
    memcpy(hsub_in + 32, mu, 32);
    b3_keyed_1blk(Kv, hsub_in, 64, X, 32);

    uint8_t commit_leaves[18][20];
    memcpy(commit_leaves[0], sig + 32, 20);
    size_t off = 52;
    for (int r = 0; r < 17; r++) {
        int bit = 12 * r;
        int bi = bit >> 3, bo = bit & 7;
        uint32_t w = (uint32_t)X[bi] | ((uint32_t)X[bi+1] << 8) | ((bi+2<32)?((uint32_t)X[bi+2]<<16):0u);
        int xr = (int)((w >> bo) & 0xFFFu);
        uint32_t g = (uint32_t)(4096 * r + xr);
        uint8_t lbuf[36], leaf[20];
        pack_hdr16(lbuf, 0x06, 0, 0, J, g);
        memcpy(lbuf + 16, sig + off, 20);
        b3_keyed_1blk(P, lbuf, 36, leaf, 20);
        climb_merkle(P, 0xFF, J, g, 12, leaf, sig + off + 20, commit_leaves[r + 1]);
        off += 13 * 20;
    }
    uint8_t val[20];
    fold_nodes(P, 0x0A, 0, J, &commit_leaves[0][0], 18, val);

    const int hs[5] = {7, 7, 7, 7, 14};
    const int shifts[5] = {0, 7, 14, 21, 28};
    int v_steps_sum = 0;
    for (int l = 0; l < 5; l++) {
        uint64_t idx = J >> shifts[l];
        uint64_t tree_id = idx >> hs[l];
        uint32_t kl = (uint32_t)(idx & ((1ULL << hs[l]) - 1ULL));
        uint8_t pk[20];
        int st = 0;
        wots_verify_pk(P, (uint8_t)l, idx, val, sig + off, pk, &st);
        v_steps_sum += st;
        off += 34 * 20;
        climb_merkle(P, (uint8_t)l, tree_id, kl, hs[l], pk, sig + off, val);
        off += (size_t)hs[l] * 20;
    }
    if (comps_out) {
        *comps_out = 449ULL + b3_comps_u64(msglen) + (uint64_t)v_steps_sum;
    }
    return memcmp(val, v + 20, 20) == 0;
}

/* Rebuilds the layer-4 auth path and root directly from (S, P) without reading g_l4_leaves or g_l4_cache */
static void compute_l4_auth_uncached(const uint32_t S[8], const uint32_t P[8],
                                     uint32_t k4, uint8_t auth_out[14 * 20],
                                     uint8_t root_out[20]) {
    uint8_t (*leaves)[20] = (uint8_t (*)[20])malloc(16384u * 20u);
    if (!leaves) { fprintf(stderr, "FATAL OOM in compute_l4_auth_uncached\n"); exit(1); }
    for (uint32_t i = 0; i < 16384u; i++) {
        wots_pk(S, P, 4, i, leaves[i]);
    }
    build_sub_tree(P, 4, 0, 0, 14, &leaves[0][0], k4, auth_out, root_out);
    free(leaves);
}

static void sign_internal_mode(const uint8_t S_b[32], const uint8_t v[40],
                               const uint8_t opt_rand[32], const uint8_t ctx32[32],
                               const uint8_t *msg, size_t msglen, int use_cache,
                               SignTrace *tr) {
    uint32_t S[8], P[8], Ksalt[8], Kv[8], K1[8];
    uint8_t P_b[32] = {0};
    memcpy(P_b, v, 20);
    bytes_to_words(S_b, 32, S, 8);
    bytes_to_words(P_b, 32, P, 8);

    uint8_t ksalt_in[128] = {0};
    ksalt_in[0] = PID144; ksalt_in[1] = 0x03;
    memcpy(ksalt_in + 24, v, 40);
    memcpy(ksalt_in + 64, opt_rand, 32);
    memcpy(ksalt_in + 96, ctx32, 32);
    b3_keyed_xof(S, ksalt_in, 128, tr->K_salt, 32);
    bytes_to_words(tr->K_salt, 32, Ksalt, 8);
    b3_keyed_xof(Ksalt, msg, msglen, tr->R, 32);

    uint8_t kv_in[36] = {0};
    kv_in[0] = PID144; kv_in[1] = 0x0B;
    memcpy(kv_in + 16, v + 20, 20);
    b3_keyed_1blk(P, kv_in, 36, tr->K_v, 32);
    bytes_to_words(tr->K_v, 32, Kv, 8);

    uint8_t kmsg_in[96] = {0};
    kmsg_in[0] = PID144; kmsg_in[1] = 0x04;
    memcpy(kmsg_in + 32, tr->R, 32);
    memcpy(kmsg_in + 64, ctx32, 32);
    b3_keyed_xof(Kv, kmsg_in, 96, tr->K_1, 32);
    bytes_to_words(tr->K_1, 32, K1, 8);
    b3_keyed_xof(K1, msg, msglen, tr->mu, 32);

    tr->J = get_le64(tr->mu) & ((1ULL << 42) - 1ULL);
    uint8_t hdr[16];
    pack_hdr16(hdr, 0x02, 0, 0, tr->J, 0);
    b3_keyed_1blk(S, hdr, 16, tr->K_J, 20);

    uint8_t hsub_in[64] = {0};
    hsub_in[0] = PID144; hsub_in[1] = 0x05;
    put_le64(hsub_in + 4, tr->J);
    memcpy(hsub_in + 12, tr->K_J, 20);
    memcpy(hsub_in + 32, tr->mu, 32);
    b3_keyed_1blk(Kv, hsub_in, 64, tr->X, 32);

    size_t off = 0;
    memcpy(tr->sig + off, tr->R, 32); off += 32;
    memcpy(tr->sig + off, tr->K_J, 20); off += 20;

    uint8_t commit_leaves[18][20];
    memcpy(commit_leaves[0], tr->K_J, 20);
    uint8_t *tleaves = (uint8_t *)malloc(T144 * 20);
    if (!tleaves) { fprintf(stderr, "FATAL OOM in sign_internal_mode\n"); exit(1); }
    for (int r = 0; r < 17; r++) {
        int bit = 12 * r;
        int bi = bit >> 3, bo = bit & 7;
        uint32_t w = (uint32_t)tr->X[bi] | ((uint32_t)tr->X[bi+1] << 8) | ((bi+2<32)?((uint32_t)tr->X[bi+2]<<16):0u);
        int xr = (int)((w >> bo) & 0xFFFu);
        tr->xs[r] = xr;
        uint32_t base_g = (uint32_t)(r * T144);
        uint8_t pair40[40], lbuf[36], active_sk[20];
        for (int p = 0; p < T144 / 2; p++) {
            uint32_t g0 = base_g + (uint32_t)(2 * p);
            pack_hdr16(hdr, 0x01, 0xFF, 0, tr->J, g0 >> 1);
            b3_keyed_1blk(S, hdr, 16, pair40, 40);
            for (int half = 0; half < 2; half++) {
                uint32_t g = g0 + (uint32_t)half;
                int loc = 2 * p + half;
                if (loc == xr) memcpy(active_sk, pair40 + 20 * half, 20);
                pack_hdr16(lbuf, 0x06, 0, 0, tr->J, g);
                memcpy(lbuf + 16, pair40 + 20 * half, 20);
                b3_keyed_1blk(P, lbuf, 36, tleaves + (size_t)loc * 20, 20);
            }
        }
        memcpy(tr->sig + off, active_sk, 20); off += 20;
        build_sub_tree(P, 0xFF, tr->J, base_g, 12, tleaves, (uint32_t)xr, tr->sig + off, commit_leaves[r + 1]);
        off += 12 * 20;
    }
    free(tleaves);
    memcpy(tr->fors_root_0, commit_leaves[1], 20);
    memcpy(tr->fors_root_16, commit_leaves[17], 20);

    fold_nodes(P, 0x0A, 0, tr->J, &commit_leaves[0][0], 18, tr->vals[0]);
    encode_w32(tr->vals[0], tr->l0_digits, &tr->l0_s, &tr->l0_V);

    const int shifts[5] = {0, 7, 14, 21, 28};
    for (int l = 0; l < 4; l++) {
        uint64_t idx = tr->J >> shifts[l];
        uint64_t tree_id = idx >> 7;
        uint32_t kl = (uint32_t)(idx & 127u);
        uint8_t sub_leaves[128][20];
        for (uint32_t u = 0; u < 128; u++) {
            /* Capture the active leaf WOTS cut in a single pass (matching BLINCS144_SPEC §4.4 schedule) */
            if (u == kl) {
                wots_pk_and_sign(S, P, (uint8_t)l, (tree_id << 7) | u, tr->vals[l], tr->sig + off, sub_leaves[u]);
            } else {
                wots_pk(S, P, (uint8_t)l, (tree_id << 7) | u, sub_leaves[u]);
            }
        }
        off += 34 * 20;
        build_sub_tree(P, (uint8_t)l, tree_id, 0, 7, &sub_leaves[0][0], kl, tr->sig + off, tr->vals[l + 1]);
        off += 7 * 20;
    }
    /* Layer 4 */
    uint32_t k4 = (uint32_t)(tr->J >> 28);
    wots_sign(S, P, 4, k4, tr->vals[4], tr->sig + off);
    off += 34 * 20;
    if (use_cache) {
        /* Recompute height-0 sibling on the fly + read internal siblings from 327,660 B cache (BLINCS144_SPEC §4.3/§4.4) */
        wots_pk(S, P, 4, k4 ^ 1u, tr->sig + off); off += 20;
        for (int h = 1; h < 14; h++) {
            uint32_t cidx = (1u << (14 - h)) + ((k4 >> h) ^ 1u);
            memcpy(tr->sig + off, g_l4_cache[cidx], 20); off += 20;
        }
        memcpy(tr->vals[5], g_l4_cache[1], 20);
    } else {
        /* Full uncached layer-4 rebuild directly from (S, P) without touching globals */
        compute_l4_auth_uncached(S, P, k4, tr->sig + off, tr->vals[5]);
        off += 14 * 20;
    }
    if (off != SIGLEN) { fprintf(stderr, "FATAL off=%zu != %d\n", off, SIGLEN); exit(1); }
    int ok = verify_sig(v, 40, ctx32, 32, msg, msglen, tr->sig, SIGLEN, &tr->ver_total_comps);
    if (!ok) { fprintf(stderr, "FATAL self-verify failed!\n"); exit(1); }
    b3_hash_std(tr->sig, SIGLEN, tr->sig_b3);
    sha256_hash(tr->sig, SIGLEN, tr->sig_sha256);
}

static void run_c_negative_checks(const uint8_t v[40], const uint8_t ctx32[32],
                                  const uint8_t *msg, size_t msglen, const uint8_t sig[SIGLEN]) {
    uint8_t ext[SIGLEN + 1];
    memcpy(ext, sig, SIGLEN); ext[SIGLEN] = 0;
    if (verify_sig(v, 40, ctx32, 32, msg, msglen, sig, SIGLEN - 1, NULL) != 0) exit(2);
    if (verify_sig(v, 40, ctx32, 32, msg, msglen, ext, SIGLEN + 1, NULL) != 0) exit(2);
    static const size_t flip_offs[6] = {0, 32, 52, 4472, 7752, 8711};
    for (int i = 0; i < 6; i++) {
        uint8_t bad[SIGLEN]; memcpy(bad, sig, SIGLEN); bad[flip_offs[i]] ^= 1u;
        if (verify_sig(v, 40, ctx32, 32, msg, msglen, bad, SIGLEN, NULL) != 0) exit(2);
    }
    uint8_t bctx[32]; memcpy(bctx, ctx32, 32); bctx[0] ^= 1u;
    if (verify_sig(v, 40, bctx, 32, msg, msglen, sig, SIGLEN, NULL) != 0) exit(2);
    uint8_t bv[40]; memcpy(bv, v, 40); bv[39] ^= 1u;
    if (verify_sig(bv, 40, ctx32, 32, msg, msglen, sig, SIGLEN, NULL) != 0) exit(2);
    uint8_t *bm = (uint8_t *)malloc(msglen + 1);
    if (!bm) exit(1);
    if (msglen == 0) { bm[0] = 0; if (verify_sig(v, 40, ctx32, 32, bm, 1, sig, SIGLEN, NULL) != 0) exit(2); }
    else { memcpy(bm, msg, msglen); bm[0] ^= 1u; if (verify_sig(v, 40, ctx32, 32, bm, msglen, sig, SIGLEN, NULL) != 0) exit(2); }
    free(bm);
}

static void sign_internal_checked(const uint8_t S_b[32], const uint8_t v[40],
                                  const uint8_t opt_rand[32], const uint8_t ctx32[32],
                                  const uint8_t *msg, size_t msglen, SignTrace *tr) {
    SignTrace tr_uncached;
    sign_internal_mode(S_b, v, opt_rand, ctx32, msg, msglen, 1, tr);
    sign_internal_mode(S_b, v, opt_rand, ctx32, msg, msglen, 0, &tr_uncached);
    if (memcmp(tr->sig, tr_uncached.sig, SIGLEN) != 0 ||
        memcmp(tr->vals[5], tr_uncached.vals[5], 20) != 0) {
        fprintf(stderr, "FATAL cached vs uncached signature mismatch!\n");
        exit(1);
    }
    run_c_negative_checks(v, ctx32, msg, msglen, tr->sig);
}

static void emit_vec_json(FILE *f, const char *name, const char *desc,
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
    fprintf(f, "      \"K_v\": \""); print_hex(f, tr->K_v, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"K_1\": \""); print_hex(f, tr->K_1, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"mu\": \""); print_hex(f, tr->mu, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"J\": %llu,\n", (unsigned long long)tr->J);
    fprintf(f, "      \"J_hex\": \"0x%llx\",\n", (unsigned long long)tr->J);
    fprintf(f, "      \"K_J\": \""); print_hex(f, tr->K_J, 20); fprintf(f, "\",\n");
    fprintf(f, "      \"X\": \""); print_hex(f, tr->X, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"xs\": [");
    for (int r = 0; r < 17; r++) fprintf(f, "%d%s", tr->xs[r], r<16?", ":"");
    fprintf(f, "],\n");
    fprintf(f, "      \"fors_root_0\": \""); print_hex(f, tr->fors_root_0, 20); fprintf(f, "\",\n");
    fprintf(f, "      \"fors_root_16\": \""); print_hex(f, tr->fors_root_16, 20); fprintf(f, "\",\n");
    fprintf(f, "      \"vals\": [");
    for (int l = 0; l < 6; l++) { fprintf(f, "\""); print_hex(f, tr->vals[l], 20); fprintf(f, "\"%s", l<5?", ":""); }
    fprintf(f, "],\n");
    fprintf(f, "      \"l0_digits\": [");
    for (int c = 0; c < 34; c++) fprintf(f, "%d%s", tr->l0_digits[c], c<33?", ":"");
    fprintf(f, "],\n");
    fprintf(f, "      \"l0_s\": %d,\n", tr->l0_s);
    fprintf(f, "      \"l0_V\": %d,\n", tr->l0_V);
    fprintf(f, "      \"verify_comps\": %llu,\n", (unsigned long long)tr->ver_total_comps);
    fprintf(f, "      \"sig_blake3\": \""); print_hex(f, tr->sig_b3, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"sig_sha256\": \""); print_hex(f, tr->sig_sha256, 32); fprintf(f, "\",\n");
    fprintf(f, "      \"sig_hex\": \""); print_hex(f, tr->sig, SIGLEN); fprintf(f, "\"\n");
    fprintf(f, "    }%s\n", comma ? "," : "");
}

int main(int argc, char **argv) {
    const char *outpath = (argc > 1) ? argv[1] : "blincs144_0x57_kat.json";
    FILE *f = fopen(outpath, "wb");
    if (!f) { perror("fopen"); return 1; }

    /* Fixtures matching BLINCS_SPEC style, scaled cleanly to n=20 B */
    uint8_t A[20], B[20], V40[40], O32[32], C32[32], S0[32], P0[32] = {0}, Kv0[32];
    for (int i = 0; i < 20; i++) { A[i] = (uint8_t)i; B[i] = (uint8_t)(0x14 + i); }
    memcpy(V40, A, 20); memcpy(V40 + 20, B, 20);
    for (int i = 0; i < 32; i++) {
        O32[i] = (uint8_t)(0x28 + i);
        C32[i] = (uint8_t)(0x48 + i);
        S0[i]  = (uint8_t)(0x80 + i);
    }
    memcpy(P0, A, 20);
    uint32_t S0w[8], P0w[8], O32w[8], C32w[8], Kv0w[8];
    bytes_to_words(S0, 32, S0w, 8);
    bytes_to_words(P0, 32, P0w, 8);
    bytes_to_words(O32, 32, O32w, 8);
    bytes_to_words(C32, 32, C32w, 8);

    uint8_t kv0_in[36] = {0};
    kv0_in[0] = PID144; kv0_in[1] = 0x0B; memcpy(kv0_in + 16, B, 20);
    b3_keyed_1blk(P0w, kv0_in, 36, Kv0, 32);
    bytes_to_words(Kv0, 32, Kv0w, 8);

    uint64_t J = 0x12345ULL, i_l1 = J >> 7;
    uint32_t g = 4096u * 2u + 5u;
    uint8_t M0[3] = {0x00, 0x80, 0xFF};

    fprintf(f, "{\n");
    fprintf(f, "  \"suite\": \"BLINCS-BLAKE3-q40-160-w32-7-7-7-7-14\",\n");
    fprintf(f, "  \"pid\": \"0x57\",\n");

    /* Domain KATs (14 rows: 01..0B + raw H_SALT/H_MSG) */
    struct { const char *desc; const uint8_t *key; const uint32_t *kw; uint8_t inp[128]; size_t inlen; size_t outlen; } dk[14];
    memset(dk, 0, sizeof(dk));
    /* 1 */ dk[0].desc = "PRF_PAIR (FORS g=0x2005)"; dk[0].key = S0; dk[0].kw = S0w;
            pack_hdr16(dk[0].inp, 0x01, 0xFF, 0, J, g >> 1); dk[0].inlen = 16; dk[0].outlen = 40;
    /* 2 */ dk[1].desc = "PRF_PAIR (WOTS l=1, c=5)"; dk[1].key = S0; dk[1].kw = S0w;
            pack_hdr16(dk[1].inp, 0x01, 0x01, 1, i_l1, 5 >> 1); dk[1].inlen = 16; dk[1].outlen = 40;
    /* 3 */ dk[2].desc = "PRF_KEY (J=0x12345)"; dk[2].key = S0; dk[2].kw = S0w;
            pack_hdr16(dk[2].inp, 0x02, 0, 0, J, 0); dk[2].inlen = 16; dk[2].outlen = 20;
    /* 4 */ dk[3].desc = "KDF_SALT (128 B)"; dk[3].key = S0; dk[3].kw = S0w;
            dk[3].inp[0]=PID144; dk[3].inp[1]=0x03; memcpy(dk[3].inp+24, V40, 40); memcpy(dk[3].inp+64, O32, 32); memcpy(dk[3].inp+96, C32, 32);
            dk[3].inlen = 128; dk[3].outlen = 32;
    /* 5 */ dk[4].desc = "H_SALT (raw M0)"; dk[4].key = O32; dk[4].kw = O32w;
            memcpy(dk[4].inp, M0, 3); dk[4].inlen = 3; dk[4].outlen = 32;
    /* 6 */ dk[5].desc = "KDF_VK (36 B)"; dk[5].key = P0; dk[5].kw = P0w;
            memcpy(dk[5].inp, kv0_in, 36); dk[5].inlen = 36; dk[5].outlen = 32;
    /* 7 */ dk[6].desc = "KDF_MSG (96 B)"; dk[6].key = Kv0; dk[6].kw = Kv0w;
            dk[6].inp[0]=PID144; dk[6].inp[1]=0x04; memcpy(dk[6].inp+32, O32, 32); memcpy(dk[6].inp+64, C32, 32);
            dk[6].inlen = 96; dk[6].outlen = 32;
    /* 8 */ dk[7].desc = "H_SUBSET (64 B)"; dk[7].key = Kv0; dk[7].kw = Kv0w;
            dk[7].inp[0]=PID144; dk[7].inp[1]=0x05; put_le64(dk[7].inp+4, J); memcpy(dk[7].inp+12, A, 20); memcpy(dk[7].inp+32, O32, 32);
            dk[7].inlen = 64; dk[7].outlen = 32;
    /* 9 */ dk[8].desc = "H_MSG (raw M0)"; dk[8].key = C32; dk[8].kw = C32w;
            memcpy(dk[8].inp, M0, 3); dk[8].inlen = 3; dk[8].outlen = 32;
    /* 10*/ dk[9].desc = "FORS_LEAF (36 B)"; dk[9].key = P0; dk[9].kw = P0w;
            pack_hdr16(dk[9].inp, 0x06, 0, 0, J, g); memcpy(dk[9].inp+16, A, 20); dk[9].inlen = 36; dk[9].outlen = 20;
    /* 11*/ dk[10].desc = "CHAIN_STEP (l=1, c=5, p=9)"; dk[10].key = P0; dk[10].kw = P0w;
            pack_hdr16(dk[10].inp, 0x07, 1, 5, i_l1, 9); memcpy(dk[10].inp+16, A, 20); dk[10].inlen = 36; dk[10].outlen = 20;
    /* 12*/ dk[11].desc = "WOTS_OTK_NODE (l=1, h=5, u=0)"; dk[11].key = P0; dk[11].kw = P0w;
            pack_hdr16(dk[11].inp, 0x08, 1, 5, i_l1, 0); memcpy(dk[11].inp+16, A, 20); memcpy(dk[11].inp+36, B, 20); dk[11].inlen = 56; dk[11].outlen = 20;
    /* 13*/ dk[12].desc = "NODE (FORS h=2)"; dk[12].key = P0; dk[12].kw = P0w;
            pack_hdr16(dk[12].inp, 0x09, 0xFF, 2, J, g >> 3); memcpy(dk[12].inp+16, A, 20); memcpy(dk[12].inp+36, B, 20); dk[12].inlen = 56; dk[12].outlen = 20;
    /* 14*/ dk[13].desc = "H_COMMIT_NODE (h=4, u=0)"; dk[13].key = P0; dk[13].kw = P0w;
            pack_hdr16(dk[13].inp, 0x0A, 0, 4, J, 0); memcpy(dk[13].inp+16, A, 20); memcpy(dk[13].inp+36, B, 20); dk[13].inlen = 56; dk[13].outlen = 20;

    fprintf(f, "  \"domain_kats\": {\n    \"rows\": [\n");
    for (int r = 0; r < 14; r++) {
        uint8_t out[40];
        b3_keyed_xof(dk[r].kw, dk[r].inp, dk[r].inlen, out, dk[r].outlen);
        fprintf(f, "      {\"num\": \"%d\", \"desc\": \"%s\", \"key\": \"", r + 1, dk[r].desc);
        print_hex(f, dk[r].key, 32);
        fprintf(f, "\", \"inp\": \""); print_hex(f, dk[r].inp, dk[r].inlen);
        fprintf(f, "\", \"outlen\": %zu, \"out\": \"", dk[r].outlen);
        print_hex(f, out, dk[r].outlen);
        fprintf(f, "\"}%s\n", r < 13 ? "," : "");
    }
    fprintf(f, "    ]\n  },\n");

    /* CtxHash & Multi-chunk raw-message KATs */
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

    /* Keypair + 3 full end-to-end signatures */
    uint8_t S_kp[32], pks_kp[20], v_kp[40], kv_kp[32];
    for (int i = 0; i < 32; i++) S_kp[i] = (uint8_t)i;
    for (int i = 0; i < 20; i++) pks_kp[i] = (uint8_t)(0x20 + i);
    keygen_internal(S_kp, pks_kp, v_kp, kv_kp);

    fprintf(f, "  \"keypair\": {\n");
    fprintf(f, "    \"S\": \""); print_hex(f, S_kp, 32); fprintf(f, "\",\n");
    fprintf(f, "    \"pk_seed\": \""); print_hex(f, pks_kp, 20); fprintf(f, "\",\n");
    fprintf(f, "    \"leaf_0\": \""); print_hex(f, g_l4_leaves[0], 20); fprintf(f, "\",\n");
    fprintf(f, "    \"leaf_1\": \""); print_hex(f, g_l4_leaves[1], 20); fprintf(f, "\",\n");
    fprintf(f, "    \"root\": \""); print_hex(f, v_kp + 20, 20); fprintf(f, "\",\n");
    fprintf(f, "    \"v\": \""); print_hex(f, v_kp, 40); fprintf(f, "\",\n");
    fprintf(f, "    \"K_v\": \""); print_hex(f, kv_kp, 32); fprintf(f, "\"\n  },\n");

    uint8_t opt_a[32], ctx_a[32], z32[32] = {0};
    for (int i = 0; i < 32; i++) { opt_a[i] = (uint8_t)(0x34 + i); ctx_a[i] = (uint8_t)(0x54 + i); }
    const char *msg_a = "BLINCS-BLAKE3-q40-160-w32-7-7-7-7-14 test vector";
    SignTrace tr_a, tr_b, tr_c;
    sign_internal_checked(S_kp, v_kp, opt_a, ctx_a, (const uint8_t *)msg_a, strlen(msg_a), &tr_a);
    sign_internal_checked(S_kp, v_kp, z32, z32, (const uint8_t *)"", 0, &tr_b);
    sign_internal_checked(S_kp, v_kp, z32, ctx_ex, mpat, 1025, &tr_c);

    fprintf(f, "  \"end_to_end\": {\n");
    emit_vec_json(f, "vec_a", "Hedged + explicit ctx32 + 48 B ASCII message", (const uint8_t *)msg_a, strlen(msg_a), opt_a, ctx_a, &tr_a, 1);
    emit_vec_json(f, "vec_b", "Deterministic + empty ctx32 (0^32) + empty message", (const uint8_t *)"", 0, z32, z32, &tr_b, 1);
    emit_vec_json(f, "vec_c", "Deterministic + CtxHash(example-context) + 1,025 B multi-chunk message", mpat, 1025, z32, ctx_ex, &tr_c, 0);
    fprintf(f, "  },\n");

    /* Winternitz boundary + endianness vectors */
    uint8_t wy0[20] = {0}, wy1[20], wy2[20];
    memset(wy1, 0xFF, 20);
    for (int i = 0; i < 20; i++) wy2[i] = (uint8_t)i;
    const uint8_t *wys[3] = {wy0, wy1, wy2};
    const char *wlabels[3] = {"zero", "max", "endianness"};
    fprintf(f, "  \"winternitz_vectors\": {\n");
    for (int w = 0; w < 3; w++) {
        int digs[34], ws = 0, wv = 0;
        encode_w32(wys[w], digs, &ws, &wv);
        fprintf(f, "    \"%s\": {\"y\": \"", wlabels[w]);
        print_hex(f, wys[w], 20);
        fprintf(f, "\", \"s\": %d, \"V\": %d, \"digits\": [", ws, wv);
        for (int c = 0; c < 34; c++) fprintf(f, "%d%s", digs[c], c < 33 ? ", " : "");
        fprintf(f, "]}%s\n", w < 2 ? "," : "");
    }
    fprintf(f, "  }\n}\n");
    if (ferror(f) != 0 || fclose(f) != 0) {
        perror("write/fclose");
        return 1;
    }
    printf("GENERATED %s cleanly (KeyGen + 3 full 8,712 B cached==uncached signatures + 33 C negative checks passed!)\n", outpath);
    return 0;
}
