/*
 * Standalone C11 reference implementation and KAT verifier for BLINCS-128 (PID = 0x60):
 *   BLINCS-BLAKE3-q1e9-128-w4c-f16a9-t4-7-8-16
 *
 * Self-contained unmodified BLAKE3 (hash, keyed_hash, keyed_xof_block at 64*t for t < 2^58,
 * derive_key), full 65,536-leaf KeyGen, Sign (normative smallest ctr_f and ctr_w < 2^21),
 * and single-pass Verify (exact 469 + c_M compressions).
 *
 * Build & run:
 *   cc -std=c11 -O3 -Wall -Wextra -Werror gen_kat.c -o gen_kat && ./gen_kat
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BLINCS_PID        0x60u
#define BLINCS_N          16u
#define BLINCS_VK_LEN     32u
#define BLINCS_SIG_LEN    6240u
#define FORS_K            16u
#define FORS_A            9u
#define FORS_T            512u
#define H_L0              7u
#define H_L1              8u
#define H_L2              16u
#define L2_LEAVES         (1u << H_L2)
#define WOTS_LEN          64u
#define WOTS_PAIRS        32u
#define WOTS_STEPS        3u
#define WOTS_SIGMA        68u
#define CTR_W_LIMIT       (1u << 21)

/* -------------------------------------------------------------------------
 * Minimal unmodified standard BLAKE3
 * ------------------------------------------------------------------------- */
static const uint32_t B3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};
static const uint8_t B3_PERM[16] = {2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8};

enum {
    F_CHUNK_START = 1u, F_CHUNK_END = 2u, F_PARENT = 4u, F_ROOT = 8u,
    F_KEYED_HASH = 16u, F_DERIVE_CTX = 32u, F_DERIVE_MAT = 64u
};

static inline uint32_t rotr32(uint32_t x, unsigned n) { return (x >> n) | (x << (32u - n)); }

static inline uint32_t load32le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline uint16_t load16le(const uint8_t *p) {
    return (uint16_t)((uint16_t)p[0] | ((uint16_t)p[1] << 8));
}
static inline void store32le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}

static inline void g_round(uint32_t s[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7);
}

static void b3_compress(const uint32_t cv[8], const uint32_t m_in[16], uint64_t counter,
                        uint32_t block_len, uint32_t flags, uint32_t out[8]) {
    uint32_t s[16], m[16], tmp[16];
    for (size_t i = 0; i < 8; i++) s[i] = cv[i];
    s[8] = B3_IV[0]; s[9] = B3_IV[1]; s[10] = B3_IV[2]; s[11] = B3_IV[3];
    s[12] = (uint32_t)counter; s[13] = (uint32_t)(counter >> 32);
    s[14] = block_len; s[15] = flags;
    memcpy(m, m_in, sizeof(m));
    for (int r = 0; r < 7; r++) {
        g_round(s, 0, 4,  8, 12, m[0],  m[1]);
        g_round(s, 1, 5,  9, 13, m[2],  m[3]);
        g_round(s, 2, 6, 10, 14, m[4],  m[5]);
        g_round(s, 3, 7, 11, 15, m[6],  m[7]);
        g_round(s, 0, 5, 10, 15, m[8],  m[9]);
        g_round(s, 1, 6, 11, 12, m[10], m[11]);
        g_round(s, 2, 7,  8, 13, m[12], m[13]);
        g_round(s, 3, 4,  9, 14, m[14], m[15]);
        if (r < 6) {
            for (size_t i = 0; i < 16; i++) tmp[i] = m[B3_PERM[i]];
            memcpy(m, tmp, sizeof(m));
        }
    }
    for (size_t i = 0; i < 8; i++) out[i] = s[i] ^ s[i + 8];
}

static void bytes_to_words8(const uint8_t in[32], uint32_t out[8]) {
    for (size_t i = 0; i < 8; i++) out[i] = load32le(in + 4 * i);
}
static void words8_to_bytes(const uint32_t in[8], uint8_t *out, size_t n) {
    uint8_t buf[32];
    for (size_t i = 0; i < 8; i++) store32le(buf + 4 * i, in[i]);
    memcpy(out, buf, n);
}

static void b3_xof_block(const uint32_t kw[8], const uint8_t *data, size_t len, uint64_t t,
                         uint8_t *out, size_t out_len) {
    uint8_t blk[64];
    uint32_t mw[16], ow[8];
    memset(blk, 0, sizeof(blk));
    if (len) memcpy(blk, data, len);
    for (size_t i = 0; i < 16; i++) mw[i] = load32le(blk + 4 * i);
    b3_compress(kw, mw, t, (uint32_t)len, F_KEYED_HASH | F_CHUNK_START | F_CHUNK_END | F_ROOT, ow);
    words8_to_bytes(ow, out, out_len);
}

static void b3_chunk(const uint32_t key[8], const uint8_t *data, size_t len,
                     uint64_t idx, uint32_t flags, int is_root, uint32_t out[8]) {
    uint32_t cv[8];
    memcpy(cv, key, sizeof(cv));
    size_t pos = 0;
    do {
        uint8_t blk[64];
        uint32_t mw[16];
        size_t take = (len - pos > 64) ? 64 : (len - pos);
        memset(blk, 0, sizeof(blk));
        if (take) memcpy(blk, data + pos, take);
        for (size_t i = 0; i < 16; i++) mw[i] = load32le(blk + 4 * i);
        uint32_t f = flags;
        if (pos == 0) f |= F_CHUNK_START;
        if (pos + take == len) {
            f |= F_CHUNK_END;
            if (is_root) f |= F_ROOT;
        }
        b3_compress(cv, mw, idx, (uint32_t)take, f, cv);
        pos += take;
    } while (pos < len);
    memcpy(out, cv, sizeof(cv));
}

static void b3_subtree(const uint32_t key[8], const uint8_t *data, size_t len,
                       uint64_t first_chunk, uint32_t flags, int is_root, uint32_t out[8]) {
    if (len <= 1024) {
        b3_chunk(key, data, len, first_chunk, flags, is_root, out);
        return;
    }
    size_t left_chunks = 1;
    while (left_chunks * 2048 < len) left_chunks *= 2;
    size_t split = left_chunks * 1024;
    uint32_t lr[16];
    b3_subtree(key, data, split, first_chunk, flags, 0, lr);
    b3_subtree(key, data + split, len - split, first_chunk + left_chunks, flags, 0, lr + 8);
    b3_compress(key, lr, 0, 64, flags | F_PARENT | (is_root ? F_ROOT : 0u), out);
}

static void b3_hash_mode(const uint32_t key[8], const uint8_t *data, size_t len, uint32_t flags, uint8_t out[32]) {
    uint32_t ow[8];
    b3_subtree(key, data, len, 0, flags, 1, ow);
    words8_to_bytes(ow, out, 32);
}

static void b3_keyed_hash(const uint8_t key[32], const uint8_t *data, size_t len, uint8_t out[32]) {
    uint32_t kw[8];
    bytes_to_words8(key, kw);
    b3_hash_mode(kw, data, len, F_KEYED_HASH, out);
}

static void b3_derive_key(const char *ctx, const uint8_t *mat, size_t mat_len, uint8_t out[32]) {
    uint32_t ctx_w[8];
    b3_subtree(B3_IV, (const uint8_t *)ctx, strlen(ctx), 0, F_DERIVE_CTX, 1, ctx_w);
    b3_hash_mode(ctx_w, mat, mat_len, F_DERIVE_MAT, out);
}

/* -------------------------------------------------------------------------
 * BLINCS-128 (0x60) counter-tweak helpers (all t < 2^58)
 * ------------------------------------------------------------------------- */
static inline uint64_t pid_shift(void) { return ((uint64_t)BLINCS_PID) << 46; }
static inline uint64_t t_k_v(void) { return (0x1ULL << 54) | pid_shift(); }
static inline uint64_t t_k_1(void) { return (0x2ULL << 54) | pid_shift(); }
static inline uint64_t t_h_subset(uint32_t cf) { return (0x3ULL << 54) | pid_shift() | cf; }
static inline uint64_t t_fors_prf(uint32_t j, uint16_t pair) { return (0x4ULL << 54) | pid_shift() | ((uint64_t)j << 12) | pair; }
static inline uint64_t t_fors_leaf(uint32_t j, uint16_t g) { return (0x5ULL << 54) | ((uint64_t)j << 13) | g; }
static inline uint64_t t_fors_node(uint32_t j, uint8_t h, uint16_t u) { return (0x6ULL << 54) | ((uint64_t)j << 16) | ((uint64_t)h << 12) | u; }
static inline uint64_t t_h_commit(uint32_t j, uint8_t lvl, uint8_t q) { return (0x7ULL << 54) | ((uint64_t)j << 4) | ((uint64_t)lvl << 2) | q; }
static inline uint64_t t_wots_prf(uint8_t l, uint32_t gi, uint8_t pair) { return (0x8ULL << 54) | pid_shift() | ((uint64_t)l << 36) | ((uint64_t)gi << 5) | pair; }
static inline uint64_t t_wots_chain(uint8_t l, uint32_t gi, uint8_t c, uint8_t s) { return (0x9ULL << 54) | ((uint64_t)l << 39) | ((uint64_t)gi << 8) | ((uint64_t)c << 2) | s; }
static inline uint64_t t_wots_otk(uint8_t l, uint32_t gi, uint8_t lvl, uint8_t q) { return (0xAULL << 54) | ((uint64_t)l << 37) | ((uint64_t)gi << 6) | ((uint64_t)lvl << 4) | q; }
static inline uint64_t t_ht_node(uint8_t l, uint32_t tr, uint8_t h, uint16_t u) { return (0xBULL << 54) | ((uint64_t)l << 44) | ((uint64_t)tr << 20) | ((uint64_t)h << 15) | u; }
static inline uint64_t t_h_wots(uint8_t l, uint32_t gi, uint32_t cw) { return (0xCULL << 54) | ((uint64_t)l << 52) | ((uint64_t)gi << 21) | cw; }
static inline uint64_t t_kdf_salt(void) { return (0xDULL << 54) | pid_shift(); }

/* -------------------------------------------------------------------------
 * BLINCS-128 (0x60) core primitives: Fold4, WOTS+C, FORS, Hypertree
 * ------------------------------------------------------------------------- */
static void expand_pub_key(const uint8_t pk_seed[16], uint8_t pub_key[32]) {
    static const uint8_t label[15] = "BLINCS-128-PUB";
    memcpy(pub_key, pk_seed, 16);
    memcpy(pub_key + 16, label, 15);
    pub_key[31] = BLINCS_PID;
}

static unsigned decode_wots_digits(const uint8_t h16[16], uint8_t digits[64]) {
    unsigned sum = 0;
    for (size_t i = 0; i < 16; i++) {
        uint8_t b = h16[i];
        digits[4 * i + 0] = (uint8_t)(b & 3u);
        digits[4 * i + 1] = (uint8_t)((b >> 2) & 3u);
        digits[4 * i + 2] = (uint8_t)((b >> 4) & 3u);
        digits[4 * i + 3] = (uint8_t)((b >> 6) & 3u);
        sum += (unsigned)digits[4 * i + 0] + digits[4 * i + 1] + digits[4 * i + 2] + digits[4 * i + 3];
    }
    return sum;
}

static int parse_subset(const uint8_t x0[32], uint32_t *j_out, uint16_t fors_idx[16]) {
    if ((load16le(x0 + 4) & 0x3FFFu) != 0u) return 0;
    *j_out = load32le(x0) & 0x7FFFFFFFu;
    for (size_t m = 0; m < FORS_K; m++) {
        size_t bit = m * 9u, byte = 8u + (bit >> 3), sh = bit & 7u;
        fors_idx[m] = (uint16_t)((load16le(x0 + byte) >> sh) & 0x1FFu);
    }
    return 1;
}

static void fold_h_commit(const uint32_t pub_w[8], uint32_t j, const uint8_t roots[16][16], uint8_t out[16]) {
    uint8_t mid[4][16];
    for (uint8_t q = 0; q < 4; q++) {
        b3_xof_block(pub_w, roots[4 * q], 64, t_h_commit(j, 0, q), mid[q], 16);
    }
    b3_xof_block(pub_w, mid[0], 64, t_h_commit(j, 1, 0), out, 16);
}

static void fold_wots_otk(const uint32_t pub_w[8], uint8_t l, uint32_t gi, const uint8_t pk64[64][16], uint8_t out[16]) {
    uint8_t m0[16][16], m1[4][16];
    for (uint8_t q = 0; q < 16; q++) b3_xof_block(pub_w, pk64[4 * q], 64, t_wots_otk(l, gi, 0, q), m0[q], 16);
    for (uint8_t q = 0; q < 4; q++)  b3_xof_block(pub_w, m0[4 * q],   64, t_wots_otk(l, gi, 1, q), m1[q], 16);
    b3_xof_block(pub_w, m1[0], 64, t_wots_otk(l, gi, 2, 0), out, 16);
}

static void wots_pk_leaf(const uint32_t sk_w[8], const uint32_t pub_w[8], uint8_t l, uint32_t gi, uint8_t out[16]) {
    uint8_t pk64[64][16], raw[32];
    for (uint8_t p = 0; p < WOTS_PAIRS; p++) {
        b3_xof_block(sk_w, NULL, 0, t_wots_prf(l, gi, p), raw, 32);
        for (uint8_t k = 0; k < 2; k++) {
            uint8_t c = (uint8_t)(2u * p + k);
            uint8_t cur[16];
            memcpy(cur, raw + 16u * k, 16);
            for (uint8_t s = 0; s < WOTS_STEPS; s++) {
                b3_xof_block(pub_w, cur, 16, t_wots_chain(l, gi, c, s), cur, 16);
            }
            memcpy(pk64[c], cur, 16);
        }
    }
    fold_wots_otk(pub_w, l, gi, pk64, out);
}

static uint32_t wots_sign(const uint32_t sk_w[8], const uint32_t pub_w[8], uint8_t l, uint32_t gi,
                          const uint8_t target[16], uint8_t sig_out[64][16]) {
    uint8_t h16[16], digits[64], raw[32];
    uint32_t cw = 0;
    for (; cw < CTR_W_LIMIT; cw++) {
        b3_xof_block(pub_w, target, 16, t_h_wots(l, gi, cw), h16, 16);
        if (decode_wots_digits(h16, digits) == WOTS_SIGMA) break;
    }
    if (cw >= CTR_W_LIMIT) { fprintf(stderr, "CTR_W exhausted\n"); exit(1); }
    for (uint8_t p = 0; p < WOTS_PAIRS; p++) {
        b3_xof_block(sk_w, NULL, 0, t_wots_prf(l, gi, p), raw, 32);
        for (uint8_t k = 0; k < 2; k++) {
            uint8_t c = (uint8_t)(2u * p + k);
            uint8_t cur[16];
            memcpy(cur, raw + 16u * k, 16);
            for (uint8_t s = 0; s < (uint8_t)(WOTS_STEPS - digits[c]); s++) {
                b3_xof_block(pub_w, cur, 16, t_wots_chain(l, gi, c, s), cur, 16);
            }
            memcpy(sig_out[c], cur, 16);
        }
    }
    return cw;
}

static inline size_t top_slot(size_t h, size_t u) { return (1u << (H_L2 - h)) + u; }

typedef struct {
    uint32_t sk_w[8];
    uint32_t pub_w[8];
    uint32_t kv_w[8];
    uint8_t  vk[32];
    uint8_t  l2_cache[L2_LEAVES][16];
} blincs_key;

static void blincs_keygen(blincs_key *kp, const uint8_t seed[32]) {
    static const char *CTX_S = "BLINCS-BLAKE3-q1e9-128-w4c-f16a9-t4-7-8-16 secret seed";
    static const char *CTX_P = "BLINCS-BLAKE3-q1e9-128-w4c-f16a9-t4-7-8-16 public seed";
    uint8_t sk[32], pk_full[32], pub_key[32], kv[32];
    b3_derive_key(CTX_S, seed, 32, sk);
    b3_derive_key(CTX_P, seed, 32, pk_full);
    expand_pub_key(pk_full, pub_key);
    bytes_to_words8(sk, kp->sk_w);
    bytes_to_words8(pub_key, kp->pub_w);
    memcpy(kp->vk, pk_full, 16);

    uint8_t (*lvl)[16] = malloc(L2_LEAVES * 16u);
    if (!lvl) exit(1);
    for (uint32_t k = 0; k < L2_LEAVES; k++) wots_pk_leaf(kp->sk_w, kp->pub_w, 2, k, lvl[k]);
    for (uint8_t h = 1; h <= H_L2; h++) {
        size_t cnt = L2_LEAVES >> h;
        for (size_t u = 0; u < cnt; u++) {
            uint8_t pair[32];
            memcpy(pair, lvl[2 * u], 16);
            memcpy(pair + 16, lvl[2 * u + 1], 16);
            b3_xof_block(kp->pub_w, pair, 32, t_ht_node(2, 0, h, (uint16_t)u), lvl[u], 16);
            memcpy(kp->l2_cache[top_slot(h, u)], lvl[u], 16);
        }
    }
    memcpy(kp->vk + 16, lvl[0], 16);
    free(lvl);
    b3_xof_block(kp->pub_w, kp->vk + 16, 16, t_k_v(), kv, 32);
    bytes_to_words8(kv, kp->kv_w);
}

static void build_subtree(const blincs_key *kp, uint8_t layer, uint32_t tree, size_t hl,
                          uint16_t target_leaf, uint8_t root_out[16], uint8_t sibs_out[][16]) {
    size_t n = (size_t)1u << hl;
    uint8_t lvl[256][16];
    uint32_t gi_base = tree << hl;
    for (size_t k = 0; k < n; k++) wots_pk_leaf(kp->sk_w, kp->pub_w, layer, gi_base + (uint32_t)k, lvl[k]);
    for (size_t w = 0; w < hl; w++) {
        memcpy(sibs_out[w], lvl[(target_leaf >> w) ^ 1u], 16);
        size_t cnt = n >> (w + 1u);
        for (size_t u = 0; u < cnt; u++) {
            uint8_t pair[32];
            memcpy(pair, lvl[2 * u], 16);
            memcpy(pair + 16, lvl[2 * u + 1], 16);
            b3_xof_block(kp->pub_w, pair, 32, t_ht_node(layer, tree, (uint8_t)(w + 1u), (uint16_t)u), lvl[u], 16);
        }
    }
    memcpy(root_out, lvl[0], 16);
}

static void blincs_sign(const blincs_key *kp, const uint8_t opt_rand[32], const uint8_t *msg, size_t msg_len,
                        uint8_t sig[BLINCS_SIG_LEN]) {
    uint8_t kdf_in[64], k_salt[32], r[32], k_1[32], mu[32], x0[32];
    memcpy(kdf_in, kp->vk, 32);
    memcpy(kdf_in + 32, opt_rand, 32);
    b3_xof_block(kp->sk_w, kdf_in, 64, t_kdf_salt(), k_salt, 32);
    b3_keyed_hash(k_salt, msg, msg_len, r);
    b3_xof_block(kp->kv_w, r, 32, t_k_1(), k_1, 32);
    b3_keyed_hash(k_1, msg, msg_len, mu);

    uint32_t ctr_f = 0, j = 0;
    uint16_t fors_idx[16];
    for (;; ctr_f++) {
        b3_xof_block(kp->kv_w, mu, 32, t_h_subset(ctr_f), x0, 32);
        if (parse_subset(x0, &j, fors_idx)) break;
    }

    uint32_t gi[3]   = { j, j >> H_L0, j >> (H_L0 + H_L1) };
    uint32_t tree[3] = { gi[0] >> H_L0, gi[1] >> H_L1, 0u };
    uint16_t leaf[3] = { (uint16_t)(gi[0] & 0x7Fu), (uint16_t)(gi[1] & 0xFFu), (uint16_t)(gi[2] & 0xFFFFu) };

    uint8_t fors_leaves[16][16], fors_sibs[9][16][16], fors_roots[16][16];
    for (size_t m = 0; m < FORS_K; m++) {
        uint8_t lvl[512][16], raw[32];
        for (size_t idx = 0; idx < FORS_T; idx += 2) {
            uint16_t g0 = (uint16_t)(m * FORS_T + idx);
            b3_xof_block(kp->sk_w, NULL, 0, t_fors_prf(j, (uint16_t)(g0 >> 1)), raw, 32);
            if (idx == fors_idx[m]) memcpy(fors_leaves[m], raw, 16);
            if (idx + 1u == fors_idx[m]) memcpy(fors_leaves[m], raw + 16, 16);
            b3_xof_block(kp->pub_w, raw,      16, t_fors_leaf(j, g0),              lvl[idx],      16);
            b3_xof_block(kp->pub_w, raw + 16, 16, t_fors_leaf(j, (uint16_t)(g0+1)), lvl[idx + 1u], 16);
        }
        for (size_t w = 0; w < FORS_A; w++) {
            memcpy(fors_sibs[w][m], lvl[(fors_idx[m] >> w) ^ 1u], 16);
            size_t cnt = FORS_T >> (w + 1u);
            for (size_t p = 0; p < cnt; p++) {
                uint8_t pair[32];
                memcpy(pair, lvl[2 * p], 16); memcpy(pair + 16, lvl[2 * p + 1], 16);
                uint16_t u = (uint16_t)((m << (FORS_A - 1u - w)) + p);
                b3_xof_block(kp->pub_w, pair, 32, t_fors_node(j, (uint8_t)(w + 1u), u), lvl[p], 16);
            }
        }
        memcpy(fors_roots[m], lvl[0], 16);
    }

    uint8_t ckpts[4][16], sibs_l0[7][16], sibs_l1[8][16], sibs_l2[16][16];
    fold_h_commit(kp->pub_w, j, fors_roots, ckpts[0]);
    build_subtree(kp, 0, tree[0], H_L0, leaf[0], ckpts[1], sibs_l0);
    build_subtree(kp, 1, tree[1], H_L1, leaf[1], ckpts[2], sibs_l1);
    wots_pk_leaf(kp->sk_w, kp->pub_w, 2, (uint32_t)(leaf[2] ^ 1u), sibs_l2[0]);
    for (size_t h = 1; h < H_L2; h++) {
        memcpy(sibs_l2[h], kp->l2_cache[top_slot(h, (leaf[2] >> h) ^ 1u)], 16);
    }
    memcpy(ckpts[3], kp->l2_cache[top_slot(8, leaf[2] >> 8)], 16);

    uint8_t wots[3][64][16];
    uint32_t ctr_w[3];
    for (uint8_t l = 0; l < 3; l++) ctr_w[l] = wots_sign(kp->sk_w, kp->pub_w, l, gi[l], ckpts[l], wots[l]);

    memcpy(sig, r, 32);
    store32le(sig + 32, ctr_f);
    for (size_t l = 0; l < 3; l++) store32le(sig + 36 + 4 * l, ctr_w[l]);
    memcpy(sig + 48, ckpts, 64);
    memcpy(sig + 112, fors_leaves, 256);
    memcpy(sig + 368, wots, 3072);
    size_t pos = 3440;
    for (size_t w = 0; w < FORS_A; w++) {
        for (size_t m = 0; m < FORS_K; m++) { memcpy(sig + pos, fors_sibs[w][m], 16); pos += 16; }
        if (w < H_L0) { memcpy(sig + pos, sibs_l0[w], 16);     pos += 16; }
        if (w < H_L1) { memcpy(sig + pos, sibs_l1[w], 16);     pos += 16; }
        if (w < 8)    { memcpy(sig + pos, sibs_l2[w], 16);     pos += 16; }
        if (w < 8)    { memcpy(sig + pos, sibs_l2[8 + w], 16); pos += 16; }
    }
}

static int blincs_verify(const uint8_t vk[32], const uint8_t *msg, size_t msg_len, const uint8_t sig[BLINCS_SIG_LEN]) {
    uint8_t pub_key[32], kv[32], k_1[32], mu[32], x0[32];
    uint32_t pub_w[8], kv_w[8];
    expand_pub_key(vk, pub_key);
    bytes_to_words8(pub_key, pub_w);
    b3_xof_block(pub_w, vk + 16, 16, t_k_v(), kv, 32);
    bytes_to_words8(kv, kv_w);

    uint32_t ctr_f = load32le(sig + 32);
    uint32_t ctr_w[3] = { load32le(sig + 36), load32le(sig + 40), load32le(sig + 44) };
    if (ctr_w[0] >= CTR_W_LIMIT || ctr_w[1] >= CTR_W_LIMIT || ctr_w[2] >= CTR_W_LIMIT) return 0;

    b3_xof_block(kv_w, sig, 32, t_k_1(), k_1, 32);
    b3_keyed_hash(k_1, msg, msg_len, mu);
    b3_xof_block(kv_w, mu, 32, t_h_subset(ctr_f), x0, 32);
    uint32_t j = 0;
    uint16_t fors_idx[16];
    if (!parse_subset(x0, &j, fors_idx)) return 0;

    uint32_t gi[3]   = { j, j >> H_L0, j >> (H_L0 + H_L1) };
    uint32_t tree[3] = { gi[0] >> H_L0, gi[1] >> H_L1, 0u };
    uint16_t leaf[3] = { (uint16_t)(gi[0] & 0x7Fu), (uint16_t)(gi[1] & 0xFFu), (uint16_t)(gi[2] & 0xFFFFu) };

    uint8_t cur_fors[16][16], ht_leaves[3][16];
    for (size_t m = 0; m < FORS_K; m++) {
        b3_xof_block(pub_w, sig + 112 + 16 * m, 16, t_fors_leaf(j, (uint16_t)(m * FORS_T + fors_idx[m])), cur_fors[m], 16);
    }
    for (uint8_t l = 0; l < 3; l++) {
        uint8_t h16[16], digits[64], pk64[64][16];
        b3_xof_block(pub_w, sig + 48 + 16u * l, 16, t_h_wots(l, gi[l], ctr_w[l]), h16, 16);
        if (decode_wots_digits(h16, digits) != WOTS_SIGMA) return 0;
        const uint8_t *base = sig + 368 + 1024u * l;
        for (uint8_t c = 0; c < WOTS_LEN; c++) {
            uint8_t cur[16];
            memcpy(cur, base + 16u * c, 16);
            for (uint8_t s = (uint8_t)(WOTS_STEPS - digits[c]); s < WOTS_STEPS; s++) {
                b3_xof_block(pub_w, cur, 16, t_wots_chain(l, gi[l], c, s), cur, 16);
            }
            memcpy(pk64[c], cur, 16);
        }
        fold_wots_otk(pub_w, l, gi[l], pk64, ht_leaves[l]);
    }

    uint8_t c_l0[16], c_l1[16], c_l2lo[16], c_l2hi[16], pair[32];
    memcpy(c_l0, ht_leaves[0], 16); memcpy(c_l1, ht_leaves[1], 16);
    memcpy(c_l2lo, ht_leaves[2], 16); memcpy(c_l2hi, sig + 96, 16);
    size_t pos = 3440;
    for (size_t w = 0; w < FORS_A; w++) {
        uint8_t h = (uint8_t)(w + 1u);
        for (size_t m = 0; m < FORS_K; m++) {
            const uint8_t *sib = sig + pos; pos += 16;
            unsigned bit = (fors_idx[m] >> w) & 1u;
            memcpy(pair + (bit ? 16 : 0), cur_fors[m], 16); memcpy(pair + (bit ? 0 : 16), sib, 16);
            uint16_t u = (uint16_t)((m << (FORS_A - 1u - w)) + (fors_idx[m] >> h));
            b3_xof_block(pub_w, pair, 32, t_fors_node(j, h, u), cur_fors[m], 16);
        }
        if (w < H_L0) {
            const uint8_t *sib = sig + pos; pos += 16;
            unsigned bit = (leaf[0] >> w) & 1u;
            memcpy(pair + (bit ? 16 : 0), c_l0, 16); memcpy(pair + (bit ? 0 : 16), sib, 16);
            b3_xof_block(pub_w, pair, 32, t_ht_node(0, tree[0], h, (uint16_t)(leaf[0] >> h)), c_l0, 16);
        }
        if (w < H_L1) {
            const uint8_t *sib = sig + pos; pos += 16;
            unsigned bit = (leaf[1] >> w) & 1u;
            memcpy(pair + (bit ? 16 : 0), c_l1, 16); memcpy(pair + (bit ? 0 : 16), sib, 16);
            b3_xof_block(pub_w, pair, 32, t_ht_node(1, tree[1], h, (uint16_t)(leaf[1] >> h)), c_l1, 16);
        }
        if (w < 8) {
            const uint8_t *sib = sig + pos; pos += 16;
            unsigned bit = (leaf[2] >> w) & 1u;
            memcpy(pair + (bit ? 16 : 0), c_l2lo, 16); memcpy(pair + (bit ? 0 : 16), sib, 16);
            b3_xof_block(pub_w, pair, 32, t_ht_node(2, 0, h, (uint16_t)(leaf[2] >> h)), c_l2lo, 16);
        }
        if (w < 8) {
            const uint8_t *sib = sig + pos; pos += 16;
            unsigned bit = (leaf[2] >> (8u + w)) & 1u;
            memcpy(pair + (bit ? 16 : 0), c_l2hi, 16); memcpy(pair + (bit ? 0 : 16), sib, 16);
            b3_xof_block(pub_w, pair, 32, t_ht_node(2, 0, (uint8_t)(9u + w), (uint16_t)(leaf[2] >> (9u + w))), c_l2hi, 16);
        }
    }
    uint8_t val0[16];
    fold_h_commit(pub_w, j, cur_fors, val0);
    return memcmp(val0, sig + 48, 16) == 0 && memcmp(c_l0, sig + 64, 16) == 0 &&
           memcmp(c_l1, sig + 80, 16) == 0 && memcmp(c_l2lo, sig + 96, 16) == 0 &&
           memcmp(c_l2hi, vk + 16, 16) == 0;
}

static void to_hex(const uint8_t *b, size_t n, char *out) {
    static const char H[] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) { out[2*i] = H[b[i] >> 4]; out[2*i+1] = H[b[i] & 0xFu]; }
    out[2 * n] = '\0';
}

int main(void) {
    uint8_t seed[32];
    for (size_t i = 0; i < 32; i++) seed[i] = (uint8_t)(0xE0u + i);

    blincs_key *kp = malloc(sizeof(*kp));
    if (!kp) return 1;
    blincs_keygen(kp, seed);

    char hex[65];
    to_hex(kp->vk, 32, hex);
    const char *WANT_VK = "eb5353c2c1c95f2457f56ad61df1a4378fd7268a63085c8fe25a77a336203b11";
    if (strcmp(hex, WANT_VK) != 0) { fprintf(stderr, "VK mismatch: %s\n", hex); return 1; }

    uint8_t msg2[1025];
    memset(msg2, 0xEEu, sizeof(msg2));
    const uint8_t *msgs[3] = { (const uint8_t *)"", (const uint8_t *)"BLINCS-128 (0x60) canonical", msg2 };
    const size_t lens[3] = { 0, 27, 1025 };
    const uint8_t opt_base[3] = { 0x35u, 0x6Au, 0x9Fu };
    const char *WANT_SIG_B3[3] = {
        "08983e0a966abb2a8cf4c1eb710849ab810eaa8aee96f2559806c26e181fd147",
        "67d66d6b5ba5702239511a8a0aaabc90d7f33ae15a5bb4a08231fe1d81402f78",
        "66d27c61b69d86af6bfa5e8fb10afcfd8b59595e0fcacde0f8f1311f6f69be82"
    };

    uint8_t sig[BLINCS_SIG_LEN], sig_b3[32], opt_rand[32];
    for (size_t v = 0; v < 3; v++) {
        for (size_t i = 0; i < 32; i++) opt_rand[i] = (uint8_t)(opt_base[v] + i);
        blincs_sign(kp, opt_rand, msgs[v], lens[v], sig);
        b3_hash_mode(B3_IV, sig, BLINCS_SIG_LEN, 0u, sig_b3);
        to_hex(sig_b3, 32, hex);
        if (strcmp(hex, WANT_SIG_B3[v]) != 0) {
            fprintf(stderr, "Vec %zu sig BLAKE3 mismatch: %s\n", v, hex);
            return 1;
        }
        if (!blincs_verify(kp->vk, msgs[v], lens[v], sig)) {
            fprintf(stderr, "Vec %zu verify failed\n", v);
            return 1;
        }
        sig[0] ^= 1u;
        if (blincs_verify(kp->vk, msgs[v], lens[v], sig)) {
            fprintf(stderr, "Vec %zu accepted mutated sig\n", v);
            return 1;
        }
    }

    free(kp);
    printf("PASS: C11 BLINCS-128 (0x60) full 65,536-leaf KeyGen + Sign + Verify matches blincs_0x60_kat.json byte-for-byte!\n");
    return 0;
}
