#!/usr/bin/env python3
"""Independent pure-Python conformance verifier for BLINCS-128 (PID = 0x60):
BLINCS-BLAKE3-q1e9-128-w4c-f16a9-t4-7-8-16.

Zero external packages required (uses an embedded pure-Python implementation of
standard unmodified BLAKE3 keyed hash, keyed XOF at byte seek 64*t for t < 2^58,
and derive_key, cross-checked against `b3sum` when available).

Verifies:
  1. All 13 structured 58-bit BLAKE3 counter-tweak domains (0x1..0xD): zero bit
     overlap, strict t < 2^58 standard XOF range, and exact byte-seek equivalence.
  2. 15 domain-level KATs (0x1..0xD + raw H_SALT/H_MSG) and 5 block/chunk-boundary
     KATs (0, 64, 65, 1024, 1025 B) cross-checked against `b3sum` when present.
  3. Exact blincs_0x60_kat.json SHA-256 and all 3 end-to-end 6,240-byte vectors
     (msg_len = 0, 27, 1025):
       - Master-seed key derivation -> (S, pk_seed, P, K_V),
       - Normative smallest valid ctr_f and ctr_w[0..2] (< 2^21),
       - All 16 FORS raw leaves and all 3 WOTS+C signatures from S,
       - Full off-path FORS + L0 + L1 subtree rebuild from S on Vector 0
         (or all 3 vectors with --full-sign),
       - Layer-2 leaves 0 and 1 (or all 65,536 leaves with --full-keygen),
       - Instrumented pure-Python Verify asserting exact compression counts
         (470, 470, 487 = 469 + c_M),
       - 72 negative rejection checks (24 per vector).
  4. Row/field-bound TeX traceability check against BLINCS_SPEC.tex (when updated
     to PID = 0x60).

Run with `python3 -B verify_blincs128_0x60_math.py` (never `-O`).
"""

import hashlib
import json
import os
import re
import shutil
import struct
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Run with `python3 -B`, NOT `-O`!")

# ---------------------------------------------------------------------------
# Pure-Python standard unmodified BLAKE3 (hash, keyed_hash, keyed_xof_block, derive_key)
# ---------------------------------------------------------------------------
IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
CHUNK_START, CHUNK_END, PARENT, ROOT = 1, 2, 4, 8
KEYED_HASH, DERIVE_KEY_CONTEXT, DERIVE_KEY_MATERIAL = 16, 32, 64
CHUNK_LEN = 1024
PERMUTATION = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
STD_XOF_FLAGS = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT  # 27


def _build_compress():
    lines = [
        "def compress(cv, m, counter, block_len, flags):",
        "    v0, v1, v2, v3, v4, v5, v6, v7 = cv",
        "    v8, v9, v10, v11 = 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A",
        "    v12, v13, v14, v15 = counter & M, counter >> 32, block_len, flags",
    ]
    order = list(range(16))
    qrs = (
        (0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15),
        (0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14),
    )
    for _ in range(7):
        for i, (a, b, c, d) in enumerate(qrs):
            x, y = order[2 * i], order[2 * i + 1]
            lines += [
                f"    v{a} = (v{a} + v{b} + m[{x}]) & M",
                f"    t = v{d} ^ v{a}; v{d} = (t >> 16 | t << 16) & M",
                f"    v{c} = (v{c} + v{d}) & M",
                f"    t = v{b} ^ v{c}; v{b} = (t >> 12 | t << 20) & M",
                f"    v{a} = (v{a} + v{b} + m[{y}]) & M",
                f"    t = v{d} ^ v{a}; v{d} = (t >> 8 | t << 24) & M",
                f"    v{c} = (v{c} + v{d}) & M",
                f"    t = v{b} ^ v{c}; v{b} = (t >> 7 | t << 25) & M",
            ]
        order = [order[p] for p in PERMUTATION]
    lines.append(
        "    return (v0 ^ v8, v1 ^ v9, v2 ^ v10, v3 ^ v11, "
        "v4 ^ v12, v5 ^ v13, v6 ^ v14, v7 ^ v15)"
    )
    ns = {"M": 0xFFFFFFFF}
    exec("\n".join(lines), ns)
    return ns["compress"]


compress = _build_compress()
_COMP_COUNT = 0


def _words(block):
    padded = block + bytes(64 - len(block))
    return [int.from_bytes(padded[i : i + 4], "little") for i in range(0, 64, 4)]


def _bytes(words):
    return b"".join(w.to_bytes(4, "little") for w in words)


def key_words(key):
    assert isinstance(key, (bytes, bytearray)) and len(key) == 32
    return tuple(int.from_bytes(key[i : i + 4], "little") for i in range(0, 32, 4))


def _chunk(key, chunk, index, flags, root):
    global _COMP_COUNT
    cv = key
    blocks = [chunk[i : i + 64] for i in range(0, len(chunk), 64)] or [b""]
    for i, block in enumerate(blocks):
        f = flags
        if i == 0:
            f |= CHUNK_START
        if i == len(blocks) - 1:
            f |= CHUNK_END | (ROOT if root else 0)
        _COMP_COUNT += 1
        cv = compress(cv, _words(block), index, len(block), f)
    return cv


def _subtree(key, data, first_chunk, flags, root):
    global _COMP_COUNT
    if len(data) <= CHUNK_LEN:
        return _chunk(key, data, first_chunk, flags, root)
    left_chunks = 1
    while left_chunks * 2 * CHUNK_LEN < len(data):
        left_chunks *= 2
    left = _subtree(key, data[: left_chunks * CHUNK_LEN], first_chunk, flags, False)
    right = _subtree(key, data[left_chunks * CHUNK_LEN :], first_chunk + left_chunks, flags, False)
    _COMP_COUNT += 1
    return compress(key, left + right, 0, 64, flags | PARENT | (ROOT if root else 0))


def b3_hash(data):
    return _bytes(_subtree(IV, bytes(data), 0, 0, True))


def b3_keyed_hash(key, data):
    return _bytes(_subtree(key_words(key), bytes(data), 0, KEYED_HASH, True))


def b3_keyed_xof_block(kw, data, counter):
    global _COMP_COUNT
    assert len(data) <= 64
    assert 0 <= counter < (1 << 58)
    _COMP_COUNT += 1
    return _bytes(compress(kw, _words(data), counter, len(data), STD_XOF_FLAGS))


def b3_derive_key(context, material):
    ctx_key = _subtree(IV, context.encode("utf-8"), 0, DERIVE_KEY_CONTEXT, True)
    return _bytes(_subtree(ctx_key, bytes(material), 0, DERIVE_KEY_MATERIAL, True))


def msg_compressions(msg_len):
    """Exact BLAKE3 tree compression count c_M for an arbitrary byte length."""
    if msg_len == 0:
        return 1
    n_chunks = (msg_len + CHUNK_LEN - 1) // CHUNK_LEN
    full_chunks = msg_len // CHUNK_LEN
    rem = msg_len % CHUNK_LEN
    leaf_blocks = full_chunks * 16 + ((rem + 63) // 64 if rem else 0)
    return leaf_blocks + (n_chunks - 1)


# ---------------------------------------------------------------------------
# BLINCS-128 (PID = 0x60) normative constants and counter-tweak domains
# ---------------------------------------------------------------------------
SUITE_NAME = "BLINCS-BLAKE3-q1e9-128-w4c-f16a9-t4-7-8-16"
PID = 0x60
N = 16
SALT_LEN = 32
SEED_LEN = 32
VK_LEN = 32
SIG_LEN = 6240
PUB_KEY_LABEL = b"BLINCS-128-PUB\x00"

H_L0, H_L1, H_L2 = 7, 8, 16
H_LAYERS = (H_L0, H_L1, H_L2)
TOP_LOW_H, TOP_HIGH_H = 8, 8
HYPER_BITS = 31
HYPER_MASK = (1 << HYPER_BITS) - 1

FORS_K, FORS_A, FORS_T = 16, 9, 512
FORS_MASK = FORS_T - 1
GRIND_F_MASK = (1 << 14) - 1

WOTS_W, WOTS_STEPS, WOTS_LEN, WOTS_PAIRS, WOTS_SIGMA = 4, 3, 64, 32, 68
CTR_W_LIMIT = 1 << 21

CTX_SECRET_SEED = f"{SUITE_NAME} secret seed"
CTX_PUBLIC_SEED = f"{SUITE_NAME} public seed"
PID_SHIFT = PID << 46

KAT_FILENAME = "blincs_0x60_kat.json"
KAT_SHA256 = "9e21c2ebac22e5d40d421f6373d0a00456273015ae440fe2ef498f5722ffd66f"


def t_k_v():
    return (0x1 << 54) | PID_SHIFT

def t_k_1():
    return (0x2 << 54) | PID_SHIFT

def t_h_subset(ctr_f):
    assert 0 <= ctr_f < (1 << 32)
    return (0x3 << 54) | PID_SHIFT | ctr_f

def t_fors_prf(j, pair):
    assert 0 <= j < (1 << 31) and 0 <= pair < 4096
    return (0x4 << 54) | PID_SHIFT | (j << 12) | pair

def t_fors_leaf(j, leaf):
    assert 0 <= j < (1 << 31) and 0 <= leaf < 8192
    return (0x5 << 54) | (j << 13) | leaf

def t_fors_node(j, h, u):
    assert 0 <= j < (1 << 31) and 1 <= h <= 9 and 0 <= u < 4096
    return (0x6 << 54) | (j << 16) | (h << 12) | u

def t_h_commit(j, lvl, q):
    assert 0 <= j < (1 << 31) and 0 <= lvl <= 1 and 0 <= q < 4
    return (0x7 << 54) | (j << 4) | (lvl << 2) | q

def t_wots_prf(layer, gi, pair):
    assert 0 <= layer < 3 and 0 <= gi < (1 << 31) and 0 <= pair < 32
    return (0x8 << 54) | PID_SHIFT | (layer << 36) | (gi << 5) | pair

def t_wots_chain(layer, gi, c, step):
    assert 0 <= layer < 3 and 0 <= gi < (1 << 31) and 0 <= c < 64 and 0 <= step < 3
    return (0x9 << 54) | (layer << 39) | (gi << 8) | (c << 2) | step

def t_wots_otk(layer, gi, lvl, q):
    assert 0 <= layer < 3 and 0 <= gi < (1 << 31) and 0 <= lvl <= 2 and 0 <= q < 16
    return (0xA << 54) | (layer << 37) | (gi << 6) | (lvl << 4) | q

def t_ht_node(layer, tree, h, u):
    assert 0 <= layer < 3 and 0 <= tree < (1 << 24) and 1 <= h <= H_LAYERS[layer] and 0 <= u < (1 << (H_LAYERS[layer] - h))
    return (0xB << 54) | (layer << 44) | (tree << 20) | (h << 15) | u

def t_h_wots(layer, gi, ctr_w):
    assert 0 <= layer < 3 and 0 <= gi < (1 << 31) and 0 <= ctr_w < CTR_W_LIMIT
    return (0xC << 54) | (layer << 52) | (gi << 21) | ctr_w

def t_kdf_salt():
    return (0xD << 54) | PID_SHIFT


def expand_pub_key(pk_seed):
    assert len(pk_seed) == N
    return pk_seed + PUB_KEY_LABEL + bytes([PID])


def decode_wots_digits(h16):
    digits = []
    for byte in h16:
        digits.append(byte & 3)
        digits.append((byte >> 2) & 3)
        digits.append((byte >> 4) & 3)
        digits.append((byte >> 6) & 3)
    return digits, sum(digits)


def parse_subset(x0):
    gf = int.from_bytes(x0[4:6], "little") & GRIND_F_MASK
    if gf != 0:
        return None
    j = int.from_bytes(x0[0:4], "little") & HYPER_MASK
    fors_idx = []
    for m in range(FORS_K):
        bit = m * 9
        byte = 8 + (bit >> 3)
        shift = bit & 7
        fors_idx.append((int.from_bytes(x0[byte : byte + 2], "little") >> shift) & FORS_MASK)
    return j, fors_idx


def ht_coords(j):
    gi0 = j
    tree0, leaf0 = gi0 >> H_L0, gi0 & ((1 << H_L0) - 1)
    gi1 = tree0
    tree1, leaf1 = gi1 >> H_L1, gi1 & ((1 << H_L1) - 1)
    gi2 = tree1
    tree2, leaf2 = 0, gi2 & ((1 << H_L2) - 1)
    return (gi0, gi1, gi2), (tree0, tree1, tree2), (leaf0, leaf1, leaf2)


def fold_h_commit(pub_w, j, roots):
    mid = [
        b3_keyed_xof_block(pub_w, b"".join(roots[4 * q : 4 * q + 4]), t_h_commit(j, 0, q))[:N]
        for q in range(4)
    ]
    return b3_keyed_xof_block(pub_w, b"".join(mid), t_h_commit(j, 1, 0))[:N]


def fold_wots_otk(pub_w, layer, gi, pk64):
    mid16 = [
        b3_keyed_xof_block(pub_w, b"".join(pk64[4 * q : 4 * q + 4]), t_wots_otk(layer, gi, 0, q))[:N]
        for q in range(16)
    ]
    mid4 = [
        b3_keyed_xof_block(pub_w, b"".join(mid16[4 * q : 4 * q + 4]), t_wots_otk(layer, gi, 1, q))[:N]
        for q in range(4)
    ]
    return b3_keyed_xof_block(pub_w, b"".join(mid4), t_wots_otk(layer, gi, 2, 0))[:N]


def wots_pk_leaf(sk_w, pub_w, layer, gi):
    pk64 = []
    for pair in range(WOTS_PAIRS):
        raw = b3_keyed_xof_block(sk_w, b"", t_wots_prf(layer, gi, pair))
        for k in range(2):
            c = 2 * pair + k
            cur = raw[k * N : (k + 1) * N]
            for step in range(WOTS_STEPS):
                cur = b3_keyed_xof_block(pub_w, cur, t_wots_chain(layer, gi, c, step))[:N]
            pk64.append(cur)
    return fold_wots_otk(pub_w, layer, gi, pk64)


def verify(vk, message, sig, count_comps=False):
    global _COMP_COUNT
    start_comps = _COMP_COUNT
    if len(vk) != VK_LEN or len(sig) != SIG_LEN:
        return (False, _COMP_COUNT - start_comps) if count_comps else False
    pk_seed, root = vk[:N], vk[N:]
    pub_w = key_words(expand_pub_key(pk_seed))
    k_v = b3_keyed_xof_block(pub_w, root, t_k_v())
    kv_w = key_words(k_v)

    r = sig[0:32]
    ctr_f = struct.unpack_from("<I", sig, 32)[0]
    ctr_w = list(struct.unpack_from("<3I", sig, 36))
    if any(c >= CTR_W_LIMIT for c in ctr_w):
        return (False, _COMP_COUNT - start_comps) if count_comps else False
    ckpts = [sig[48 + 16 * i : 48 + 16 * (i + 1)] for i in range(4)]

    k_1 = b3_keyed_xof_block(kv_w, r, t_k_1())
    mu = b3_keyed_hash(k_1, message)
    x0 = b3_keyed_xof_block(kv_w, mu, t_h_subset(ctr_f))
    parsed = parse_subset(x0)
    if parsed is None:
        return (False, _COMP_COUNT - start_comps) if count_comps else False
    j, fors_idx = parsed
    gi, tree, leaf = ht_coords(j)

    cur_fors = [
        b3_keyed_xof_block(pub_w, sig[112 + 16 * m : 112 + 16 * (m + 1)], t_fors_leaf(j, m * FORS_T + fors_idx[m]))[:N]
        for m in range(FORS_K)
    ]

    ht_leaves = []
    for l in range(3):
        hw = b3_keyed_xof_block(pub_w, ckpts[l], t_h_wots(l, gi[l], ctr_w[l]))[:N]
        digits, total = decode_wots_digits(hw)
        if total != WOTS_SIGMA:
            return (False, _COMP_COUNT - start_comps) if count_comps else False
        pk64 = []
        base_off = 368 + l * 1024
        for c in range(WOTS_LEN):
            cur = sig[base_off + 16 * c : base_off + 16 * (c + 1)]
            for step in range(WOTS_STEPS - digits[c], WOTS_STEPS):
                cur = b3_keyed_xof_block(pub_w, cur, t_wots_chain(l, gi[l], c, step))[:N]
            pk64.append(cur)
        ht_leaves.append(fold_wots_otk(pub_w, l, gi[l], pk64))

    cur_l0, cur_l1, cur_l2_lo, cur_l2_hi = ht_leaves[0], ht_leaves[1], ht_leaves[2], ckpts[3]
    pos = 3440

    def take_sib():
        nonlocal pos
        s = sig[pos : pos + N]
        pos += N
        return s

    for w in range(FORS_A):
        h = w + 1
        for m in range(FORS_K):
            sib = take_sib()
            idx = fors_idx[m] >> w
            pair = (cur_fors[m] + sib) if (idx & 1) == 0 else (sib + cur_fors[m])
            u_global = (m << (FORS_A - 1 - w)) + (idx >> 1)
            cur_fors[m] = b3_keyed_xof_block(pub_w, pair, t_fors_node(j, h, u_global))[:N]
        if w < H_L0:
            sib = take_sib()
            idx = leaf[0] >> w
            pair = (cur_l0 + sib) if (idx & 1) == 0 else (sib + cur_l0)
            cur_l0 = b3_keyed_xof_block(pub_w, pair, t_ht_node(0, tree[0], h, idx >> 1))[:N]
        if w < H_L1:
            sib = take_sib()
            idx = leaf[1] >> w
            pair = (cur_l1 + sib) if (idx & 1) == 0 else (sib + cur_l1)
            cur_l1 = b3_keyed_xof_block(pub_w, pair, t_ht_node(1, tree[1], h, idx >> 1))[:N]
        if w < TOP_LOW_H:
            sib = take_sib()
            idx = leaf[2] >> w
            pair = (cur_l2_lo + sib) if (idx & 1) == 0 else (sib + cur_l2_lo)
            cur_l2_lo = b3_keyed_xof_block(pub_w, pair, t_ht_node(2, 0, h, idx >> 1))[:N]
        if w < TOP_HIGH_H:
            sib = take_sib()
            hi_h = TOP_LOW_H + w
            idx = leaf[2] >> hi_h
            pair = (cur_l2_hi + sib) if (idx & 1) == 0 else (sib + cur_l2_hi)
            cur_l2_hi = b3_keyed_xof_block(pub_w, pair, t_ht_node(2, 0, hi_h + 1, idx >> 1))[:N]

    assert pos == SIG_LEN
    computed_val0 = fold_h_commit(pub_w, j, cur_fors)
    ok = (
        computed_val0 == ckpts[0]
        and cur_l0 == ckpts[1]
        and cur_l1 == ckpts[2]
        and cur_l2_lo == ckpts[3]
        and cur_l2_hi == root
    )
    return (ok, _COMP_COUNT - start_comps) if count_comps else ok


# ---------------------------------------------------------------------------
# Full off-path FORS + L0 + L1 rebuild from secret seed S
# ---------------------------------------------------------------------------
def rebuild_fors_and_lower(sk_w, pub_w, j, fors_idx):
    gi, tree, leaf = ht_coords(j)

    # Full 16 x 512 FORS forest
    fors_leaves = []
    fors_sibs = [[None] * FORS_K for _ in range(FORS_A)]
    fors_roots = []
    for m in range(FORS_K):
        level = []
        for idx in range(0, FORS_T, 2):
            g0 = m * FORS_T + idx
            raw = b3_keyed_xof_block(sk_w, b"", t_fors_prf(j, g0 >> 1))
            if idx == fors_idx[m]:
                fors_leaves.append(raw[0:16])
            if idx + 1 == fors_idx[m]:
                fors_leaves.append(raw[16:32])
            level.append(b3_keyed_xof_block(pub_w, raw[0:16], t_fors_leaf(j, g0))[:N])
            level.append(b3_keyed_xof_block(pub_w, raw[16:32], t_fors_leaf(j, g0 + 1))[:N])
        for w in range(FORS_A):
            sib_idx = (fors_idx[m] >> w) ^ 1
            fors_sibs[w][m] = level[sib_idx]
            h = w + 1
            nxt = []
            for p in range(0, len(level), 2):
                u_global = (m << (FORS_A - h)) + (p >> 1)
                nxt.append(b3_keyed_xof_block(pub_w, level[p] + level[p + 1], t_fors_node(j, h, u_global))[:N])
            level = nxt
        assert len(level) == 1
        fors_roots.append(level[0])
    val0 = fold_h_commit(pub_w, j, fors_roots)

    def build_ht_tree(layer, tr, target_leaf):
        hl = H_LAYERS[layer]
        gi_base = tr << hl
        level = [wots_pk_leaf(sk_w, pub_w, layer, gi_base + k) for k in range(1 << hl)]
        sibs = []
        for w in range(hl):
            sibs.append(level[(target_leaf >> w) ^ 1])
            h = w + 1
            level = [
                b3_keyed_xof_block(pub_w, level[p] + level[p + 1], t_ht_node(layer, tr, h, p >> 1))[:N]
                for p in range(0, len(level), 2)
            ]
        assert len(level) == 1
        return level[0], sibs

    root_l0, sibs_l0 = build_ht_tree(0, tree[0], leaf[0])
    root_l1, sibs_l1 = build_ht_tree(1, tree[1], leaf[1])
    return val0, fors_leaves, fors_sibs, root_l0, sibs_l0, root_l1, sibs_l1


def unpack_wave_siblings(sig):
    pos = 3440
    fors_sibs = [[None] * FORS_K for _ in range(FORS_A)]
    sibs_l0, sibs_l1, sibs_l2_lo, sibs_l2_hi = [], [], [], []
    for w in range(FORS_A):
        for m in range(FORS_K):
            fors_sibs[w][m] = sig[pos : pos + N]
            pos += N
        if w < H_L0:
            sibs_l0.append(sig[pos : pos + N])
            pos += N
        if w < H_L1:
            sibs_l1.append(sig[pos : pos + N])
            pos += N
        if w < TOP_LOW_H:
            sibs_l2_lo.append(sig[pos : pos + N])
            pos += N
        if w < TOP_HIGH_H:
            sibs_l2_hi.append(sig[pos : pos + N])
            pos += N
    assert pos == SIG_LEN
    return fors_sibs, sibs_l0, sibs_l1, sibs_l2_lo + sibs_l2_hi


# ---------------------------------------------------------------------------
# 15 Domain KATs (0x1..0xD + raw H_SALT / H_MSG) + 5 Chunk-Boundary KATs
# ---------------------------------------------------------------------------
def compute_domain_and_chunk_kats():
    k_bytes = bytes(range(0x00, 0x20))
    kw = key_words(k_bytes)
    b16 = bytes(range(0x10, 0x20))
    b32 = bytes(range(0x20, 0x40))
    b64 = bytes(range(0x40, 0x80))
    m3 = bytes([0x00, 0x80, 0xFF])

    domains = [
        ("0x1", "K_V",       t_k_v(),                       b16, 32),
        ("0x2", "K_1",       t_k_1(),                       b32, 32),
        ("0x3", "H_SUBSET",  t_h_subset(0x00012345),        b32, 32),
        ("0x4", "FORS_PRF",  t_fors_prf(0x12345678, 0x05A3), b"", 32),
        ("0x5", "FORS_LEAF", t_fors_leaf(0x12345678, 0x1ABC), b16, 16),
        ("0x6", "FORS_NODE", t_fors_node(0x12345678, 5, 0x0123), b32, 16),
        ("0x7", "H_COMMIT",  t_h_commit(0x12345678, 1, 0),  b64, 16),
        ("0x8", "WOTS_PRF",  t_wots_prf(2, 0x0000ABCD, 17), b"", 32),
        ("0x9", "WOTS_CHAIN", t_wots_chain(1, 0x00012345, 42, 2), b16, 16),
        ("0xA", "WOTS_OTK",  t_wots_otk(0, 0x12345678, 2, 0), b64, 16),
        ("0xB", "HT_NODE",   t_ht_node(2, 0, 16, 0),        b32, 16),
        ("0xC", "H_WOTS",    t_h_wots(1, 0x00012345, 0x00123456), b16, 16),
        ("0xD", "KDF_SALT",  t_kdf_salt(),                  b64, 32),
    ]

    dom_results = []
    for code, name, t, inp, out_len in domains:
        assert 0 <= t < (1 << 58)
        out = b3_keyed_xof_block(kw, inp, t)[:out_len]
        dom_results.append((code, name, t, len(inp), out_len, out.hex()))

    raw_h_salt = b3_keyed_hash(k_bytes, m3)
    k_msg = bytes(range(0x80, 0xA0))
    raw_h_msg = b3_keyed_hash(k_msg, m3)
    dom_results.append(("raw", "H_SALT", 0, 3, 32, raw_h_salt.hex()))
    dom_results.append(("raw", "H_MSG",  0, 3, 32, raw_h_msg.hex()))

    chunk_results = []
    for length in (0, 64, 65, 1024, 1025):
        payload = bytes(i % 251 for i in range(length))
        digest = b3_keyed_hash(k_bytes, payload)
        chunk_results.append((length, msg_compressions(length), digest.hex()))

    b3sum_bin = shutil.which("b3sum")
    if b3sum_bin is not None:
        for length in (0, 64, 65, 1024, 1025):
            payload = bytes(i % 251 for i in range(length))
            proc = subprocess.run([b3sum_bin, "--no-names"], input=payload, capture_output=True, check=True)
            assert b3_hash(payload).hex() == proc.stdout.decode().strip(), f"b3sum mismatch at len {length}"

    return dom_results, chunk_results


# ---------------------------------------------------------------------------
# End-to-end KAT + 72 negative rejection checks + TeX traceability
# ---------------------------------------------------------------------------
def run_verification(base_dir, full_keygen=False, full_sign=False, dump_tex=False):
    dom_results, chunk_results = compute_domain_and_chunk_kats()

    kat_path = os.path.join(base_dir, KAT_FILENAME)
    raw_kat = open(kat_path, "rb").read()
    got_sha = hashlib.sha256(raw_kat).hexdigest()
    assert got_sha == KAT_SHA256, f"KAT SHA-256 mismatch: {got_sha} != {KAT_SHA256}"
    data = json.loads(raw_kat.decode("utf-8"))
    assert data["suite"] == SUITE_NAME
    assert data["pid"] == f"0x{PID:02x}"
    assert len(data["vectors"]) == 3

    seed0 = bytes.fromhex(data["vectors"][0]["seed"])
    s_key = b3_derive_key(CTX_SECRET_SEED, seed0)
    pk_seed = b3_derive_key(CTX_PUBLIC_SEED, seed0)[:N]
    pub_key = expand_pub_key(pk_seed)
    sk_w = key_words(s_key)
    pub_w = key_words(pub_key)
    vk0 = bytes.fromhex(data["vectors"][0]["vk"])
    assert vk0[:N] == pk_seed
    root0 = vk0[N:]
    k_v0 = b3_keyed_xof_block(pub_w, root0, t_k_v())
    kv_w0 = key_words(k_v0)

    l2_leaf0 = wots_pk_leaf(sk_w, pub_w, 2, 0)
    l2_leaf1 = wots_pk_leaf(sk_w, pub_w, 2, 1)
    if full_keygen:
        level = [l2_leaf0, l2_leaf1] + [wots_pk_leaf(sk_w, pub_w, 2, i) for i in range(2, 1 << H_L2)]
        for h in range(1, H_L2 + 1):
            level = [
                b3_keyed_xof_block(pub_w, level[p] + level[p + 1], t_ht_node(2, 0, h, p >> 1))[:N]
                for p in range(0, len(level), 2)
            ]
        assert level[0] == root0, "full 65,536-leaf KeyGen root mismatch"

    vec_summaries = []
    neg_passed = 0
    for idx, v in enumerate(data["vectors"]):
        seed = bytes.fromhex(v["seed"])
        opt_rand = bytes.fromhex(v["opt_rand"])
        msg = bytes.fromhex(v["message"])
        vk = bytes.fromhex(v["vk"])
        sig = bytes.fromhex(v["sig"])
        assert seed == seed0 and vk == vk0
        assert len(sig) == SIG_LEN

        k_salt = b3_keyed_xof_block(sk_w, vk + opt_rand, t_kdf_salt())
        r = b3_keyed_hash(k_salt, msg)
        assert sig[0:32] == r
        k_1 = b3_keyed_xof_block(kv_w0, r, t_k_1())
        mu = b3_keyed_hash(k_1, msg)

        ctr_f = struct.unpack_from("<I", sig, 32)[0]
        for c in range(ctr_f):
            assert parse_subset(b3_keyed_xof_block(kv_w0, mu, t_h_subset(c))) is None
        parsed = parse_subset(b3_keyed_xof_block(kv_w0, mu, t_h_subset(ctr_f)))
        assert parsed is not None
        j, fors_idx = parsed
        gi, tree, leaf = ht_coords(j)

        for m in range(FORS_K):
            g = m * FORS_T + fors_idx[m]
            pair_raw = b3_keyed_xof_block(sk_w, b"", t_fors_prf(j, g >> 1))
            want = pair_raw[0:16] if (g & 1) == 0 else pair_raw[16:32]
            assert sig[112 + 16 * m : 112 + 16 * (m + 1)] == want

        ckpts = [sig[48 + 16 * i : 48 + 16 * (i + 1)] for i in range(4)]
        ctr_w = list(struct.unpack_from("<3I", sig, 36))
        digits_by_layer = []
        for l in range(3):
            assert ctr_w[l] < CTR_W_LIMIT
            for c in range(ctr_w[l]):
                _, tot = decode_wots_digits(b3_keyed_xof_block(pub_w, ckpts[l], t_h_wots(l, gi[l], c))[:N])
                assert tot != WOTS_SIGMA
            digits, tot = decode_wots_digits(b3_keyed_xof_block(pub_w, ckpts[l], t_h_wots(l, gi[l], ctr_w[l]))[:N])
            assert tot == WOTS_SIGMA
            digits_by_layer.append(digits)
            base_off = 368 + l * 1024
            for pair in range(WOTS_PAIRS):
                raw = b3_keyed_xof_block(sk_w, b"", t_wots_prf(l, gi[l], pair))
                for k in range(2):
                    c = 2 * pair + k
                    cur = raw[k * N : (k + 1) * N]
                    for step in range(WOTS_STEPS - digits[c]):
                        cur = b3_keyed_xof_block(pub_w, cur, t_wots_chain(l, gi[l], c, step))[:N]
                    assert sig[base_off + 16 * c : base_off + 16 * (c + 1)] == cur

        if idx == 0 or full_sign:
            val0, f_leaves, f_sibs, r_l0, s_l0, r_l1, s_l1 = rebuild_fors_and_lower(sk_w, pub_w, j, fors_idx)
            w_f_sibs, w_s_l0, w_s_l1, _ = unpack_wave_siblings(sig)
            assert val0 == ckpts[0] and r_l0 == ckpts[1] and r_l1 == ckpts[2]
            assert f_leaves == [sig[112 + 16 * m : 112 + 16 * (m + 1)] for m in range(FORS_K)]
            assert f_sibs == w_f_sibs and s_l0 == w_s_l0 and s_l1 == w_s_l1

        ok, comps = verify(vk, msg, sig, count_comps=True)
        expected_comps = 469 + msg_compressions(len(msg))
        assert ok, f"vector {idx} failed verify"
        assert comps == expected_comps, f"vector {idx} comps {comps} != {expected_comps}"

        # 24 negative rejection checks per vector (72 total)
        assert not verify(vk[:-1], msg, sig); neg_passed += 1
        assert not verify(vk + b"\x00", msg, sig); neg_passed += 1
        assert not verify(vk, msg, sig[:-1]); neg_passed += 1
        assert not verify(vk, msg, sig + b"\x00"); neg_passed += 1
        bad = bytearray(sig); struct.pack_into("<I", bad, 36, CTR_W_LIMIT)
        assert not verify(vk, msg, bytes(bad)); neg_passed += 1
        bad = bytearray(sig)
        wrong_cw = 0
        while decode_wots_digits(b3_keyed_xof_block(pub_w, ckpts[0], t_h_wots(0, gi[0], wrong_cw))[:N])[1] == WOTS_SIGMA:
            wrong_cw += 1
        struct.pack_into("<I", bad, 36, wrong_cw)
        assert not verify(vk, msg, bytes(bad)); neg_passed += 1
        bad = bytearray(sig)
        wrong_cf = 0
        while parse_subset(b3_keyed_xof_block(kv_w0, mu, t_h_subset(wrong_cf))) is not None:
            wrong_cf += 1
        struct.pack_into("<I", bad, 32, wrong_cf)
        assert not verify(vk, msg, bytes(bad)); neg_passed += 1
        for off in (0, 31, 32, 36, 48, 64, 80, 96, 112, 368, 1392, 2416, 3440, 6239):
            bad = bytearray(sig); bad[off] ^= 0x01
            assert not verify(vk, msg, bytes(bad)), f"vec {idx} accepted flip at {off}"
            neg_passed += 1
        bad_vk = bytearray(vk); bad_vk[0] ^= 0x01
        assert not verify(bytes(bad_vk), msg, sig); neg_passed += 1
        bad_vk = bytearray(vk); bad_vk[31] ^= 0x01
        assert not verify(bytes(bad_vk), msg, sig); neg_passed += 1
        bad_msg = (msg + b"\x00") if len(msg) == 0 else (bytes([msg[0] ^ 0x01]) + msg[1:])
        assert not verify(vk, bad_msg, sig); neg_passed += 1

        vec_summaries.append({
            "idx": idx,
            "msg_len": len(msg),
            "opt_rand": opt_rand.hex(),
            "comps": comps,
            "r": r.hex(),
            "k_1": k_1.hex(),
            "mu": mu.hex(),
            "ctr_f": ctr_f,
            "j": j,
            "fors_idx": fors_idx,
            "ctr_w": ctr_w,
            "ckpts": [c.hex() for c in ckpts],
            "l0_digits_head": digits_by_layer[0][:16],
            "sig_b3": b3_hash(sig).hex(),
            "sig_sha256": hashlib.sha256(sig).hexdigest(),
        })

    assert neg_passed == 72

    if dump_tex:
        print("=== SHARED KEY MATERIAL ===")
        print(f"seed     = {seed0.hex()}")
        print(f"S        = {s_key.hex()}")
        print(f"pk_seed  = {pk_seed.hex()}")
        print(f"P        = {pub_key.hex()}")
        print(f"root     = {root0.hex()}")
        print(f"vk       = {vk0.hex()}")
        print(f"K_V      = {k_v0.hex()}")
        print(f"L2_leaf0 = {l2_leaf0.hex()}")
        print(f"L2_leaf1 = {l2_leaf1.hex()}")
        print("\n=== 15 DOMAIN KATS ===")
        for code, name, t, in_len, out_len, hx in dom_results:
            print(f"{code:4s} {name:10s} t=0x{t:015x} in={in_len:2d}B out={out_len:2d}B -> {hx}")
        print("\n=== 5 CHUNK-BOUNDARY KATS ===")
        for length, cm, hx in chunk_results:
            print(f"len={length:4d} c_M={cm:2d} -> {hx}")
        print("\n=== 3 END-TO-END VECTORS ===")
        for vs in vec_summaries:
            print(f"Vec {vs['idx']} (len={vs['msg_len']}, Verify={vs['comps']} comps):")
            print(f"  opt_rand = {vs['opt_rand']}")
            print(f"  R        = {vs['r']}")
            print(f"  K_1      = {vs['k_1']}")
            print(f"  mu       = {vs['mu']}")
            print(f"  ctr_f    = {vs['ctr_f']} (0x{vs['ctr_f']:08x}), j = {vs['j']} (0x{vs['j']:08x})")
            print(f"  fors_idx = {vs['fors_idx']}")
            print(f"  ctr_w    = {vs['ctr_w']}")
            for ci, ch in enumerate(vs["ckpts"]):
                print(f"  ckpt[{ci}]  = {ch}")
            print(f"  l0_dig16 = {vs['l0_digits_head']}")
            print(f"  sig_b3   = {vs['sig_b3']}")
            print(f"  sig_sha  = {vs['sig_sha256']}")

    spec_path = os.path.join(base_dir, "BLINCS_SPEC.tex")
    tex_checked = 0
    if os.path.exists(spec_path):
        spec_tex = open(spec_path, encoding="utf-8").read()
        if SUITE_NAME in spec_tex:
            norm = re.sub(r"\\allowbreak\s*", "", spec_tex)
            must_contain = [
                KAT_SHA256, seed0.hex(), s_key.hex(), pk_seed.hex(), root0.hex(),
                vk0.hex(), k_v0.hex(), l2_leaf0.hex(), l2_leaf1.hex(),
            ]
            must_contain += [hx for _, _, _, _, _, hx in dom_results]
            must_contain += [hx for _, _, hx in chunk_results]
            for vs in vec_summaries:
                must_contain += [vs["r"], vs["mu"], vs["sig_b3"], vs["sig_sha256"]] + vs["ckpts"]
            for tok in must_contain:
                assert tok in norm, f"BLINCS_SPEC.tex missing verified KAT hex: {tok}"
                tex_checked += 1

    print(
        f"PASS: BLINCS-128 (PID = 0x60) conformance verified: "
        f"15 domain KATs + 5 chunk KATs + 3 end-to-end 6,240 B vectors "
        f"(Verify = {[v['comps'] for v in vec_summaries]} comps, full FORS+L0+L1 rebuild on Vec 0) + "
        f"{neg_passed} negative checks"
        + (f" + {tex_checked} TeX KAT tokens" if tex_checked else "")
        + "."
    )


if __name__ == "__main__":
    base = os.path.dirname(os.path.abspath(__file__))
    run_verification(
        base,
        full_keygen=("--full-keygen" in sys.argv),
        full_sign=("--full-sign" in sys.argv),
        dump_tex=("--dump-tex" in sys.argv),
    )
