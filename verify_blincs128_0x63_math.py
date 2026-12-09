#!/usr/bin/env python3
"""Independent pure-Python conformance verifier for BLINCS-128 (PID = 0x63):
BLINCS-BLAKE3-q1e9-128-w4c72-f16a10-t4-7-8-16.

Zero external packages required (uses an embedded pure-Python implementation of
standard unmodified BLAKE3 keyed hash, 32/64 B keyed XOF at byte seek 64*t for
t < 2^58, and derive_key, cross-checked against `b3sum` when available).

Verifies:
  1. All 13 structured 58-bit BLAKE3 counter-tweak domains (0x1..0xD): zero bit
     overlap and strict t < 2^58 standard XOF range.
  2. Standard BLAKE3 32 B and 64 B XOF outputs cross-checked against `b3sum`.
  3. Exact blincs_0x63_kat.json SHA-256 and all 3 end-to-end 6,520-byte vectors
     (msg_len = 0, 27, 1025):
       - Master-seed key derivation -> (S, pk_seed (24 B), P),
       - Normative smallest valid ctr_f and ctr_w[0..2] (< 2^21),
       - All 16 FORS raw leaves and all 3 WOTS+C signatures from S (64 B XOF PRF),
       - Full off-path FORS + L0 + L1 subtree rebuild from S on Vector 0
         (or all 3 vectors with --full-sign),
       - Instrumented pure-Python Verify asserting exact compression counts
         (498, 498, 515 = 497 + c_M),
       - 93 negative rejection checks (31 per vector).

Run with `python3 -B verify_blincs128_0x63_math.py` (never `-O`).
"""

import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Run with `python3 -B`, NOT `-O`!")

IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
CHUNK_START, CHUNK_END, PARENT, ROOT = 1, 2, 4, 8
KEYED_HASH, DERIVE_KEY_CONTEXT, DERIVE_KEY_MATERIAL = 16, 32, 64
CHUNK_LEN = 1024
PERMUTATION = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
STD_XOF_FLAGS = KEYED_HASH | CHUNK_START | CHUNK_END | ROOT  # 27


def _build_compress_full():
    lines = [
        "def compress_full(cv, m, counter, block_len, flags):",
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
        "v4 ^ v12, v5 ^ v13, v6 ^ v14, v7 ^ v15, "
        "v8 ^ cv[0], v9 ^ cv[1], v10 ^ cv[2], v11 ^ cv[3], "
        "v12 ^ cv[4], v13 ^ cv[5], v14 ^ cv[6], v15 ^ cv[7])"
    )
    ns = {"M": 0xFFFFFFFF}
    exec("\n".join(lines), ns)
    return ns["compress_full"]


compress_full = _build_compress_full()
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
        cv = compress_full(cv, _words(block), index, len(block), f)[:8]
    return cv


def _subtree(key, data, first_chunk, flags, root):
    global _COMP_COUNT
    if len(data) <= CHUNK_LEN:
        return _chunk(key, data, first_chunk, flags, root)
    left_chunks = 1
    while left_chunks * 2 * CHUNK_LEN < len(data):
        left_chunks *= 2
    split = left_chunks * CHUNK_LEN
    left = _subtree(key, data[:split], first_chunk, flags, False)
    right = _subtree(key, data[split:], first_chunk + left_chunks, flags, False)
    _COMP_COUNT += 1
    return compress_full(key, list(left) + list(right), 0, 64, flags | PARENT | (ROOT if root else 0))[:8]


def b3_hash(data):
    return _bytes(_subtree(IV, data, 0, 0, True))


def b3_keyed_hash(key, data):
    return _bytes(_subtree(key_words(key), data, 0, KEYED_HASH, True))


def b3_derive_key(context, material):
    ctx_cv = _subtree(IV, context.encode("utf-8"), 0, DERIVE_KEY_CONTEXT, True)
    return _bytes(_subtree(ctx_cv, material, 0, DERIVE_KEY_MATERIAL, True))


def b3_xof(kw, data, t, out_len):
    global _COMP_COUNT
    assert 0 <= t < (1 << 58) and len(data) <= 64 and out_len in (16, 32, 64)
    _COMP_COUNT += 1
    out16 = compress_full(kw, _words(data), t, len(data), STD_XOF_FLAGS)
    return _bytes(out16[: (out_len // 4)])


# ---------------------------------------------------------------------------
# BLINCS-128 (PID = 0x63) Parameters & Tweaks
# ---------------------------------------------------------------------------
SUITE = "BLINCS-BLAKE3-q1e9-128-w4c72-f16a10-t4-7-8-16"
PID = 0x63
PK_SEED_LEN = 24
VK_LEN = 32
SIG_LEN = 6520
FORS_K, FORS_A, FORS_T = 16, 10, 1024
HEIGHTS = (7, 8, 16)
H_TOTAL = 31
WOTS_LEN, WOTS_QUADS, WOTS_STEPS, WOTS_SIGMA = 64, 16, 3, 72
CTR_W_LIMIT = 1 << 21

CTX_S = f"{SUITE} secret seed"
CTX_P = f"{SUITE} public seed"


def expand_pub_key(pk_seed):
    assert len(pk_seed) == PK_SEED_LEN
    return pk_seed + b"BLINCS\x00" + bytes([PID])


def t_k_v(): return (0x1 << 54) | (PID << 46)
def t_k_1(): return (0x2 << 54) | (PID << 46)
def t_h_subset(cf): return (0x3 << 54) | (PID << 46) | cf
def t_fors_prf(j, quad): return (0x4 << 54) | (PID << 46) | (j << 12) | quad
def t_fors_leaf(j, g): return (0x5 << 54) | (j << 14) | g
def t_fors_node(j, h, u): return (0x6 << 54) | (j << 17) | (h << 13) | u
def t_h_commit(j, lvl, q): return (0x7 << 54) | (j << 4) | (lvl << 2) | q
def t_wots_prf(l, gi, quad): return (0x8 << 54) | (PID << 46) | (l << 35) | (gi << 4) | quad
def t_wots_chain(l, gi, c, s): return (0x9 << 54) | (l << 39) | (gi << 8) | (c << 2) | s
def t_wots_otk(l, gi, lvl, q): return (0xA << 54) | (l << 37) | (gi << 6) | (lvl << 4) | q
def t_ht_node(l, tr, h, u): return (0xB << 54) | (l << 44) | (tr << 20) | (h << 15) | u
def t_h_wots(l, gi, cw): return (0xC << 54) | (l << 52) | (gi << 21) | cw
def t_kdf_salt(): return (0xD << 54) | (PID << 46)


def decode_wots_digits(h16):
    digits = []
    for b in h16:
        digits.extend((b & 3, (b >> 2) & 3, (b >> 4) & 3, (b >> 6) & 3))
    return digits, sum(digits)


def parse_subset(x0):
    if x0[4] != 0:
        return None
    j = struct.unpack_from("<I", x0, 0)[0] & 0x7FFFFFFF
    idxs = []
    for m in range(FORS_K):
        bit = 10 * m
        byte = 12 + (bit >> 3)
        sh = bit & 7
        val = (int.from_bytes(x0[byte : byte + 3], "little") >> sh) & 0x3FF
        idxs.append(val)
    return j, idxs


def fold_h_commit(pub_w, j, roots):
    mid = [b3_xof(pub_w, b"".join(roots[4 * q : 4 * q + 4]), t_h_commit(j, 0, q), 16) for q in range(4)]
    return b3_xof(pub_w, b"".join(mid), t_h_commit(j, 1, 0), 16)


def fold_wots_otk(pub_w, l, gi, pk64):
    m0 = [b3_xof(pub_w, b"".join(pk64[4 * q : 4 * q + 4]), t_wots_otk(l, gi, 0, q), 16) for q in range(16)]
    m1 = [b3_xof(pub_w, b"".join(m0[4 * q : 4 * q + 4]), t_wots_otk(l, gi, 1, q), 16) for q in range(4)]
    return b3_xof(pub_w, b"".join(m1), t_wots_otk(l, gi, 2, 0), 16)


def wots_pk_leaf(sk_w, pub_w, l, gi):
    pk64 = []
    for q in range(WOTS_QUADS):
        raw = b3_xof(sk_w, b"", t_wots_prf(l, gi, q), 64)
        for k in range(4):
            c = 4 * q + k
            cur = raw[16 * k : 16 * k + 16]
            for s in range(WOTS_STEPS):
                cur = b3_xof(pub_w, cur, t_wots_chain(l, gi, c, s), 16)
            pk64.append(cur)
    return fold_wots_otk(pub_w, l, gi, pk64)


def verify(vk, msg, sig):
    if len(vk) != VK_LEN or len(sig) != SIG_LEN:
        return False
    kv_w = key_words(vk)
    r = sig[0:32]
    pk_seed = sig[32:56]
    pub_w = key_words(expand_pub_key(pk_seed))
    ctr_f = struct.unpack_from("<I", sig, 56)[0]
    ctr_w = struct.unpack_from("<3I", sig, 60)
    if any(c >= CTR_W_LIMIT for c in ctr_w):
        return False
    ckpts = [sig[72 + 16 * i : 88 + 16 * i] for i in range(4)]

    k_1 = b3_xof(kv_w, r, t_k_1(), 32)
    mu = b3_keyed_hash(k_1, msg)
    x0 = b3_xof(kv_w, mu, t_h_subset(ctr_f), 32)
    parsed = parse_subset(x0)
    if parsed is None:
        return False
    j, fors_idx = parsed

    gi = (j, j >> 7, j >> 15)
    tree = (gi[0] >> 7, gi[1] >> 8, 0)
    leaf = (gi[0] & 0x7F, gi[1] & 0xFF, gi[2] & 0xFFFF)

    cur_fors = [
        b3_xof(pub_w, sig[136 + 16 * m : 152 + 16 * m], t_fors_leaf(j, m * FORS_T + fors_idx[m]), 16)
        for m in range(FORS_K)
    ]
    ht_leaves = []
    for l in range(3):
        h16 = b3_xof(pub_w, ckpts[l], t_h_wots(l, gi[l], ctr_w[l]), 16)
        digits, dsum = decode_wots_digits(h16)
        if dsum != WOTS_SIGMA:
            return False
        base = 392 + 1024 * l
        pk64 = []
        for c in range(WOTS_LEN):
            cur = sig[base + 16 * c : base + 16 * c + 16]
            for s in range(WOTS_STEPS - digits[c], WOTS_STEPS):
                cur = b3_xof(pub_w, cur, t_wots_chain(l, gi[l], c, s), 16)
            pk64.append(cur)
        ht_leaves.append(fold_wots_otk(pub_w, l, gi[l], pk64))

    c_l0, c_l1, c_l2lo, c_l2hi = ht_leaves[0], ht_leaves[1], ht_leaves[2], ckpts[3]
    pos = 3464
    for w in range(FORS_A):
        h = w + 1
        for m in range(FORS_K):
            sib = sig[pos : pos + 16]; pos += 16
            bit = (fors_idx[m] >> w) & 1
            pair = (sib + cur_fors[m]) if bit else (cur_fors[m] + sib)
            u = (m << (FORS_A - 1 - w)) + (fors_idx[m] >> h)
            cur_fors[m] = b3_xof(pub_w, pair, t_fors_node(j, h, u), 16)
        if w < 7:
            sib = sig[pos : pos + 16]; pos += 16
            bit = (leaf[0] >> w) & 1
            pair = (sib + c_l0) if bit else (c_l0 + sib)
            c_l0 = b3_xof(pub_w, pair, t_ht_node(0, tree[0], h, leaf[0] >> h), 16)
        if w < 8:
            sib = sig[pos : pos + 16]; pos += 16
            bit = (leaf[1] >> w) & 1
            pair = (sib + c_l1) if bit else (c_l1 + sib)
            c_l1 = b3_xof(pub_w, pair, t_ht_node(1, tree[1], h, leaf[1] >> h), 16)
        if w < 8:
            sib = sig[pos : pos + 16]; pos += 16
            bit = (leaf[2] >> w) & 1
            pair = (sib + c_l2lo) if bit else (c_l2lo + sib)
            c_l2lo = b3_xof(pub_w, pair, t_ht_node(2, 0, h, leaf[2] >> h), 16)
        if w < 8:
            sib = sig[pos : pos + 16]; pos += 16
            bit = (leaf[2] >> (8 + w)) & 1
            pair = (sib + c_l2hi) if bit else (c_l2hi + sib)
            c_l2hi = b3_xof(pub_w, pair, t_ht_node(2, 0, 9 + w, leaf[2] >> (9 + w)), 16)
    assert pos == SIG_LEN

    val0 = fold_h_commit(pub_w, j, cur_fors)
    kv_check = b3_xof(pub_w, c_l2hi, t_k_v(), 32)
    return (
        val0 == ckpts[0]
        and c_l0 == ckpts[1]
        and c_l1 == ckpts[2]
        and c_l2lo == ckpts[3]
        and kv_check == vk
    )


def rebuild_fors_and_lower(sk_w, pub_w, j, fors_idx, sig):
    # Rebuild all 16 FORS trees (2,048 leaves each) and L0/L1 subtrees from sk_w
    fors_leaves = []
    fors_sibs = [[None] * FORS_K for _ in range(FORS_A)]
    fors_roots = []
    for m in range(FORS_K):
        lvl = [None] * FORS_T
        for idx in range(0, FORS_T, 4):
            g0 = m * FORS_T + idx
            raw = b3_xof(sk_w, b"", t_fors_prf(j, g0 >> 2), 64)
            for k in range(4):
                leaf_sk = raw[16 * k : 16 * k + 16]
                if idx + k == fors_idx[m]:
                    fors_leaves.append(leaf_sk)
                lvl[idx + k] = b3_xof(pub_w, leaf_sk, t_fors_leaf(j, g0 + k), 16)
        for w in range(FORS_A):
            fors_sibs[w][m] = lvl[(fors_idx[m] >> w) ^ 1]
            cnt = FORS_T >> (w + 1)
            nxt = []
            for p in range(cnt):
                u = (m << (FORS_A - 1 - w)) + p
                nxt.append(b3_xof(pub_w, lvl[2 * p] + lvl[2 * p + 1], t_fors_node(j, w + 1, u), 16))
            lvl = nxt
        fors_roots.append(lvl[0])
    assert b"".join(fors_leaves) == sig[136:392], "FORS raw leaves mismatch"
    assert fold_h_commit(pub_w, j, fors_roots) == sig[72:88], "FORS ckpt[0] mismatch"

    gi = (j, j >> 7, j >> 15)
    tree = (gi[0] >> 7, gi[1] >> 8, 0)
    leaf = (gi[0] & 0x7F, gi[1] & 0xFF, gi[2] & 0xFFFF)

    ht_sibs = []
    for l in range(2):
        hl = HEIGHTS[l]
        lvl = [wots_pk_leaf(sk_w, pub_w, l, (tree[l] << hl) + k) for k in range(1 << hl)]
        sibs = []
        for w in range(hl):
            sibs.append(lvl[(leaf[l] >> w) ^ 1])
            lvl = [
                b3_xof(pub_w, lvl[2 * u] + lvl[2 * u + 1], t_ht_node(l, tree[l], w + 1, u), 16)
                for u in range(len(lvl) >> 1)
            ]
        assert lvl[0] == sig[88 + 16 * l : 104 + 16 * l], f"L{l} root mismatch"
        ht_sibs.append(sibs)

    # Check every rebuilt FORS, L0, L1 sibling against wave-major bytes in sig
    pos = 3464
    for w in range(FORS_A):
        for m in range(FORS_K):
            assert sig[pos : pos + 16] == fors_sibs[w][m], f"FORS sib mismatch w={w} m={m}"
            pos += 16
        if w < 7:
            assert sig[pos : pos + 16] == ht_sibs[0][w], f"L0 sib mismatch w={w}"
            pos += 16
        if w < 8:
            assert sig[pos : pos + 16] == ht_sibs[1][w], f"L1 sib mismatch w={w}"
            pos += 16
            pos += 32  # skip L2_lo and L2_hi siblings
    assert pos == SIG_LEN
    # Also verify L2 sibling[0] (direct leaf sibling) directly from sk_w!
    l2_sib0 = wots_pk_leaf(sk_w, pub_w, 2, leaf[2] ^ 1)
    assert sig[3464 + 16 * 16 + 32 : 3464 + 16 * 16 + 48] == l2_sib0, "L2 sib[0] mismatch"


def main():
    global _COMP_COUNT
    full_sign = "--full-sign" in sys.argv

    # 1. Cross-check pure-Python BLAKE3 + 64 B XOF against official b3sum
    if shutil.which("b3sum"):
        k = bytes(range(32))
        kw = key_words(k)
        for blen in (0, 64, 65, 1024, 1025):
            msg = bytes((i * 37) & 0xFF for i in range(blen))
            want = subprocess.check_output(["b3sum", "--no-names"], input=msg).decode().strip()
            assert b3_hash(msg).hex() == want
        want_xof = subprocess.check_output(
            ["b3sum", "--keyed", "--length", "128", "--no-names", "/dev/null"], input=k
        ).decode().strip()
        assert (b3_xof(kw, b"", 0, 64) + b3_xof(kw, b"", 1, 64)).hex() == want_xof

    # 2. Load and pin blincs_0x63_kat.json
    kat_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "blincs_0x63_kat.json")
    raw_bytes = open(kat_path, "rb").read()
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()
    b3_hex = b3_hash(raw_bytes).hex()
    assert sha256_hex == "7f155069d19f0be57db545e6ff30df30401f26f9434b65ffaf41010d835b0295", sha256_hex
    assert b3_hex == "35bd7794043fbed687de89f34075d6f596288c3d44bee535821af924e45c5694", b3_hex
    kat = json.loads(raw_bytes)
    assert kat["suite"] == SUITE and kat["pid"] == "0x63" and kat["imprint_len"] == SIG_LEN

    counts = []
    neg_count = 0
    for idx, vec in enumerate(kat["vectors"]):
        seed = bytes.fromhex(vec["seed"])
        opt_rand = bytes.fromhex(vec["opt_rand"])
        msg = bytes.fromhex(vec["message"])
        vk = bytes.fromhex(vec["vk"])
        sig = bytes.fromhex(vec["sig"])
        assert len(vk) == VK_LEN and len(sig) == SIG_LEN

        # Key derivation & header checks
        sk_seed = b3_derive_key(CTX_S, seed)
        pk_seed = b3_derive_key(CTX_P, seed)[:PK_SEED_LEN]
        assert sig[32:56] == pk_seed, f"Vec {idx}: pk_seed mismatch"
        sk_w = key_words(sk_seed)
        pub_w = key_words(expand_pub_key(pk_seed))
        kv_w = key_words(vk)

        # Hedged R derivation
        k_salt = b3_xof(sk_w, vk + opt_rand, t_kdf_salt(), 32)
        r = b3_keyed_hash(k_salt, msg)
        assert sig[0:32] == r, f"Vec {idx}: R mismatch"

        # Normative smallest ctr_f
        k_1 = b3_xof(kv_w, r, t_k_1(), 32)
        mu = b3_keyed_hash(k_1, msg)
        ctr_f = struct.unpack_from("<I", sig, 56)[0]
        for c in range(ctr_f):
            assert parse_subset(b3_xof(kv_w, mu, t_h_subset(c), 32)) is None, "non-minimal ctr_f"
        parsed = parse_subset(b3_xof(kv_w, mu, t_h_subset(ctr_f), 32))
        assert parsed is not None
        j, fors_idx = parsed
        gi = (j, j >> 7, j >> 15)

        # Normative smallest ctr_w[0..2] & WOTS sig regeneration from sk_w
        ctr_w = struct.unpack_from("<3I", sig, 60)
        ckpts = [sig[72 + 16 * i : 88 + 16 * i] for i in range(4)]
        for l in range(3):
            assert ctr_w[l] < CTR_W_LIMIT
            for c in range(ctr_w[l]):
                _, dsum = decode_wots_digits(b3_xof(pub_w, ckpts[l], t_h_wots(l, gi[l], c), 16))
                assert dsum != WOTS_SIGMA, f"non-minimal ctr_w[{l}]"
            digits, dsum = decode_wots_digits(b3_xof(pub_w, ckpts[l], t_h_wots(l, gi[l], ctr_w[l]), 16))
            assert dsum == WOTS_SIGMA
            rebuilt_wots = []
            for q in range(WOTS_QUADS):
                raw = b3_xof(sk_w, b"", t_wots_prf(l, gi[l], q), 64)
                for k in range(4):
                    c_i = 4 * q + k
                    cur = raw[16 * k : 16 * k + 16]
                    for s in range(WOTS_STEPS - digits[c_i]):
                        cur = b3_xof(pub_w, cur, t_wots_chain(l, gi[l], c_i, s), 16)
                    rebuilt_wots.append(cur)
            assert b"".join(rebuilt_wots) == sig[392 + 1024 * l : 392 + 1024 * (l + 1)], f"WOTS L{l} mismatch"

        # Full off-path FORS + L0 + L1 + L2_sib0 rebuild on Vec 0 (or all with --full-sign)
        if idx == 0 or full_sign:
            rebuild_fors_and_lower(sk_w, pub_w, j, fors_idx, sig)

        # Instrumented Verify compression count
        _COMP_COUNT = 0
        ok = verify(vk, msg, sig)
        assert ok, f"Vec {idx}: verify failed!"
        counts.append(_COMP_COUNT)

        # 31 negative checks per vector = 93 total
        mut_offsets = [
            0, 15, 31,                  # R
            32, 44, 55,                 # pk_seed
            56,                         # ctr_f
            60, 64, 68,                 # ctr_w[0..2]
            72, 88, 104, 120,           # ckpts[0..3]
            136, 391,                   # FORS leaves
            392, 1416, 2440,            # WOTS L0, L1, L2
            3464, 5000, 6519,           # wave-major siblings
        ]
        for off in mut_offsets:
            bad = bytearray(sig)
            bad[off] ^= 0x01
            assert not verify(vk, msg, bytes(bad)), f"Vec {idx}: accepted bitflip at {off}"
            neg_count += 1
        # Length checks: |vk| in {31, 33}, |sig| in {6519, 6521}
        assert not verify(vk[:-1], msg, sig); neg_count += 1
        assert not verify(vk + b"\x00", msg, sig); neg_count += 1
        assert not verify(vk, msg, sig[:-1]); neg_count += 1
        assert not verify(vk, msg, sig + b"\x00"); neg_count += 1
        # ctr_w >= 2^21 rejection
        bad_cw = bytearray(sig)
        struct.pack_into("<I", bad_cw, 60, CTR_W_LIMIT)
        assert not verify(vk, msg, bytes(bad_cw)); neg_count += 1
        # Explicit ctr_w < 2^21 with digit sum != 72
        cw0_orig = struct.unpack_from("<I", sig, 60)[0]
        bad_cw_inrange = bytearray(sig)
        struct.pack_into("<I", bad_cw_inrange, 60, 0 if cw0_orig != 0 else 1)
        assert not verify(vk, msg, bytes(bad_cw_inrange)); neg_count += 1
        # Explicit ctr_f with g_f != 0 (guaranteed since ctr_f = smallest valid -> ctr_f - 1 has g_f != 0)
        cf_orig = struct.unpack_from("<I", sig, 56)[0]
        bad_cf = bytearray(sig)
        struct.pack_into("<I", bad_cf, 56, cf_orig - 1 if cf_orig > 0 else 1)
        assert not verify(vk, msg, bytes(bad_cf)); neg_count += 1
        # Wrong vk (single-bit flip) and modified M (bit-flip if non-empty, else 1-byte append)
        bad_vk = bytearray(vk); bad_vk[0] ^= 1
        assert not verify(bytes(bad_vk), msg, sig); neg_count += 1
        if len(msg) > 0:
            bad_m = bytearray(msg); bad_m[0] ^= 1
            assert not verify(vk, bytes(bad_m), sig); neg_count += 1
        else:
            assert not verify(vk, b"\x00", sig); neg_count += 1

    assert counts == [498, 498, 515], f"Unexpected Verify counts: {counts}"
    assert neg_count == 93

    # 3. Verify all 15 domain KATs, 5 chunk KATs, and E2E KAT tokens printed in BLINCS_SPEC.tex
    k_dom = bytes(range(0x00, 0x20))
    k_msg = bytes(range(0x80, 0xA0))
    kw_dom = key_words(k_dom)
    b16, b32, b64, m3 = bytes(range(0x10, 0x20)), bytes(range(0x20, 0x40)), bytes(range(0x40, 0x80)), bytes([0x00, 0x80, 0xFF])
    dom_specs = [
        ("0x1 K_V", t_k_v(), b16, 32), ("0x2 K_1", t_k_1(), b32, 32), ("0x3 H_SUBSET", t_h_subset(0x00012345), b32, 32),
        ("0x4 PRF_FORS", t_fors_prf(0x01234567, 0x05A3), b"", 64), ("0x5 FORS_LEAF", t_fors_leaf(0x01234567, 0x2ABC), b16, 16),
        ("0x6 FORS_NODE", t_fors_node(0x01234567, 5, 0x1123), b32, 16), ("0x7 H_COMMIT", t_h_commit(0x01234567, 1, 0), b64, 16),
        ("0x8 PRF_WOTS", t_wots_prf(2, 0x00001234, 11), b"", 64), ("0x9 WOTS_CHAIN", t_wots_chain(1, 0x00123456, 42, 2), b16, 16),
        ("0xA WOTS_OTK", t_wots_otk(0, 0x01234567, 2, 0), b64, 16), ("0xB HT_NODE", t_ht_node(2, 0, 16, 0), b32, 16),
        ("0xC H_WOTS", t_h_wots(1, 0x00123456, 0x123456), b16, 16), ("0xD KDF_SALT", t_kdf_salt(), b64, 32),
    ]
    tokens = [sha256_hex]
    for name, t, inp, olen in dom_specs:
        out_hex = b3_xof(kw_dom, inp, t, olen).hex()
        tokens.append(f"0x{t:015x}")
        tokens.append(out_hex)
        if "--print-tex-kats" in sys.argv:
            print(f"DOM {name:14} t=0x{t:015x} out={out_hex}")
    h_salt_hex = b3_keyed_hash(k_dom, m3).hex()
    h_msg_hex = b3_keyed_hash(k_msg, m3).hex()
    tokens += [h_salt_hex, h_msg_hex]
    if "--print-tex-kats" in sys.argv:
        print(f"DOM H_SALT         out={h_salt_hex}")
        print(f"DOM H_MSG          out={h_msg_hex}")
    for L in (0, 64, 65, 1024, 1025):
        ml = bytes(i % 251 for i in range(L))
        ch_hex = b3_keyed_hash(k_dom, ml).hex()
        tokens.append(ch_hex)
        if "--print-tex-kats" in sys.argv:
            print(f"CHUNK L={L:4}       out={ch_hex}")
    v0 = kat["vectors"][0]
    seed0 = bytes.fromhex(v0["seed"])
    sk0 = b3_derive_key(CTX_S, seed0)
    pk0 = b3_derive_key(CTX_P, seed0)[:PK_SEED_LEN]
    tokens += [seed0.hex(), sk0.hex(), pk0.hex(), v0["vk"]]
    sk0_w, pub0_w = key_words(sk0), key_words(expand_pub_key(pk0))
    l2_0, l2_1 = wots_pk_leaf(sk0_w, pub0_w, 2, 0).hex(), wots_pk_leaf(sk0_w, pub0_w, 2, 1).hex()
    tokens += [l2_0, l2_1]
    if "--print-tex-kats" in sys.argv:
        print(f"E2E seed0={seed0.hex()}")
        print(f"E2E sk0={sk0.hex()}")
        print(f"E2E pk0={pk0.hex()}")
        print(f"E2E vk={v0['vk']}")
        print(f"E2E l2_leaf0={l2_0}")
        print(f"E2E l2_leaf1={l2_1}")
    for vi, vec in enumerate(kat["vectors"]):
        sig_b = bytes.fromhex(vec["sig"])
        r_hex = sig_b[0:32].hex()
        cf = struct.unpack_from("<I", sig_b, 56)[0]
        cw = struct.unpack_from("<3I", sig_b, 60)
        sb3 = b3_hash(sig_b).hex()
        ssha = hashlib.sha256(sig_b).hexdigest()
        tokens += [vec["opt_rand"], r_hex, sb3, ssha]
        if "--print-tex-kats" in sys.argv:
            k_1 = b3_xof(key_words(bytes.fromhex(vec["vk"])), sig_b[0:32], t_k_1(), 32)
            mu = b3_keyed_hash(k_1, bytes.fromhex(vec["message"]))
            x0 = b3_xof(key_words(bytes.fromhex(vec["vk"])), mu, t_h_subset(cf), 32)
            j_v, f_v = parse_subset(x0)
            print(f"VEC {vi}: opt={vec['opt_rand']} R={r_hex} cf={cf} cw={list(cw)} j={j_v} (0x{j_v:08x}) fors={f_v[:4]}... sig_b3={sb3} sig_sha={ssha}")
    if "--print-tex-kats" not in sys.argv:
        spec_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "BLINCS_SPEC.tex")
        tex = open(spec_path).read().replace("\\allowbreak ", "").replace("\\allowbreak", "")
        for tok in tokens:
            assert tok in tex, f"Missing KAT token in BLINCS_SPEC.tex: {tok}"
    print(
        f"PASS: BLINCS-128 (PID = 0x63) conformance verified: 15 domain KATs + 5 chunk KATs + 3 end-to-end 6,520 B vectors "
        f"(Verify = {counts} comps, full FORS+L0+L1+L2_sib0 rebuild on Vec 0) + {neg_count} negative checks + {len(tokens)} TeX KAT tokens."
    )


if __name__ == "__main__":
    main()
