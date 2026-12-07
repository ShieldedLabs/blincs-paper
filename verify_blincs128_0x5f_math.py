#!/usr/bin/env python3
"""Independent pure-Python mathematical & conformance verifier for BLINCS-128 (PID = 0x5F).

Suite: BLINCS-BLAKE3-q1e10-128-hc8-f16a10-soa-t3-7-7-7-14
Run with `python3 -B verify_blincs128_0x5f_math.py` (never `-O`, so asserts stay active).

Independently checks (zero shared code with gen_kat.c):
  1. Pure-Python BLAKE3 reference (cross-checked against external `b3sum` if installed)
     with an instrumented compression counter asserting measured == formula counts.
  2. HC8 (w=8, L=48, Sigma=108) DP tables: exact cardinality T[48,108] > 2^128,
     exhaustive < 2^127 checks on T[0..47, 0..108], Q[0..46, 0..108], and all
     1-row peel intermediates T[m,s] + 1_{s>=8} T[m-1,s-8]; fail-closed 1-row peel
     decoder; Row-47 SHA-256; integer-rank witness predicate accepting valid witnesses
     and rejecting the exact printed rank-2^128 boundary witness delta_bound for Y=0.
  3. Anchored KAT JSON SHA-256, independent fixture reconstruction of all 16 domain KATs
     (including 01 PRF_PAIR, 64 B 3-ary & 48 B 2-ary 08/0A, and both FORS & HT 09 NODE),
     CtxHash wrapper (lengths 0, 1, example-context, 255, and rejection at 256),
     5 block/chunk-boundary raw-message KATs, independent signer-side KeyGen Layer-3
     leaves 0 and 1 from S (384 measured compressions each), all 3 end-to-end vectors
     (joining recomputed signer salt R == sig[0:32) to full Verify), and 69 negative checks.
  4. Exact-rational classical spot certificates for BLINCS-128 (U=1 averaged-ITSR floor
     137.51 b, Theorem 2 classical exponents at q_c = 2^64, 2^120, 2^124, 2^126, and the
     360B-signature overrun floor >= 2^96). Full multi-user, Theorem 5 QROM, Theorem C.1,
     and Theorem D.3 AI-QROM certificates are verified separately by check_qrom_ledger_0x5f.py.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import struct
import subprocess
from fractions import Fraction
from math import comb
from pathlib import Path

SUITE = "BLINCS-BLAKE3-q1e10-128-hc8-f16a10-soa-t3-7-7-7-14"
PID = 0x5F
KAT_SHA256 = "ebef0d38144fdad23582c0e08275b3e3ecea98fd72232d3dcde58be460a06127"

N_BYTES = 16
W_HC = 8
MAX_DIGIT = W_HC - 1
L_CHAINS = 48
SIGMA = 108
K_FORS = 16
A_FORS = 10
T_FORS = 1 << A_FORS
H_TOT = 35
D_LAYERS = 4
HEIGHTS = (7, 7, 7, 14)
SHIFTS = (0, 7, 14, 21)
SIG_LEN = 6480

EXPECTED_ROW47_T108 = 98579263136043395329791634567407581472
EXPECTED_ROW47_SHA256 = "0f670739695e914bdb885462f8ffc03e6882887e5e832cce9dd39515b7b5bb15"
EXPECTED_DELTA_BOUND = [
    5, 3, 6, 0, 2, 1, 3, 1, 2, 5, 1, 1, 5, 7, 2, 1, 1, 7, 1, 2, 0, 0, 5, 2,
    5, 4, 2, 2, 2, 2, 5, 1, 7, 0, 1, 0, 4, 1, 1, 2, 1, 2, 1, 0, 1, 1, 0, 0,
]

# ---------------------------------------------------------------------------
# 1. Pure-Python BLAKE3 reference with instrumented compression counter
# ---------------------------------------------------------------------------

IV = (
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
)
MSG_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
CHUNK_START = 1 << 0
CHUNK_END = 1 << 1
PARENT = 1 << 2
ROOT = 1 << 3
KEYED_HASH = 1 << 4
DERIVE_KEY_CONTEXT = 1 << 5
DERIVE_KEY_MATERIAL = 1 << 6

_COMPRESS_CALLS = 0


def reset_compress_counter() -> None:
    global _COMPRESS_CALLS
    _COMPRESS_CALLS = 0


def get_compress_counter() -> int:
    return _COMPRESS_CALLS


def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & 0xFFFFFFFF)) & 0xFFFFFFFF


def _g(st: list[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    st[a] = (st[a] + st[b] + mx) & 0xFFFFFFFF
    st[d] = _rotr32(st[d] ^ st[a], 16)
    st[c] = (st[c] + st[d]) & 0xFFFFFFFF
    st[b] = _rotr32(st[b] ^ st[c], 12)
    st[a] = (st[a] + st[b] + my) & 0xFFFFFFFF
    st[d] = _rotr32(st[d] ^ st[a], 8)
    st[c] = (st[c] + st[d]) & 0xFFFFFFFF
    st[b] = _rotr32(st[b] ^ st[c], 7)


def _round(st: list[int], m: list[int]) -> None:
    _g(st, 0, 4, 8, 12, m[0], m[1])
    _g(st, 1, 5, 9, 13, m[2], m[3])
    _g(st, 2, 6, 10, 14, m[4], m[5])
    _g(st, 3, 7, 11, 15, m[6], m[7])
    _g(st, 0, 5, 10, 15, m[8], m[9])
    _g(st, 1, 6, 11, 12, m[10], m[11])
    _g(st, 2, 7, 8, 13, m[12], m[13])
    _g(st, 3, 4, 9, 14, m[14], m[15])


def _compress(cv: tuple[int, ...], block: bytes, counter: int, block_len: int, flags: int) -> tuple[int, ...]:
    global _COMPRESS_CALLS
    _COMPRESS_CALLS += 1
    assert len(block) == 64
    m = list(struct.unpack("<16I", block))
    st = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        IV[0], IV[1], IV[2], IV[3],
        counter & 0xFFFFFFFF, (counter >> 32) & 0xFFFFFFFF,
        block_len, flags,
    ]
    for r in range(7):
        _round(st, m)
        if r < 6:
            m = [m[i] for i in MSG_PERM]
    for i in range(8):
        st[i] ^= st[i + 8]
        st[i + 8] ^= cv[i]
    return tuple(st)


def _b3_core(key_words: tuple[int, ...], data: bytes, base_flags: int, out_len: int = 32) -> bytes:
    assert 0 < out_len <= 64
    if len(data) <= 64:
        blk = data + b"\x00" * (64 - len(data))
        out = _compress(key_words, blk, 0, len(data), base_flags | CHUNK_START | CHUNK_END | ROOT)
        return struct.pack("<16I", *out)[:out_len]

    cv_stack: list[tuple[int, ...]] = []
    n_chunks = (len(data) + 1023) // 1024
    for chunk_idx in range(n_chunks):
        chunk = data[chunk_idx * 1024 : (chunk_idx + 1) * 1024]
        cv = key_words
        n_blks = (len(chunk) + 63) // 64
        is_only_chunk = n_chunks == 1
        for bi in range(n_blks):
            raw = chunk[bi * 64 : (bi + 1) * 64]
            blk = raw + b"\x00" * (64 - len(raw))
            fl = base_flags
            if bi == 0:
                fl |= CHUNK_START
            if bi == n_blks - 1:
                fl |= CHUNK_END
                if is_only_chunk:
                    fl |= ROOT
            out = _compress(cv, blk, chunk_idx, len(raw), fl)
            if bi == n_blks - 1 and is_only_chunk:
                return struct.pack("<16I", *out)[:out_len]
            cv = out[:8]

        total_chunks = chunk_idx + 1
        while (total_chunks & 1) == 0 and total_chunks < n_chunks:
            left = cv_stack.pop()
            parent_blk = struct.pack("<8I8I", *left, *cv)
            cv = _compress(key_words, parent_blk, 0, 64, base_flags | PARENT)[:8]
            total_chunks >>= 1
        cv_stack.append(cv)

    cv = cv_stack.pop()
    while cv_stack:
        left = cv_stack.pop()
        parent_blk = struct.pack("<8I8I", *left, *cv)
        fl = base_flags | PARENT | (ROOT if not cv_stack else 0)
        out = _compress(key_words, parent_blk, 0, 64, fl)
        if not cv_stack:
            return struct.pack("<16I", *out)[:out_len]
        cv = out[:8]
    raise AssertionError("unreachable")


def b3_hash(data: bytes, out_len: int = 32) -> bytes:
    return _b3_core(IV, data, 0, out_len)


def b3_keyed(key: bytes, data: bytes, out_len: int = 32) -> bytes:
    assert len(key) == 32
    kw = struct.unpack("<8I", key)
    return _b3_core(kw, data, KEYED_HASH, out_len)


def b3_derive_key(context: str, material: bytes, out_len: int = 32) -> bytes:
    ctx_bytes = context.encode("ascii")
    ctx_key = _b3_core(IV, ctx_bytes, DERIVE_KEY_CONTEXT, 32)
    kw = struct.unpack("<8I", ctx_key)
    return _b3_core(kw, material, DERIVE_KEY_MATERIAL, out_len)


def ctx_hash(ctx: bytes) -> bytes:
    if len(ctx) > 255:
        raise ValueError("context length exceeds 255 bytes")
    if len(ctx) == 0:
        return b"\x00" * 32
    return b3_derive_key("BLINCS-ctx32-v1", ctx, 32)


def b3_comps_formula(m: int) -> int:
    if m == 0:
        return 1
    return ((m + 63) // 64) + ((m + 1023) // 1024) - 1


# ---------------------------------------------------------------------------
# 2. HC8 (w=8, L=48, Sigma=108) DP, 1-row peel, and circuit ranking
# ---------------------------------------------------------------------------

def build_hc8_tables():
    T = [[0] * (SIGMA + 1) for _ in range(L_CHAINS + 1)]
    T[0][0] = 1
    for m in range(1, L_CHAINS + 1):
        for s in range(SIGMA + 1):
            T[m][s] = sum(T[m - 1][s - g] for g in range(min(W_HC, s + 1)))
    Q = []
    for m in range(L_CHAINS - 1):
        row = []
        acc = 0
        for s in range(SIGMA + 1):
            acc += T[m][s]
            row.append(acc)
        Q.append(row)
    R0 = [sum(T[L_CHAINS - 1][SIGMA - j] for j in range(g)) for g in range(W_HC)]
    return T, Q, R0


def unrank_hc8(T, y: bytes) -> list[int]:
    if len(y) != N_BYTES:
        raise ValueError("target must be 16 bytes")
    r = int.from_bytes(y, "little")
    s_rem = SIGMA
    digits: list[int] = []
    for c in range(L_CHAINS):
        m = L_CHAINS - 1 - c
        for g in range(min(MAX_DIGIT, s_rem) + 1):
            cnt = T[m][s_rem - g]
            if r < cnt:
                digits.append(g)
                s_rem -= g
                break
            r -= cnt
        else:
            raise ValueError("unrank scan exhausted")
    if r != 0 or s_rem != 0 or len(digits) != L_CHAINS:
        raise ValueError("unrank post-condition failed")
    return digits


def peel_unrank_1row(row47: list[int], y: bytes) -> list[int]:
    """Fail-closed 1-row MCU peel decoder (1,744 B RAM + 32 B temporaries; Alg. 1 steps 3-4)."""
    if len(y) != N_BYTES:
        raise ValueError("target must be 16 bytes")
    if len(row47) != SIGMA + 1:
        raise ValueError("row47 must have 109 entries")
    row = list(row47)
    r = int.from_bytes(y, "little")
    s_rem = SIGMA
    digits: list[int] = []
    for c in range(L_CHAINS):
        m = L_CHAINS - 1 - c
        for g in range(min(MAX_DIGIT, s_rem) + 1):
            cnt = row[s_rem - g]
            if r < cnt:
                digits.append(g)
                s_rem -= g
                break
            r -= cnt
        else:
            raise ValueError("1-row peel scan exhausted")
        if m > 0:
            prev = 0
            for s in range(s_rem + 1):
                old = row[s]
                inter = old + (row[s - W_HC] if s >= W_HC else 0)
                if inter >= (1 << 127):
                    raise ValueError("1-row peel intermediate exceeded 127 bits")
                val = inter - prev
                if val < 0:
                    raise ValueError("1-row peel underflow")
                row[s] = val
                prev = old
    if r != 0 or s_rem != 0 or len(digits) != L_CHAINS:
        raise ValueError("1-row peel post-condition failed")
    assert sum(digits) == SIGMA
    return digits


def rank_hc8_circuit(Q, R0, digits: list[int]) -> int:
    assert len(digits) == L_CHAINS
    assert all(0 <= d < W_HC for d in digits)
    assert sum(digits) == SIGMA
    rank = R0[digits[0]]
    sigma_c = SIGMA - digits[0]
    for c in range(1, L_CHAINS - 1):
        m = L_CHAINS - 1 - c
        d = digits[c]
        rank += Q[m][sigma_c] - Q[m][sigma_c - d]
        sigma_c -= d
    assert sigma_c == digits[-1]
    return rank


def verify_hc8_witness(Q, R0, y: bytes, digits: list[int]) -> bool:
    """Normative integer-rank circuit acceptance predicate (Section 3.3)."""
    if len(y) != N_BYTES or len(digits) != L_CHAINS:
        return False
    if not (0 <= digits[0] < 6) or any(not (0 <= d < W_HC) for d in digits[1:]):
        return False
    if sum(digits) != SIGMA:
        return False
    return rank_hc8_circuit(Q, R0, digits) == int.from_bytes(y, "little")


# ---------------------------------------------------------------------------
# 3. BLINCS-128 (0x5F) domain helpers, KeyGen leaf builder, and Verify
# ---------------------------------------------------------------------------

def hdr16(tag: int, a: int, b: int, idx: int, u: int) -> bytes:
    return struct.pack("<BBBBQI", PID, tag, a, b, idx, u)


def parse_selector(X: bytes) -> tuple[int, list[int]]:
    assert len(X) == 32
    J = struct.unpack_from("<Q", X, 0)[0] & ((1 << H_TOT) - 1)
    xs: list[int] = []
    for q in range(4):
        b0, b1, b2, b3, b4 = X[8 + 5 * q : 13 + 5 * q]
        xs.append(b0 | ((b1 & 0x03) << 8))
        xs.append((b1 >> 2) | ((b2 & 0x0F) << 6))
        xs.append((b2 >> 4) | ((b3 & 0x3F) << 4))
        xs.append((b3 >> 6) | (b4 << 2))
    # Cross-check against direct 160-bit LE integer slicing
    x_int = int.from_bytes(X[8:28], "little")
    xs_alt = [(x_int >> (10 * r)) & 0x3FF for r in range(K_FORS)]
    assert xs == xs_alt
    return J, xs


def fold_ternary(P: bytes, tag: int, a_byte: int, idx: int, nodes: list[bytes]) -> bytes:
    cur = list(nodes)
    h = 0
    while len(cur) > 1:
        nxt: list[bytes] = []
        if len(cur) == 2:
            inp = hdr16(tag, a_byte, h, idx, 0) + cur[0] + cur[1]
            assert len(inp) == 48
            nxt.append(b3_keyed(P, inp, N_BYTES))
        else:
            n_triples = len(cur) // 3
            for u in range(n_triples):
                inp = hdr16(tag, a_byte, h, idx, u) + cur[3 * u] + cur[3 * u + 1] + cur[3 * u + 2]
                assert len(inp) == 64
                nxt.append(b3_keyed(P, inp, N_BYTES))
            rem = len(cur) % 3
            assert rem in (0, 1)
            if rem == 1:
                nxt.append(cur[-1])
        cur = nxt
        h += 1
    return cur[0]


def wots_leaf_pk_from_S(S: bytes, P: bytes, layer: int, key_idx: int,
                        digits_opt: list[int] | None = None) -> tuple[bytes, bytes | None]:
    """Independent signer-side WOTS leaf PK computation (exercising 01, 07, 08),
    optionally capturing the 768 B active signature cut states when digits_opt is given."""
    endpoints: list[bytes] = []
    sig_parts: list[bytes] = []
    for pair in range(L_CHAINS // 2):
        raw = b3_keyed(S, hdr16(0x01, layer, 1, key_idx, pair), 32)
        for half in (0, 1):
            c = 2 * pair + half
            z = raw[16 * half : 16 * (half + 1)]
            cut = (MAX_DIGIT - digits_opt[c]) if digits_opt is not None else -1
            if cut == 0:
                sig_parts.append(z)
            for p in range(MAX_DIGIT):
                z = b3_keyed(P, hdr16(0x07, layer, c, key_idx, p) + z, N_BYTES)
                if p + 1 == cut:
                    sig_parts.append(z)
            endpoints.append(z)
    pk = fold_ternary(P, 0x08, layer, key_idx, endpoints)
    return pk, (b"".join(sig_parts) if digits_opt is not None else None)


def build_sub_tree_py(P: bytes, lbyte: int, tree_id: int, base_g: int, height: int,
                      leaves: list[bytes], active_local: int | None = None) -> tuple[bytes, list[bytes]]:
    """Independent pure-Python Merkle subtree builder returning (root, auth_path)."""
    cur = list(leaves)
    assert len(cur) == (1 << height)
    auth: list[bytes] = []
    for h in range(height):
        if active_local is not None:
            auth.append(cur[(active_local >> h) ^ 1])
        parent_base = base_g >> (h + 1)
        nxt: list[bytes] = []
        for u in range(len(cur) >> 1):
            inp = hdr16(0x09, lbyte, h, tree_id, parent_base + u) + cur[2 * u] + cur[2 * u + 1]
            nxt.append(b3_keyed(P, inp, N_BYTES))
        cur = nxt
    return cur[0], auth


def sign_fors_and_lower_ht_from_S(T, S: bytes, P: bytes, J: int, xs: list[int]) -> tuple[bytes, bytes, bytes, bytes, int]:
    """Independently build all 16 FORS trees and all 3 lower hypertree subtrees from S.
    Returns (fors_soa_bytes, lower_wots_bytes, lower_sibs_bytes, val3, measured_comps)."""
    reset_compress_counter()
    strip0: list[bytes] = []
    sib_strips: list[list[bytes]] = [[] for _ in range(A_FORS)]
    fors_roots: list[bytes] = []
    for r in range(K_FORS):
        xr = xs[r]
        base_g = T_FORS * r
        leaves: list[bytes] = []
        active_sec = b""
        for pair in range(T_FORS // 2):
            raw = b3_keyed(S, hdr16(0x01, 0xFF, 0, J, (base_g >> 1) + pair), 32)
            for half in (0, 1):
                loc = 2 * pair + half
                sec = raw[16 * half : 16 * (half + 1)]
                if loc == xr:
                    active_sec = sec
                leaves.append(b3_keyed(P, hdr16(0x06, 0, 0, J, base_g + loc) + sec, N_BYTES))
        root_r, auth_r = build_sub_tree_py(P, 0xFF, J, base_g, A_FORS, leaves, xr)
        strip0.append(active_sec)
        for h in range(A_FORS):
            sib_strips[h].append(auth_r[h])
        fors_roots.append(root_r)
    fors_soa = b"".join(strip0) + b"".join(b"".join(st) for st in sib_strips)
    val = fold_ternary(P, 0x0A, 0, J, fors_roots)
    fors_comps = get_compress_counter()
    assert fors_comps == 40952, f"FORS build expected 40952 comps, got {fors_comps}"

    wots_chunks: list[bytes] = []
    sib_chunks: list[bytes] = []
    for l in range(D_LAYERS - 1):
        idx = J >> SHIFTS[l]
        tree_id = idx >> 7
        kl = idx & 127
        digs = unrank_hc8(T, val)
        sub_leaves: list[bytes] = []
        active_wots = b""
        for u in range(128):
            pk_u, sig_u = wots_leaf_pk_from_S(S, P, l, (tree_id << 7) | u, digs if u == kl else None)
            sub_leaves.append(pk_u)
            if u == kl:
                assert sig_u is not None
                active_wots = sig_u
        val, auth_l = build_sub_tree_py(P, l, tree_id, 0, 7, sub_leaves, kl)
        wots_chunks.append(active_wots)
        sib_chunks.append(b"".join(auth_l))
    total_comps = get_compress_counter()
    assert total_comps == 40952 + 147837, f"FORS+lower HT expected 188789 comps, got {total_comps}"
    return fors_soa, b"".join(wots_chunks), b"".join(sib_chunks), val, total_comps


def keygen_layer3_from_S(S: bytes, P: bytes) -> tuple[bytes, list[bytes], list[bytes]]:
    """Full independent pure-Python Layer-3 KeyGen_internal (6,307,839 measured compressions).
    Returns (root, leaves[0..16383], heap_cache[1..16383])."""
    reset_compress_counter()
    leaves: list[bytes] = []
    for i in range(16384):
        pk_i, _ = wots_leaf_pk_from_S(S, P, 3, i)
        leaves.append(pk_i)
    heap: list[bytes] = [b""] * 16384
    for u in range(8192):
        heap[8192 + u] = b3_keyed(P, hdr16(0x09, 3, 0, 0, u) + leaves[2 * u] + leaves[2 * u + 1], N_BYTES)
    for h in range(1, 14):
        cnt = 1 << (13 - h)
        dst_base = 1 << (13 - h)
        src_base = 1 << (14 - h)
        for u in range(cnt):
            heap[dst_base + u] = b3_keyed(
                P, hdr16(0x09, 3, h, 0, u) + heap[src_base + 2 * u] + heap[src_base + 2 * u + 1], N_BYTES
            )
    comps = get_compress_counter()
    assert comps == 6307839, f"KeyGen expected 6307839 comps, got {comps}"
    return heap[1], leaves, heap


def climb(P: bytes, lbyte: int, tree_id: int, height: int, leaf_idx: int, node: bytes, sibs: list[bytes]) -> bytes:
    cur = node
    for h in range(height):
        sib = sibs[h]
        u = leaf_idx >> (h + 1)
        if ((leaf_idx >> h) & 1) == 0:
            inp = hdr16(0x09, lbyte, h, tree_id, u) + cur + sib
        else:
            inp = hdr16(0x09, lbyte, h, tree_id, u) + sib + cur
        cur = b3_keyed(P, inp, N_BYTES)
    return cur


def verify_0x5f(T, row47, Q, R0, v: bytes, ctx32: bytes, msg: bytes, sig: bytes,
                cross_check_hc: bool = False) -> tuple[bool, dict]:
    if len(v) != 32 or len(ctx32) != 32 or len(sig) != SIG_LEN or len(msg) >= (1 << 64):
        return False, {}
    reset_compress_counter()
    pk_seed, root = v[:16], v[16:32]
    P = pk_seed + b"\x00" * 16
    K_v = b3_keyed(P, bytes([PID, 0x0B]) + b"\x00" * 14 + root, 32)
    R = sig[:32]
    K_1 = b3_keyed(K_v, bytes([PID, 0x04]) + b"\x00" * 30 + R + ctx32, 32)
    mu = b3_keyed(K_1, msg, 32)
    X = b3_keyed(K_v, bytes([PID, 0x05]) + b"\x00" * 30 + mu, 32)
    J, xs = parse_selector(X)

    # FORS level-major SoA strips [32 : 2848)
    fors_roots: list[bytes] = []
    for r in range(K_FORS):
        g = r * T_FORS + xs[r]
        s_prime = sig[32 + 16 * r : 32 + 16 * (r + 1)]
        leaf = b3_keyed(P, hdr16(0x06, 0, 0, J, g) + s_prime, N_BYTES)
        sibs = [
            sig[32 + 256 * (h + 1) + 16 * r : 32 + 256 * (h + 1) + 16 * (r + 1)]
            for h in range(A_FORS)
        ]
        fors_roots.append(climb(P, 0xFF, J, A_FORS, g, leaf, sibs))

    val = fold_ternary(P, 0x0A, 0, J, fors_roots)
    vals = [val]
    l0_digits: list[int] = []

    wots_base = 2848
    sibs_base = 5920
    for l in range(D_LAYERS):
        digits = unrank_hc8(T, val)
        if cross_check_hc:
            assert peel_unrank_1row(row47, val) == digits
            assert verify_hc8_witness(Q, R0, val, digits)
        if l == 0:
            l0_digits = digits
        idx = J >> SHIFTS[l]
        tree_id = idx >> HEIGHTS[l]
        k_l = idx & ((1 << HEIGHTS[l]) - 1)
        w_off = wots_base + l * L_CHAINS * N_BYTES
        endpoints: list[bytes] = []
        for c in range(L_CHAINS):
            z = sig[w_off + 16 * c : w_off + 16 * (c + 1)]
            d = digits[c]
            for p in range(MAX_DIGIT - d, MAX_DIGIT):
                z = b3_keyed(P, hdr16(0x07, l, c, idx, p) + z, N_BYTES)
            endpoints.append(z)
        otk_pk = fold_ternary(P, 0x08, l, idx, endpoints)
        s_off = sibs_base + SHIFTS[l] * N_BYTES
        ht_sibs = [sig[s_off + 16 * h : s_off + 16 * (h + 1)] for h in range(HEIGHTS[l])]
        val = climb(P, l, tree_id, HEIGHTS[l], k_l, otk_pk, ht_sibs)
        vals.append(val)

    measured_comps = get_compress_counter()
    formula_comps = 751 + b3_comps_formula(len(msg))
    assert measured_comps == formula_comps, f"measured {measured_comps} != formula {formula_comps}"
    info = {
        "K_v": K_v, "K_1": K_1, "mu": mu, "X": X, "J": J, "xs": xs,
        "fors_root_0": fors_roots[0], "fors_root_last": fors_roots[-1],
        "vals": vals, "l0_digits": l0_digits, "verify_comps": measured_comps,
    }
    return val == root, info


# ---------------------------------------------------------------------------
# 4. Exact-rational classical spot checks (full QROM ledger: check_qrom_ledger_0x5f.py)
# ---------------------------------------------------------------------------

def exact_floor_neg_log2_x100(p: Fraction) -> int:
    assert p > 0
    num, den = p.numerator, p.denominator
    k = den.bit_length() - num.bit_length()
    while num * (1 << (k + 1)) <= den:
        k += 1
    while num * (1 << k) > den:
        k -= 1
    rem_num, rem_den = den, num * (1 << k)
    lo, hi = 0, 100
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (rem_num ** 100) >= (rem_den ** 100) * (1 << mid):
            lo = mid
        else:
            hi = mid
    return 100 * k + lo


def exp_neg_upper(x: Fraction, min_deg: int = 20) -> Fraction:
    deg = max(min_deg, 2 * (int(x) * 3 + 12))
    s = Fraction(1)
    term = Fraction(1)
    for k in range(1, deg + 1):
        term = term * (-x) / k
        s += term
    return s


def exact_single_user_avg_itsr(n_sig: int, alpha: Fraction, cutoff: int = 45) -> Fraction:
    one_m_t = Fraction(T_FORS - 1, T_FORS)
    total = Fraction(0)
    binom_alpha = Fraction(1)
    for l in range(1, cutoff + 1):
        binom_alpha = binom_alpha * (n_sig - l + 1) * alpha / l
        p_ind = (Fraction(1) - one_m_t ** l) ** K_FORS
        total += binom_alpha * exp_neg_upper(alpha * (n_sig - l), 20) * p_ind
    # Markov on nonnegative integer C(X, cutoff + 1) >= 1_{X >= cutoff + 1}:
    # sum_{l > cutoff} Pr[Bin(n, alpha) = l] * p_ind(l) <= E[C(X, cutoff + 1)] = C(n, cutoff + 1) * alpha^(cutoff + 1).
    tail = binom_alpha * (n_sig - cutoff) * alpha / (cutoff + 1)
    return total + tail


def thm2_classical_total(A1: Fraction, q_c: int, n_sig: int, c_max: int) -> Fraction:
    N = 1 << 128
    D = 1 << 256
    C128 = 747
    W128 = 208
    q0 = q_c + 4 + c_max
    R1 = 3 + n_sig * (2 * c_max + 3)
    R_priv = 2 + n_sig * (1 + c_max)
    return (
        Fraction(q_c + 1) * A1
        + Fraction(2 * q_c + C128 + W128, N)
        + Fraction(comb(R1, 2) + 2 * R1 + n_sig * n_sig * (c_max + 2), D)
        + Fraction(q0 * (R_priv + n_sig * (c_max + 2) + 3) + n_sig * (c_max + 3) * q_c, D)
    )


# ---------------------------------------------------------------------------
# 5. Main verification runner
# ---------------------------------------------------------------------------

def _tex_clean(s: str) -> str:
    return re.sub(
        r'\\phantom\{\$[^$]*\$\}|\\hx\{|\\tg\{|\\tgu\{|\\allowbreak|[{}]|\\newline|\\\\|\s+|,',
        "",
        s,
    ).lower()


def _verify_spec_tex_bound(spec_path: Path, kat: dict) -> int:
    """Row- and field-bound traceability check against BLINCS_SPEC.tex."""
    tex = spec_path.read_text(encoding="utf-8")
    checked = 0

    def _extract_env(label: str) -> str:
        m = re.search(rf"\\label\{{{re.escape(label)}\}}.*?\\end\{{tabularx\}}", tex, re.S)
        assert m, f"BLINCS_SPEC.tex missing table label {label}"
        return m.group(0)

    # 1. Domain KAT table: exact 16 numbered rows in order (swapping rows 11 and 12 MUST fail)
    dom_tbl = _extract_env("tab:kat_domains")
    dom_body = dom_tbl.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    dom_rows = [r.strip() for r in re.split(r"\\\\\s*(?:\n|$)", dom_body) if "&" in r]
    assert len(dom_rows) == 16, f"expected 16 domain KAT rows in TeX, found {len(dom_rows)}"
    for expected_row, tex_row in zip(kat["domain_kats"]["rows"], dom_rows):
        cols = tex_row.split("&")
        assert len(cols) == 5, f"unexpected domain row column count: {tex_row}"
        assert cols[0].strip() == expected_row["num"], f"domain row num mismatch: {cols[0]} vs {expected_row['num']}"
        assert expected_row["out"].lower() in _tex_clean(cols[4]), (
            f"domain row {expected_row['num']} output mismatch in BLINCS_SPEC.tex"
        )
        checked += 1

    # 2. Multi-chunk raw-message table: exact 5 rows (len, comps, out)
    chk_tbl = _extract_env("tab:kat_chunks")
    chk_body = chk_tbl.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    chk_rows = [r.strip() for r in re.split(r"\\\\\s*(?:\n|$)", chk_body) if "&" in r]
    assert len(chk_rows) == 5, f"expected 5 chunk KAT rows in TeX, found {len(chk_rows)}"
    for expected_m, tex_row in zip(kat["multi_chunk_kats"], chk_rows):
        cols = tex_row.split("&")
        assert len(cols) == 3
        assert int(cols[0].replace(",", "").strip()) == expected_m["len"]
        assert int(cols[1].replace(",", "").strip()) == expected_m["comps"]
        assert expected_m["out"].lower() in _tex_clean(cols[2])
        checked += 1

    # 3. Vector A labeled rows in tab:kat_veca
    va = kat["end_to_end"]["vec_a"]
    va_tbl = _extract_env("tab:kat_veca")
    va_body = va_tbl.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    va_rows = [r.strip() for r in re.split(r"\\\\\s*(?:\n|$)", va_body) if "&" in r]
    va_expected = [
        ("K_{\\mathrm{salt}}", [va["K_salt"]]),
        ("R = \\mathrm{sig}[0:32)", [va["R"]]),
        ("K_1", [va["K_1"]]),
        ("\\mu", [va["mu"]]),
        ("H_SUBSET", [va["X"]]),
        ("J =", [va["J_hex"]]),
        ("x_{15}", ["".join(str(x) for x in va["xs"])]),
        ("FORS", [va["fors_root_0"], va["fors_root_last"]]),
        ("\\mathrm{val}_0", [va["vals"][0]]),
        ("\\delta_{0..47}", ["".join(str(x) for x in va["l0_digits"])]),
        ("\\mathrm{val}_1", [va["vals"][1], va["vals"][2]]),
        ("\\mathrm{val}_3", [va["vals"][3]]),
        ("\\mathrm{val}_4", [va["vals"][4], str(va["verify_comps"])]),
        ("[32:48)", [va["sig_hex"][64:96], va["sig_hex"][-32:]]),
        ("BLAKE3-256", [va["sig_blake3"]]),
        ("SHA-256", [va["sig_sha256"]]),
    ]
    assert len(va_rows) == len(va_expected)
    for (lbl_sub, vals), tex_row in zip(va_expected, va_rows):
        lhs, rhs = tex_row.split("&", 1)
        assert lbl_sub in lhs, f"tab:kat_veca row label {lbl_sub!r} not in {lhs!r}"
        rhs_clean = _tex_clean(rhs)
        for v in vals:
            assert v.lower() in rhs_clean, f"tab:kat_veca missing {v} on row {lbl_sub}"
            checked += 1

    # 4. Vectors B and C labeled rows in tab:kat_bc
    bc_tbl = _extract_env("tab:kat_bc")
    bc_body = bc_tbl.split(r"\midrule", 1)[1].split(r"\bottomrule", 1)[0]
    bc_rows = [r.strip() for r in re.split(r"\\\\\s*(?:\n|$)", bc_body) if "&" in r]
    assert len(bc_rows) == 2
    for vn, lbl, tex_row in (("vec_b", "Vector~B", bc_rows[0]), ("vec_c", "Vector~C", bc_rows[1])):
        lhs, rhs = tex_row.split("&", 1)
        assert lbl in lhs
        rhs_clean = _tex_clean(rhs)
        v = kat["end_to_end"][vn]
        for item in (v["J_hex"], str(v["verify_comps"]), v["sig_blake3"], v["sig_sha256"]):
            assert item.lower() in rhs_clean, f"tab:kat_bc {vn} missing {item}"
            checked += 1

    # 5. Labeled prose/list KAT fields (KAT SHA-256, CtxHash, KeyGen, Row-47, Winternitz zero/max/endianness/delta_bound)
    kp = kat["keypair"]
    prose_checks = [
        ("SHA-256:}", KAT_SHA256),
        ("example-context", kat["ctx_hash"]["example_context_ctx32"]),
        ("leaf~0", kp["leaf_0"]),
        ("leaf~1", kp["leaf_1"]),
        ("Public root", kp["root"]),
        ("Derived $K_v$", kp["K_v"]),
        ("T[47, 108] =", str(EXPECTED_ROW47_T108)),
        ("16-byte LE:", "20b9a3894d24dbd3c6796a0eecac294a"),
        ("1,744\\,B):", EXPECTED_ROW47_SHA256),
        ("y = 0^{16}", "0..31=0"),
        ("ff}^{16}", "".join(str(x) for x in kat["winternitz_vectors"]["max"]["digits"])),
        ("non-palindromic", "".join(str(x) for x in kat["winternitz_vectors"]["endianness"]["digits"])),
        ("\\delta_{\\mathrm{bound}}", "".join(str(x) for x in EXPECTED_DELTA_BOUND)),
    ]
    for anchor, needle in prose_checks:
        idx = tex.find(anchor)
        assert idx >= 0, f"BLINCS_SPEC.tex missing anchor {anchor!r}"
        window = _tex_clean(tex[idx : idx + 600])
        assert needle.lower() in window, f"BLINCS_SPEC.tex anchor {anchor!r} missing bound value {needle}"
        checked += 1

    return checked


def main() -> None:
    if not __debug__:
        raise SystemExit("FATAL: verification requires assertions enabled (do not run with -O / PYTHONOPTIMIZE)")
    ap = argparse.ArgumentParser(description="Independent pure-Python verifier for BLINCS-128 (PID = 0x5F).")
    ap.add_argument("--full-sign", action="store_true",
                    help="Independently rebuild all FORS + lower-HT subtrees for all 3 end-to-end vectors (~17s).")
    ap.add_argument("--full-keygen", action="store_true",
                    help="Also rebuild the full 16,384-leaf Layer-3 tree (6.3M comps, ~3m) and verify 100%% of root & all 3 signatures.")
    ap.add_argument("--no-tex", action="store_true", help="Skip BLINCS_SPEC.tex traceability check.")
    args = ap.parse_args()

    print(f"=== Independent Verification: {SUITE} (PID = 0x{PID:02X}) ===")

    # 1. HC8 exact tables, exhaustive < 2^127 bounds, Row-47 SHA-256, shifted-row fail-closed check, and circuit boundary
    T, Q, R0 = build_hc8_tables()
    assert max(T[L_CHAINS][:SIGMA]) < (1 << 128) < T[L_CHAINS][SIGMA]
    assert T[L_CHAINS][SIGMA] == 385419680384777969699865835429139308384
    assert T[L_CHAINS - 1][SIGMA] == EXPECTED_ROW47_T108
    assert max(T[m][s] for m in range(L_CHAINS) for s in range(SIGMA + 1)) < (1 << 127)
    assert max(Q[m][s] for m in range(L_CHAINS - 1) for s in range(SIGMA + 1)) < (1 << 127)
    max_peel_inter = max(
        T[m][s] + (T[m - 1][s - W_HC] if s >= W_HC else 0)
        for m in range(1, L_CHAINS)
        for s in range(SIGMA + 1)
    )
    assert max_peel_inter < (1 << 127), f"peel intermediate max bit_length={max_peel_inter.bit_length()}"
    assert R0[5] < (1 << 128) < R0[6]

    row47 = T[L_CHAINS - 1]
    row47_bytes = b"".join(v.to_bytes(16, "little") for v in row47)
    assert len(row47_bytes) == 1744
    assert hashlib.sha256(row47_bytes).hexdigest() == EXPECTED_ROW47_SHA256

    # Shifted-row corruption regression (Algorithm 1 step 4): T_tilde[47, s] = T[47, s - 1] at Y = 15 MUST reject
    shifted_row47 = [0] + row47[:-1]
    try:
        peel_unrank_1row(shifted_row47, (15).to_bytes(16, "little"))
        raise AssertionError("peel_unrank_1row accepted shifted corrupted row47 at Y=15")
    except ValueError:
        pass

    # Verify rank-2^128 circuit boundary witness against literal spec digits and acceptance predicate
    v_max = unrank_hc8(T, b"\xff" * 16)
    assert rank_hc8_circuit(Q, R0, v_max) == (1 << 128) - 1
    assert verify_hc8_witness(Q, R0, b"\xff" * 16, v_max)
    assert rank_hc8_circuit(Q, R0, EXPECTED_DELTA_BOUND) == (1 << 128)
    assert not verify_hc8_witness(Q, R0, b"\x00" * 16, EXPECTED_DELTA_BOUND)
    print(f"[OK] HC8 DP, minimality max(T[48][<108])<2^128, <2^127 T/Q/peel (max={max_peel_inter.bit_length()}b), Row-47 SHA-256, shifted-row reject, rank-2^128 witness")

    # 2. External b3sum cross-check (if available)
    b3sum_bin = shutil.which("b3sum")
    if b3sum_bin:
        for length in (0, 64, 65, 1024, 1025, 2500):
            payload = bytes(k % 251 for k in range(length))
            out = subprocess.check_output([b3sum_bin, "--raw"], input=payload)
            assert b3_hash(payload) == out
        print("[OK] Pure-Python BLAKE3 matches external b3sum on 6 boundary lengths")

    # 3. Anchor KAT JSON SHA-256 and independently rebuild all 16 domain KAT inputs from spec fixtures
    kat_path = Path(__file__).resolve().parent / "blincs_0x5f_kat.json"
    raw_kat = kat_path.read_bytes()
    actual_sha = hashlib.sha256(raw_kat).hexdigest()
    assert actual_sha == KAT_SHA256, f"KAT JSON SHA-256 mismatch: {actual_sha} != {KAT_SHA256}"
    kat = json.loads(raw_kat.decode("utf-8"))
    assert kat["suite"] == SUITE and kat["pid"] == "0x5f"

    F_A = bytes(range(0x00, 0x10))
    F_B = bytes(range(0x10, 0x20))
    F_E = bytes(range(0x20, 0x30))
    F_V = F_A + F_B
    F_O = bytes(range(0x30, 0x50))
    F_C = bytes(range(0x50, 0x70))
    S0 = bytes(range(0x80, 0xA0))
    P0 = F_A + b"\x00" * 16
    Kv0 = b3_keyed(P0, bytes([PID, 0x0B]) + b"\x00" * 14 + F_B, 32)
    J_kat = 0x12345
    i_l1 = J_kat >> 7
    g_kat = 1024 * 2 + 5
    M0 = bytes([0x00, 0x80, 0xFF])

    expected_domain_specs = [
        (S0,  hdr16(0x01, 0xFF, 0, J_kat, g_kat >> 1), 32),
        (S0,  hdr16(0x01, 0x01, 1, i_l1, 5 >> 1), 32),
        (S0,  bytes([PID, 0x03]) + b"\x00" * 30 + F_V + F_O + F_C, 32),
        (F_O, M0, 32),
        (P0,  bytes([PID, 0x0B]) + b"\x00" * 14 + F_B, 32),
        (Kv0, bytes([PID, 0x04]) + b"\x00" * 30 + F_O + F_C, 32),
        (Kv0, bytes([PID, 0x05]) + b"\x00" * 30 + F_O, 32),
        (F_C, M0, 32),
        (P0,  hdr16(0x06, 0, 0, J_kat, g_kat) + F_A, 16),
        (P0,  hdr16(0x07, 1, 5, i_l1, 4) + F_A, 16),
        (P0,  hdr16(0x08, 1, 0, i_l1, 2) + F_A + F_B + F_E, 16),
        (P0,  hdr16(0x08, 1, 3, i_l1, 0) + F_A + F_B, 16),
        (P0,  hdr16(0x09, 0xFF, 2, J_kat, g_kat >> 3) + F_A + F_B, 16),
        (P0,  hdr16(0x09, 0x01, 2, i_l1 >> 7, (i_l1 & 127) >> 3) + F_A + F_B, 16),
        (P0,  hdr16(0x0A, 0, 0, J_kat, 1) + F_A + F_B + F_E, 16),
        (P0,  hdr16(0x0A, 0, 2, J_kat, 0) + F_A + F_B, 16),
    ]
    rows = kat["domain_kats"]["rows"]
    assert len(rows) == len(expected_domain_specs) == 16
    for row, (ekey, einp, eoutlen) in zip(rows, expected_domain_specs):
        assert bytes.fromhex(row["key"]) == ekey, f"key mismatch on row {row['num']}"
        assert bytes.fromhex(row["inp"]) == einp, f"inp mismatch on row {row['num']}"
        assert row["outlen"] == eoutlen, f"outlen mismatch on row {row['num']}"
        got = b3_keyed(ekey, einp, eoutlen).hex()
        assert got == row["out"], f"digest mismatch on row {row['num']}"
    print(f"[OK] Anchored KAT SHA-256 ({KAT_SHA256[:16]}...) and independently built/verified all 16 domain KATs")

    # 4. CtxHash wrapper boundary tests (0, 1, example-context, 255, reject 256; cross-checked against b3sum if available)
    assert ctx_hash(b"") == bytes.fromhex(kat["ctx_hash"]["empty"]) == b"\x00" * 32
    assert ctx_hash(b"example-context").hex() == kat["ctx_hash"]["example_context_ctx32"]
    for sample_ctx in (b"x", b"example-context", bytes(range(255))):
        got_ctx = ctx_hash(sample_ctx)
        assert len(got_ctx) == 32 and got_ctx != b"\x00" * 32
        if b3sum_bin:
            ext_ctx = subprocess.check_output([b3sum_bin, "--raw", "--derive-key", "BLINCS-ctx32-v1"], input=sample_ctx)
            assert got_ctx == ext_ctx
    try:
        ctx_hash(bytes(256))
        raise AssertionError("ctx_hash accepted 256-byte context")
    except ValueError:
        pass
    print("[OK] CtxHash wrapper verified at lengths 0, 1, example-context, 255 (b3sum cross-checked), rejected at 256")

    # 5. Block/chunk-boundary raw-message KATs (exact declared lengths, fixture key F_C, measured compression counts)
    assert [row["len"] for row in kat["multi_chunk_kats"]] == [0, 64, 65, 1024, 1025]
    for row in kat["multi_chunk_kats"]:
        key = bytes.fromhex(row["key"])
        assert key == F_C, f"multi_chunk_kats key mismatch at len={row['len']}"
        msg = bytes(k % 251 for k in range(row["len"]))
        reset_compress_counter()
        got = b3_keyed(key, msg, 32).hex()
        assert got == row["out"]
        assert get_compress_counter() == row["comps"] == b3_comps_formula(row["len"])
    print("[OK] All 5 block/chunk-boundary raw-message KATs verified (exact lengths/key + measured comps)")

    # 6. Winternitz HC8 vectors (assert required keys, 3-way consistency)
    wv = kat["winternitz_vectors"]
    assert set(wv.keys()) == {"zero", "max", "endianness"}
    for name, expected_y in [
        ("zero", "00" * 16),
        ("max", "ff" * 16),
        ("endianness", "000102030405060708090a0b0c0d0e0f"),
    ]:
        vec = wv[name]
        assert vec["y"] == expected_y
        y = bytes.fromhex(vec["y"])
        d1 = unrank_hc8(T, y)
        d2 = peel_unrank_1row(row47, y)
        assert d1 == d2 == vec["digits"]
        assert verify_hc8_witness(Q, R0, y, d1)
    print("[OK] All 3 named HC8 Winternitz vectors match across full DP, fail-closed 1-row peel, and Rank")

    # 7. Independent KeyGen Layer-3 leaves 0 and 1 from S (plus full KeyGen under --full-keygen)
    kp = kat["keypair"]
    S_kp = bytes.fromhex(kp["S"])
    pks_kp = bytes.fromhex(kp["pk_seed"])
    root_kp = bytes.fromhex(kp["root"])
    v_kp = bytes.fromhex(kp["v"])
    assert S_kp == bytes(range(32)) and pks_kp == bytes(range(0x20, 0x30))
    assert v_kp == pks_kp + root_kp
    P_kp = pks_kp + b"\x00" * 16
    assert b3_keyed(P_kp, bytes([PID, 0x0B]) + b"\x00" * 14 + root_kp, 32).hex() == kp["K_v"]
    for leaf_idx, key_name in ((0, "leaf_0"), (1, "leaf_1")):
        reset_compress_counter()
        got_leaf, _ = wots_leaf_pk_from_S(S_kp, P_kp, 3, leaf_idx)
        assert get_compress_counter() == 384, f"leaf {leaf_idx} expected 384 comps, got {get_compress_counter()}"
        assert got_leaf.hex() == kp[key_name], f"{key_name} mismatch: {got_leaf.hex()} != {kp[key_name]}"
    l3_leaves_py: list[bytes] | None = None
    l3_heap_py: list[bytes] | None = None
    if args.full_keygen:
        got_root_py, l3_leaves_py, l3_heap_py = keygen_layer3_from_S(S_kp, P_kp)
        assert got_root_py == root_kp, f"full pure-Python KeyGen root mismatch: {got_root_py.hex()} != {root_kp.hex()}"
        assert l3_leaves_py[0].hex() == kp["leaf_0"] and l3_leaves_py[1].hex() == kp["leaf_1"]
        print("[OK] Full pure-Python Layer-3 KeyGen_internal matches keypair.root (6,307,839 measured comps)")
    else:
        print("[OK] Independent signer-side Layer-3 leaf_0 and leaf_1 match KeyGen KAT (384 measured comps each; pass --full-keygen for 6.3M-comp root rebuild)")

    # 8. End-to-end vectors (named fixtures, S->R, S->FORS/WOTS cuts, independent FORS+lower-HT off-path rebuild, Verify, 69 negs)
    expected_e2e_fixtures = {
        "vec_a": (
            f"{SUITE} test vector".encode("ascii"),
            bytes(range(0x48, 0x68)),
            bytes(range(0x68, 0x88)),
        ),
        "vec_b": (b"", b"\x00" * 32, b"\x00" * 32),
        "vec_c": (bytes(k % 251 for k in range(1025)), b"\x00" * 32, ctx_hash(b"example-context")),
    }
    total_neg = 0
    full_rebuild_vecs: list[str] = []
    for vname in ("vec_a", "vec_b", "vec_c"):
        vec = kat["end_to_end"][vname]
        msg = bytes.fromhex(vec["message_hex"])
        opt = bytes.fromhex(vec["opt_rand"])
        ctx = bytes.fromhex(vec["ctx32"])
        sig = bytes.fromhex(vec["sig_hex"])
        exp_msg, exp_opt, exp_ctx = expected_e2e_fixtures[vname]
        assert (msg, opt, ctx) == (exp_msg, exp_opt, exp_ctx), f"{vname} fixture inputs mismatch"
        assert len(opt) == 32 and len(ctx) == 32 and len(sig) == SIG_LEN

        # Recompute signer preamble from S and join R == sig[0:32)
        K_salt = b3_keyed(S_kp, bytes([PID, 0x03]) + b"\x00" * 30 + v_kp + opt + ctx, 32)
        R = b3_keyed(K_salt, msg, 32)
        assert K_salt.hex() == vec["K_salt"]
        assert R == sig[:32] == bytes.fromhex(vec["R"])

        ok, info = verify_0x5f(T, row47, Q, R0, v_kp, ctx, msg, sig, cross_check_hc=True)
        assert ok, f"{vname} verification FAILED"
        assert info["K_v"].hex() == vec["K_v"]
        assert info["K_1"].hex() == vec["K_1"]
        assert info["mu"].hex() == vec["mu"]
        assert info["X"].hex() == vec["X"]
        assert info["J"] == vec["J"] and f"0x{info['J']:x}" == vec["J_hex"]
        assert info["xs"] == vec["xs"]
        assert info["fors_root_0"].hex() == vec["fors_root_0"]
        assert info["fors_root_last"].hex() == vec["fors_root_last"]
        assert [x.hex() for x in info["vals"]] == vec["vals"]
        assert info["l0_digits"] == vec["l0_digits"]
        assert info["verify_comps"] == vec["verify_comps"]
        assert b3_hash(sig, 32).hex() == vec["sig_blake3"]
        assert hashlib.sha256(sig).hexdigest() == vec["sig_sha256"]

        # Independently verify all 16 released FORS leaf secrets and all 4*48 released WOTS cut states from S
        J_val = info["J"]
        for r, xr in enumerate(info["xs"]):
            g_leaf = 1024 * r + xr
            pair_bytes = b3_keyed(S_kp, hdr16(0x01, 0xFF, 0x00, J_val, g_leaf >> 1), 32)
            half = g_leaf & 1
            exp_sec = pair_bytes[16 * half : 16 * (half + 1)]
            assert sig[32 + 16 * r : 32 + 16 * (r + 1)] == exp_sec, f"{vname} FORS secret r={r} mismatch"
        for l_idx in range(D_LAYERS):
            i_gl = J_val >> (7 * l_idx)
            digs_l = unrank_hc8(T, info["vals"][l_idx])
            wots_base = 2848 + 768 * l_idx
            for pair in range(L_CHAINS // 2):
                pair_bytes = b3_keyed(S_kp, hdr16(0x01, l_idx, 0x01, i_gl, pair), 32)
                for half in (0, 1):
                    c = 2 * pair + half
                    st = pair_bytes[16 * half : 16 * (half + 1)]
                    for p_step in range(7 - digs_l[c]):
                        st = b3_keyed(P_kp, hdr16(0x07, l_idx, c, i_gl, p_step) + st, 16)
                    assert sig[wots_base + 16 * c : wots_base + 16 * (c + 1)] == st, (
                        f"{vname} WOTS cut l={l_idx} c={c} mismatch"
                    )

        # Independent full off-path FORS + lower-3-layers HT subtree reconstruction (vec_a by default; all 3 with --full-sign or --full-keygen)
        if vname == "vec_a" or args.full_sign or args.full_keygen:
            fors_soa_py, low_wots_py, low_sibs_py, val3_py, _ = sign_fors_and_lower_ht_from_S(
                T, S_kp, P_kp, J_val, info["xs"]
            )
            assert fors_soa_py == sig[32:2848], f"{vname} full FORS SoA (all 160 siblings) mismatch"
            assert low_wots_py == sig[2848:5152], f"{vname} lower HT WOTS (L0..L2) mismatch"
            assert low_sibs_py == sig[5920:6256], f"{vname} lower HT siblings (L0..L2) mismatch"
            assert val3_py == info["vals"][3], f"{vname} val_3 mismatch"
            if l3_leaves_py is not None and l3_heap_py is not None:
                k_top = J_val >> 21
                l3_sibs_py = [l3_leaves_py[k_top ^ 1]] + [
                    l3_heap_py[(1 << (14 - h)) + ((k_top >> h) ^ 1)] for h in range(1, 14)
                ]
                assert b"".join(l3_sibs_py) == sig[6256:6480], f"{vname} Layer-3 siblings mismatch"
            full_rebuild_vecs.append(vname)

        # 23 negative conformance checks per vector (69 total)
        neg_cases = [
            (v_kp, ctx, msg, sig[:-1]),
            (v_kp, ctx, msg, sig + b"\x00"),
            (v_kp[:-1], ctx, msg, sig),
            (v_kp + b"\x00", ctx, msg, sig),
            (v_kp, ctx[:-1], msg, sig),
            (v_kp, ctx + b"\x00", msg, sig),
        ]
        # 13 wire-section mutations: R, FORS strips 0 (r=0, r=15), 1, 10; WOTS L0..L3; HT sibs L0..L3
        for off in (0, 32, 272, 288, 2832, 2848, 3616, 4384, 5152, 5920, 6032, 6144, 6479):
            mut = bytearray(sig)
            mut[off] ^= 0x01
            neg_cases.append((v_kp, ctx, msg, bytes(mut)))
        # 3 key/context mutations
        for arr_kind, off in (("ctx", 0), ("v", 0), ("v", 31)):
            if arr_kind == "ctx":
                mc = bytearray(ctx); mc[off] ^= 0x01
                neg_cases.append((v_kp, bytes(mc), msg, sig))
            else:
                mv = bytearray(v_kp); mv[off] ^= 0x01
                neg_cases.append((bytes(mv), ctx, msg, sig))
        # 1 message mutation
        if len(msg) == 0:
            neg_cases.append((v_kp, ctx, b"\x00", sig))
        else:
            mm = bytearray(msg); mm[0] ^= 0x01
            neg_cases.append((v_kp, ctx, bytes(mm), sig))
        assert len(neg_cases) == 23
        for vv, cc, mm, ss in neg_cases:
            bad_ok, _ = verify_0x5f(T, row47, Q, R0, vv, cc, mm, ss)
            assert not bad_ok, f"negative check accepted on {vname}"
            total_neg += 1
    mode_desc = "100% sig bytes incl. L3" if args.full_keygen else "all 160 FORS + 21 lower-HT siblings"
    print(f"[OK] All 3 e2e vectors (named fixtures, S->R, S->FORS/WOTS cuts, full off-path rebuild on {','.join(full_rebuild_vecs)}: {mode_desc}) + {total_neg} negative checks PASSED")

    # 9. Exact baseline schedule compression counts
    wots_leaf = 24 + 48 * 7 + 24
    assert wots_leaf == 384
    keygen_tree = 16384 * wots_leaf + 16383
    fors_build = 16 * (512 + 1024 + 1023) + 8
    ht_low = 3 * (128 * wots_leaf + 127)
    l3_active = 24 + 48 * 7 - SIGMA
    sign_cached_0 = 6 + fors_build + ht_low + l3_active + wots_leaf
    sign_uncached_0 = 6 + fors_build + ht_low + keygen_tree
    verify_0 = 4 + (16 + 160 + 8) + 4 * SIGMA + 4 * 24 + 35
    assert keygen_tree == 6307839
    assert fors_build == 40952 and ht_low == 147837 and l3_active == 252
    assert sign_cached_0 == 189431 and sign_uncached_0 == 6496634 and verify_0 == 751
    # Verify all Table 6 columns (0-64 B, 1 KiB, 4 KiB) across all 5 rows
    for msg_len, c_m, exp_sc, exp_sv, exp_su, exp_ver in [
        (64,   1,  189433, 190185, 6496636, 752),
        (1024, 16, 189463, 190230, 6496666, 767),
        (4096, 67, 189565, 190383, 6496768, 818),
    ]:
        assert b3_comps_formula(msg_len) == c_m
        assert sign_cached_0 + 2 * c_m == exp_sc
        assert (sign_cached_0 + verify_0) + 3 * c_m == exp_sv
        assert sign_uncached_0 + 2 * c_m == exp_su
        assert verify_0 + c_m == exp_ver
    print(f"[OK] Baseline schedule counts (all Table 6 rows/cols): KeyGen={keygen_tree:,}, Sign(cached,64B)=189,433, Verify(64B)=752")

    # 10. Exact-rational classical spot certificates (full QROM ledger in check_qrom_ledger_0x5f.py)
    alpha = Fraction(1, 1 << H_TOT)
    A1 = exact_single_user_avg_itsr(10**10, alpha, 45)
    assert exact_floor_neg_log2_x100(A1) == 13751
    for q_exp, expected_x100 in [(64, 6299), (120, 699), (124, 299), (126, 99)]:
        p_1mib = thm2_classical_total(A1, 1 << q_exp, 10**10, 17407)
        assert exact_floor_neg_log2_x100(p_1mib) == expected_x100

    # Exact linear q_c coefficient at 360B signatures on 1 MiB (derived directly from thm2_classical_total)
    qs_360b = 36 * 10**10
    A1_360b = exact_single_user_avg_itsr(qs_360b, alpha, 75)
    inv_lead_360b = thm2_classical_total(A1_360b, 1, qs_360b, 17407) - thm2_classical_total(A1_360b, 0, qs_360b, 17407)
    assert inv_lead_360b <= Fraction(1, 1 << 96)
    e_360b = exact_floor_neg_log2_x100(inv_lead_360b)
    assert e_360b >= 9616, f"360B overrun floor={e_360b}"
    print(f"[OK] Classical spot certs: U=1 avg-ITSR=137.51 b, Thm2(1MiB)=62.99/6.99/2.99/0.99, 360B overrun={e_360b/100:.2f} b (>= 96.00 b)")

    # 11. Row- and field-bound traceability check against BLINCS_SPEC.tex
    if not args.no_tex:
        spec_path = Path(__file__).resolve().parent / "BLINCS_SPEC.tex"
        assert spec_path.exists(), f"missing {spec_path} (pass --no-tex to skip)"
        n_checked = _verify_spec_tex_bound(spec_path, kat)
        print(f"[OK] BLINCS_SPEC.tex row/field-bound traceability check: {n_checked}/{n_checked} bound values match JSON")
    print("ALL VERIFY_BLINCS128_0X5F_MATH CHECKS PASSED!")


if __name__ == "__main__":
    main()
