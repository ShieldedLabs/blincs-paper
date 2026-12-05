#!/usr/bin/env python3
"""Exact-rational & independent pure-Python conformance verifier for BLINCS-160 (PID = 0x5A):
  Suite: BLINCS-BLAKE3-q40-192-hc16-7-7-7-7-14 (n = 24 B = 192 b, w = 16, L = 52, S = 270, FORS 19 x 2^12).

Independently verifies (zero floating-point reliance in security bounds):
  1. Hypercube WOTS-HC16 constant-sum DP (|S_{52,16,270}| >= 2^192, strict global minimality across
     all S < 270, < 2^190 bound on every T[0..51][*], Q[1..50][*], and every unsigned add-before-subtract
     1-row peel intermediate, R_0[0..13] < 2^192 < R_0[14], exact 3-way equivalence of Full DP Unrank
     == M33 In-Place 1-Row Peel == SNARK R_0+Q Rank_Q, strict antichain property, and pinned SHA-256
     of the 6,504-byte row-51 peel table T[51, 0..270]).
  2. Self-contained pure-Python BLAKE3 (with dynamic compression counter) + BLINCS-160 verifier
     reconstructing all 14 domain KAT inputs from §6.1 byte fixtures, checking pinned JSON SHA-256,
     CtxHash, 5 block/chunk boundary KATs, pure-Python KeyGen leaf_0/leaf_1 + K_v, signer preambles
     from S, all 3 full 13,232-byte signatures (vec_a/vec_b/vec_c) with all printed transcript fields
     (xs, fors_root_0, fors_root_last, vals, l0_digits, sig[32:56] == K_J, BLAKE3-256 & SHA-256
     digests), 33 core + 18 interface negative checks (51 total), 3 Hypercube boundary/endianness
     vectors, and external `b3sum` cross-check (pass --require-b3sum to fail if `b3sum` is absent).
  3. Exact 51-call WOTS_OTK_NODE and 19-call H_COMMIT_NODE binary folds (both promoting at h in {2,3}),
     wire/cache sizes, and exact zero-variance compression counts (dynamically counted in Verify).
  4. Exact-rational & asserted FORS occupancy bounds B_{U,alpha}, Theorem 2 classical ledger (64 B,
     1 MiB, 1 GiB at q_c = 2^128, 2^144, 2^160), Theorem 5 sharp adaptive QROM ledger (Q = 2^64..2^80
     at c_max = 17,407 plus multi-user U = 2^40, s = 2^80, Q = 2^64), and exact forward-reachability
     (v_c <= max(a_c, b_c)) 2-signature HC16 post-reuse empirical check (2,000 random pairs + brute-force
     small-slice self-test).
"""

from fractions import Fraction
import hashlib
from itertools import product
import json
from math import comb, isqrt
import pathlib
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile

IV = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
]
MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
CHUNK_START = 1 << 0
CHUNK_END = 1 << 1
PARENT = 1 << 2
ROOT = 1 << 3
KEYED_HASH = 1 << 4
DERIVE_KEY_CONTEXT = 1 << 5
DERIVE_KEY_MATERIAL = 1 << 6
M32 = 0xFFFFFFFF

PID = 0x5A
NB = 24
W_HC = 16
L_HC = 52
S_FIX = 270
K_FORS = 19
A_FORS = 12
SIG_LEN = 13232

PINNED_JSON_SHA256 = "16083a90d99f11f676b91f349ae43276734aa835d4b93251c5660aefdb318f95"
PINNED_PEEL_SHA256 = "fb3b1372695352b6135c207f098f204913bd2fcf40b31a400c8c44ce8ff83654"
PINNED_T52_270 = 6_632_458_169_110_191_761_092_707_571_209_928_231_839_206_098_749_326_225_856
PINNED_T51_270 = 844_242_817_103_187_893_225_397_804_972_536_253_181_588_534_184_572_918_080
PINNED_T51_270_LE = "40997857d89ee4d3531d8f9a8c54882d1c8c7e86684e6e22"

_COMP_COUNTER = 0


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def _rotr(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & M32


def _g(s: list[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    s[a] = (s[a] + s[b] + mx) & M32
    s[d] = _rotr(s[d] ^ s[a], 16)
    s[c] = (s[c] + s[d]) & M32
    s[b] = _rotr(s[b] ^ s[c], 12)
    s[a] = (s[a] + s[b] + my) & M32
    s[d] = _rotr(s[d] ^ s[a], 8)
    s[c] = (s[c] + s[d]) & M32
    s[b] = _rotr(s[b] ^ s[c], 7)


def _compress(cv: list[int], block_words: list[int], counter: int, block_len: int, flags: int) -> list[int]:
    global _COMP_COUNTER
    _COMP_COUNTER += 1
    s = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        IV[0], IV[1], IV[2], IV[3], counter & M32, (counter >> 32) & M32, block_len, flags,
    ]
    m = list(block_words)
    for r in range(7):
        _g(s, 0, 4, 8, 12, m[0], m[1])
        _g(s, 1, 5, 9, 13, m[2], m[3])
        _g(s, 2, 6, 10, 14, m[4], m[5])
        _g(s, 3, 7, 11, 15, m[6], m[7])
        _g(s, 0, 5, 10, 15, m[8], m[9])
        _g(s, 1, 6, 11, 12, m[10], m[11])
        _g(s, 2, 7, 8, 13, m[12], m[13])
        _g(s, 3, 4, 9, 14, m[14], m[15])
        if r < 6:
            m = [m[i] for i in MSG_PERM]
    for i in range(8):
        s[i] ^= s[i + 8]
        s[i + 8] ^= cv[i]
    return s


def _words(b: bytes) -> list[int]:
    return list(struct.unpack("<16I", b + b"\x00" * (64 - len(b))))


def _blake3_core(key_words: list[int], data: bytes, base_flags: int, outlen: int = 32) -> bytes:
    n = len(data)
    if n == 0:
        out_cv, out_blk, out_cnt, out_len, out_flg = key_words, _words(b""), 0, 0, base_flags | CHUNK_START | CHUNK_END
    else:
        stack: list[list[int]] = []
        nchunks = (n + 1023) // 1024
        for ci in range(nchunks):
            chunk = data[ci * 1024 : (ci + 1) * 1024]
            cv = list(key_words)
            nblocks = (len(chunk) + 63) // 64
            for bi in range(nblocks):
                blk = chunk[bi * 64 : (bi + 1) * 64]
                fl = base_flags | (CHUNK_START if bi == 0 else 0) | (CHUNK_END if bi == nblocks - 1 else 0)
                if nchunks == 1 and bi == nblocks - 1:
                    out_cv, out_blk, out_cnt, out_len, out_flg = cv, _words(blk), 0, len(blk), fl
                else:
                    cv = _compress(cv, _words(blk), ci, len(blk), fl)[:8]
            if nchunks > 1:
                if ci < nchunks - 1:
                    total = ci + 1
                    while (total & 1) == 0:
                        left = stack.pop()
                        cv = _compress(key_words, left + cv, 0, 64, base_flags | PARENT)[:8]
                        total >>= 1
                    stack.append(cv)
                else:
                    while len(stack) > 1:
                        left = stack.pop()
                        cv = _compress(key_words, left + cv, 0, 64, base_flags | PARENT)[:8]
                    left = stack.pop()
                    out_cv, out_blk, out_cnt, out_len, out_flg = key_words, left + cv, 0, 64, base_flags | PARENT
    res = bytearray()
    oc = 0
    while len(res) < outlen:
        w = _compress(out_cv, out_blk, oc, out_len, out_flg | ROOT)
        res.extend(struct.pack("<16I", *w))
        oc += 1
    return bytes(res[:outlen])


def b3_hash(data: bytes, outlen: int = 32) -> bytes:
    return _blake3_core(IV, data, 0, outlen)


def b3_keyed(key32: bytes, data: bytes, outlen: int = 32) -> bytes:
    check(len(key32) == 32, "key must be 32 B")
    return _blake3_core(list(struct.unpack("<8I", key32)), data, KEYED_HASH, outlen)


def b3_derive_key(context_str: str, material: bytes, outlen: int = 32) -> bytes:
    ck = list(struct.unpack("<8I", _blake3_core(IV, context_str.encode("utf-8"), DERIVE_KEY_CONTEXT, 32)))
    return _blake3_core(ck, material, DERIVE_KEY_MATERIAL, outlen)


def ctx_hash(ctx: bytes) -> bytes:
    check(len(ctx) <= 255, "ctx > 255")
    return b"\x00" * 32 if len(ctx) == 0 else b3_derive_key("BLINCS-ctx32-v1", ctx, 32)


def b3_comps(mlen: int) -> int:
    if mlen == 0:
        return 1
    return (mlen + 63) // 64 + (mlen + 1023) // 1024 - 1


def build_hc_tables() -> tuple[list[list[int]], list[list[int]], list[int]]:
    T = [[0] * (S_FIX + 1) for _ in range(L_HC + 1)]
    T[0][0] = 1
    for c in range(1, L_HC + 1):
        acc = 0
        for s in range(S_FIX + 1):
            acc += T[c - 1][s]
            if s >= W_HC:
                acc -= T[c - 1][s - W_HC]
            T[c][s] = acc
    Q = [[0] * (S_FIX + 1) for _ in range(L_HC)]
    for m in range(L_HC):
        acc = 0
        for s in range(S_FIX + 1):
            acc += T[m][s]
            Q[m][s] = acc
    R0 = [sum(T[L_HC - 1][S_FIX - j] for j in range(d)) for d in range(W_HC + 1)]
    return T, Q, R0


T_HC, Q_HC, R0_HC = build_hc_tables()


def encode_hc16(y_int: int) -> list[int]:
    check(0 <= y_int < (1 << (8 * NB)), "y out of range")
    r, rem = y_int, S_FIX
    digs: list[int] = []
    for c in range(L_HC):
        m = L_HC - 1 - c
        for d in range(min(W_HC - 1, rem) + 1):
            cnt = T_HC[m][rem - d]
            if r < cnt:
                digs.append(d)
                rem -= d
                break
            r -= cnt
    check(rem == 0 and r == 0 and len(digs) == L_HC and sum(digs) == S_FIX, "Unrank postcondition")
    return digs


def encode_hc16_1row(y_int: int) -> list[int]:
    """Exact unsigned add-before-subtract 1-row M33 peel matching §3.2 verbatim."""
    row = list(T_HC[L_HC - 1])
    r, rem = y_int, S_FIX
    digs: list[int] = []
    for c in range(L_HC):
        m = L_HC - 1 - c
        for d in range(min(W_HC - 1, rem) + 1):
            cnt = row[rem - d]
            if r < cnt:
                digs.append(d)
                rem -= d
                break
            r -= cnt
        if m > 0:
            old_prev = 0
            for s in range(rem + 1):
                old_cur = row[s]
                tmp = old_cur + (row[s - W_HC] if s >= W_HC else 0)
                check(old_prev <= tmp < (1 << 190), f"peel intermediate overflow/underflow at m={m}, s={s}")
                row[s] = tmp - old_prev
                old_prev = old_cur
    return digs


def rank_hc16_circuit(digs: list[int]) -> int:
    """Exact SNARK/STARK Rank(v) circuit using R_0[0..13] and Q[1..50, 0..270] matching §3.2 verbatim."""
    check(len(digs) == L_HC and sum(digs) == S_FIX, "invalid witness length/sum")
    check(0 <= digs[0] <= 13 and all(0 <= d < W_HC for d in digs[1:]), "invalid witness digit range")
    rank = R0_HC[digs[0]]
    rem = S_FIX - digs[0]
    for c in range(1, L_HC - 1):
        m = L_HC - 1 - c
        diff = Q_HC[m][rem] - Q_HC[m][rem - digs[c]]
        check(0 <= diff < (1 << 190), "Q diff out of bounds")
        rank += diff
        rem -= digs[c]
    check(rem == digs[L_HC - 1], "tail sum mismatch")
    return rank


def hdr16(tag: int, a: int, b: int, i: int, u: int) -> bytes:
    return struct.pack("<BBBBQI", PID, tag, a, b, i, u)


def pack_le48(v: int) -> bytes:
    check(0 <= v < (1 << 48), "J out of 48-bit range")
    return v.to_bytes(6, "little")


def fold_binary(P: bytes, tag: int, layer: int, tree_id: int, leaves: list[bytes]) -> tuple[bytes, int]:
    cur = list(leaves)
    h, comps = 0, 0
    while len(cur) > 1:
        nxt = []
        for u in range(len(cur) // 2):
            nxt.append(b3_keyed(P, hdr16(tag, layer, h, tree_id, u) + cur[2 * u] + cur[2 * u + 1], NB))
            comps += 1
        if len(cur) & 1:
            nxt.append(cur[-1])
        cur = nxt
        h += 1
    return cur[0], comps


def climb_merkle(P: bytes, lbyte: int, tree_id: int, start_idx: int, height: int, leaf: bytes, auth: bytes) -> bytes:
    cur = leaf
    for h in range(height):
        sib = auth[h * NB : (h + 1) * NB]
        u = start_idx >> (h + 1)
        left, right = (cur, sib) if ((start_idx >> h) & 1) == 0 else (sib, cur)
        cur = b3_keyed(P, hdr16(0x09, lbyte, h, tree_id, u) + left + right, NB)
    return cur


def wots_pk_py(S: bytes, P: bytes, layer: int, idx: int) -> bytes:
    endpoints = []
    for pair in range(L_HC // 2):
        pair_out = b3_keyed(S, hdr16(0x01, layer, 1, idx, pair), 2 * NB)
        for half in range(2):
            c = 2 * pair + half
            z = pair_out[half * NB : (half + 1) * NB]
            for p in range(W_HC - 1):
                z = b3_keyed(P, hdr16(0x07, layer, c, idx, p) + z, NB)
            endpoints.append(z)
    pk, comps = fold_binary(P, 0x08, layer, idx, endpoints)
    check(comps == L_HC - 1, "WOTS_OTK_NODE count != L-1")
    return pk


def verify_blincs160(v48: bytes, ctx32: bytes, msg: bytes, sig: bytes, trace: dict | None = None) -> tuple[bool, int]:
    if len(v48) != 48 or len(ctx32) != 32 or len(sig) != SIG_LEN:
        return False, 0
    c_start = _COMP_COUNTER
    P = v48[:NB] + b"\x00" * (32 - NB)
    R = sig[:32]
    K_J = sig[32 : 32 + NB]
    K_v = b3_keyed(P, bytes([PID, 0x0B]) + b"\x00" * 14 + v48[NB:], 32)
    K_1 = b3_keyed(K_v, bytes([PID, 0x04]) + b"\x00" * 30 + R + ctx32, 32)
    mu = b3_keyed(K_1, msg, 32)
    J = struct.unpack("<Q", mu[:8])[0] & ((1 << 42) - 1)
    X = b3_keyed(K_v, bytes([PID, 0x05]) + pack_le48(J) + K_J + mu, 32)

    x_int = int.from_bytes(X, "little")
    xs = [(x_int >> (12 * r)) & 0xFFF for r in range(K_FORS)]
    commit_leaves = [K_J]
    off = 32 + NB
    for r in range(K_FORS):
        g = 4096 * r + xs[r]
        s_leaf = sig[off : off + NB]
        auth = sig[off + NB : off + 13 * NB]
        off += 13 * NB
        leaf = b3_keyed(P, hdr16(0x06, 0, 0, J, g) + s_leaf, NB)
        commit_leaves.append(climb_merkle(P, 0xFF, J, g, 12, leaf, auth))
    val, c_com = fold_binary(P, 0x0A, 0, J, commit_leaves)
    check(c_com == K_FORS, "H_COMMIT_NODE count != k")

    vals = [val.hex()]
    l0_digits: list[int] = []
    hs = [7, 7, 7, 7, 14]
    shifts = [0, 7, 14, 21, 28]
    chain_steps = 0
    for layer in range(5):
        idx = J >> shifts[layer]
        tree_id = idx >> hs[layer]
        kl = idx & ((1 << hs[layer]) - 1)
        digs = encode_hc16(int.from_bytes(val, "little"))
        if layer == 0:
            l0_digits = digs
        endpoints = []
        for c in range(L_HC):
            z = sig[off + c * NB : off + (c + 1) * NB]
            for p in range(15 - digs[c], 15):
                z = b3_keyed(P, hdr16(0x07, layer, c, idx, p) + z, NB)
                chain_steps += 1
            endpoints.append(z)
        off += L_HC * NB
        leaf, c_otk = fold_binary(P, 0x08, layer, idx, endpoints)
        check(c_otk == L_HC - 1, "WOTS_OTK_NODE count != L-1")
        auth = sig[off : off + hs[layer] * NB]
        off += hs[layer] * NB
        val = climb_merkle(P, layer, tree_id, kl, hs[layer], leaf, auth)
        vals.append(val.hex())
    check(off == SIG_LEN and chain_steps == 5 * S_FIX, "wire/step invariant")
    actual_comps = _COMP_COUNTER - c_start
    if trace is not None:
        trace.update({
            "K_v": K_v.hex(), "K_1": K_1.hex(), "mu": mu.hex(), "J": J, "X": X.hex(), "xs": xs,
            "fors_root_0": commit_leaves[1].hex(), "fors_root_last": commit_leaves[K_FORS].hex(),
            "vals": vals, "l0_digits": l0_digits,
        })
    return val == v48[NB:], actual_comps


def exact_floor_neg_log2_x100(p: Fraction) -> int:
    check(p > 0, "p must be positive")
    num, den = p.numerator, p.denominator
    k = den.bit_length() - num.bit_length()
    while num * (1 << (k + 1)) <= den:
        k += 1
    while k > 0 and num * (1 << k) > den:
        k -= 1
    rem_num, rem_den = den, num * (1 << k)
    lo, hi = 0, 100
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (rem_num ** 100) >= (rem_den ** 100) * (1 << mid):
            lo = mid
        else:
            hi = mid
    e = 100 * k + lo
    check((den ** 100) >= (num ** 100) * (1 << e), "lower certificate")
    check((den ** 100) < (num ** 100) * (1 << (e + 1)), "upper certificate")
    return e


def fmt_x100(e: int) -> str:
    return f"{e // 100}.{e % 100:02d}"


def exact_abel_fors_bound(h_bits: int, t: int, k: int, n_exp: int, U: int = 1, alpha_mult: Fraction = Fraction(1)) -> tuple[Fraction, int]:
    """Exact-rational evaluation of Abel summation:
      a_r = U * 2^{h_bits} * C(n, r) * alpha^r,   p(r) = (min(r, t)/t)^k,
      B_{U,alpha} = sum_{r=1}^{c} (p(r) - p(r-1)) * min(1, a_r) + (1 - p(c)) * a_{c+1}.
    """
    n = 1 << n_exp
    alpha = alpha_mult * Fraction(1, 1 << h_bits)
    cutoff = Fraction(1, 1 << 240)
    a_r = Fraction(U << h_bits, 1)
    total = Fraction(0)
    p_prev = Fraction(0)
    for r in range(1, min(t, n) + 1):
        a_r = a_r * (n - r + 1) * alpha / r
        if a_r < cutoff:
            total += (Fraction(1) - p_prev) * a_r
            return total, exact_floor_neg_log2_x100(total)
        p_r = Fraction(r, t) ** k
        dp = p_r - p_prev
        total += dp * (a_r if a_r < 1 else Fraction(1))
        p_prev = p_r
    return total, exact_floor_neg_log2_x100(total)


def verify_hypercube_properties() -> None:
    check(T_HC[L_HC][S_FIX] == PINNED_T52_270, "T[52][270] mismatch")
    check(T_HC[L_HC][S_FIX] >= (1 << 192), "|S_{52,16,270}| < 2^192")
    check(all(T_HC[L_HC][s] < (1 << 192) for s in range(S_FIX)), "S=270 is not globally minimal")
    check(T_HC[L_HC - 1][S_FIX] == PINNED_T51_270, "T[51][270] mismatch")
    check(T_HC[L_HC - 1][S_FIX].to_bytes(NB, "little").hex() == PINNED_T51_270_LE, "T[51][270] LE mismatch")
    check(all(R0_HC[d] < (1 << 192) for d in range(14)), "R_0[0..13] exceeds 192 bits")
    check(R0_HC[14] > (1 << 192), "R_0[14] <= 2^192")
    max_t51 = max(max(T_HC[m]) for m in range(L_HC))
    max_q50 = max(max(Q_HC[m]) for m in range(1, L_HC - 1))
    check(max_t51 < (1 << 190), "T[0..51][*] >= 2^190")
    check(max_q50 < (1 << 190), "Q[1..50][*] >= 2^190")
    # Exhaustive verification of EVERY (m, s) unsigned add-before-subtract peel intermediate
    for m in range(1, L_HC):
        for s in range(S_FIX + 1):
            tmp = T_HC[m][s] + (T_HC[m - 1][s - W_HC] if s >= W_HC else 0)
            prev = T_HC[m][s - 1] if s > 0 else 0
            check(0 <= prev <= tmp < (1 << 190) and tmp - prev == T_HC[m - 1][s], f"peel invariant failed at ({m},{s})")
    # Verify exact pinned row-51 peel table SHA-256 (271 entries * 24 B LE = 6,504 B)
    peel_bytes = b"".join(x.to_bytes(NB, "little") for x in T_HC[L_HC - 1])
    check(len(peel_bytes) == 6504, "peel table len != 6504")
    peel_sha = hashlib.sha256(peel_bytes).hexdigest()
    check(peel_sha == PINNED_PEEL_SHA256, f"peel SHA-256 mismatch: {peel_sha}")
    rng = random.Random(202650)
    edge = [0, 1, 2, (1 << 192) - 2, (1 << 192) - 1]
    samples = edge + [rng.randrange(1 << 192) for _ in range(500)]
    for y in samples:
        d1 = encode_hc16(y)
        d2 = encode_hc16_1row(y)
        check(d1 == d2, "1-row peel mismatch")
        check(rank_hc16_circuit(d1) == y, "SNARK R0+Q Rank mismatch")
    for _ in range(2000):
        a = rng.randrange(1 << 192)
        b = rng.randrange(1 << 192)
        if a == b:
            continue
        da, db = encode_hc16(a), encode_hc16(b)
        check(da != db and not all(x <= y for x, y in zip(da, db)) and not all(y <= x for x, y in zip(da, db)), "antichain violated")
    d_min = encode_hc16(0)
    d_max = encode_hc16((1 << 192) - 1)
    check(d_min[0] == 0 and d_max[0] == 13, f"expected v_0 in [0..13], got [{d_min[0]}..{d_max[0]}]")
    print(f"== 1. Hypercube WOTS-HC16 (n=192 b, w=16, L={L_HC}, S={S_FIX}) ==")
    print(f"  |S| = {T_HC[L_HC][S_FIX]} (> 2^192, globally minimal S={S_FIX}, v_0 in 0..{d_max[0]})")
    print(f"  max T[0..51][*], max Q[1..50][*], all 13,821 peel intermediates <= 190 b (< 2^190); R_0[0..13] < 2^192 < R_0[14]")
    print(f"  1-row peel ROM = {len(peel_bytes):,d} B | pinned SHA-256 = {peel_sha} VERIFIED")
    print("  505 3-way Unrank == 1-Row Peel == SNARK R_0+Q Rank checks & 2,000 strict antichain pairs PASSED")


def verify_kats_and_sigs(require_b3sum: bool = False) -> None:
    kat_path = pathlib.Path(__file__).resolve().parent / "blincs160_0x5a_kat.json"
    raw_json = kat_path.read_bytes()
    check(hashlib.sha256(raw_json).hexdigest() == PINNED_JSON_SHA256, "pinned JSON SHA-256 mismatch")
    jdata = json.loads(raw_json)
    check(jdata["pid"] == "0x5a" and jdata["suite"] == "BLINCS-BLAKE3-q40-192-hc16-7-7-7-7-14", "JSON header mismatch")

    # Independently reconstruct ALL 14 §6.1 domain KAT fixtures and verify against JSON
    A = bytes(range(0x00, 0x18))
    B = bytes(range(0x18, 0x30))
    V = A + B
    O = bytes(range(0x30, 0x50))
    C = bytes(range(0x50, 0x70))
    S0 = bytes(range(0x80, 0xA0))
    P0 = A + b"\x00" * 8
    Kv0 = b3_keyed(P0, bytes([PID, 0x0B]) + b"\x00" * 14 + B, 32)
    J0, i0, g0, M0 = 0x12345, 0x12345 >> 7, 4096 * 2 + 5, bytes([0x00, 0x80, 0xFF])
    expected_domains = [
        (S0, hdr16(0x01, 0xFF, 0, J0, g0 >> 1), 48),
        (S0, hdr16(0x01, 0x01, 1, i0, 5 >> 1), 48),
        (S0, hdr16(0x02, 0, 0, J0, 0), 24),
        (S0, bytes([PID, 0x03]) + b"\x00" * 14 + V + O + C, 32),
        (O, M0, 32),
        (P0, bytes([PID, 0x0B]) + b"\x00" * 14 + B, 32),
        (Kv0, bytes([PID, 0x04]) + b"\x00" * 30 + O + C, 32),
        (Kv0, bytes([PID, 0x05]) + pack_le48(J0) + A + O, 32),
        (C, M0, 32),
        (P0, hdr16(0x06, 0, 0, J0, g0) + A, 24),
        (P0, hdr16(0x07, 1, 5, i0, 9) + A, 24),
        (P0, hdr16(0x08, 1, 5, i0, 0) + A + B, 24),
        (P0, hdr16(0x09, 0xFF, 2, J0, g0 >> 3) + A + B, 24),
        (P0, hdr16(0x0A, 0, 4, J0, 0) + A + B, 24),
    ]
    rows = jdata["domain_kats"]["rows"]
    check(len(rows) == 14, f"expected 14 domain KATs, got {len(rows)}")
    for idx, (row, (ekey, einp, eoutlen)) in enumerate(zip(rows, expected_domains), start=1):
        check(bytes.fromhex(row["key"]) == ekey, f"domain KAT #{idx} key layout mismatch")
        check(bytes.fromhex(row["inp"]) == einp, f"domain KAT #{idx} input layout mismatch")
        check(row["outlen"] == eoutlen, f"domain KAT #{idx} outlen mismatch")
        got = b3_keyed(ekey, einp, eoutlen)
        check(got.hex() == row["out"], f"domain KAT #{idx} output mismatch")

    check(ctx_hash(b"").hex() == jdata["ctx_hash"]["empty"], "empty ctx32 mismatch")
    check(ctx_hash(b"example-context").hex() == jdata["ctx_hash"]["example_context_ctx32"], "example-context mismatch")

    mpat = bytes(k % 251 for k in range(1025))
    for mc in jdata["multi_chunk_kats"]:
        check(bytes.fromhex(mc["key"]) == C, "boundary KAT key mismatch")
        check(b3_comps(mc["len"]) == mc["comps"], f"boundary comps mismatch at {mc['len']}")
        check(b3_keyed(C, mpat[: mc["len"]], 32).hex() == mc["out"], f"boundary out mismatch at {mc['len']}")

    kp = jdata["keypair"]
    S_kp = bytes.fromhex(kp["S"])
    pk_seed = bytes.fromhex(kp["pk_seed"])
    P_kp = pk_seed + b"\x00" * 8
    v48 = bytes.fromhex(kp["v"])
    check(wots_pk_py(S_kp, P_kp, 4, 0).hex() == kp["leaf_0"], "leaf_0 mismatch")
    check(wots_pk_py(S_kp, P_kp, 4, 1).hex() == kp["leaf_1"], "leaf_1 mismatch")
    check(b3_keyed(P_kp, bytes([PID, 0x0B]) + b"\x00" * 14 + v48[NB:], 32).hex() == kp["K_v"], "K_v mismatch")

    b3sum_bin = shutil.which("b3sum")
    if require_b3sum:
        check(b3sum_bin is not None, "--require-b3sum specified but `b3sum` not found on PATH")
    if b3sum_bin:
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            for row in rows:
                f = td_p / f"d{row['num']}.bin"
                f.write_bytes(bytes.fromhex(row["inp"]))
                got_b3 = subprocess.run(
                    [b3sum_bin, "--keyed", "--no-names", "-l", str(row["outlen"]), str(f)],
                    input=bytes.fromhex(row["key"]), capture_output=True, check=True,
                ).stdout.decode().strip()
                check(got_b3 == row["out"], f"b3sum domain #{row['num']} mismatch")
            got_ctx = subprocess.run(
                [b3sum_bin, "--derive-key", "BLINCS-ctx32-v1", "--no-names"],
                input=b"example-context", capture_output=True, check=True,
            ).stdout.decode().strip()
            check(got_ctx == jdata["ctx_hash"]["example_context_ctx32"], "b3sum ctx mismatch")
            for mc in jdata["multi_chunk_kats"]:
                f = td_p / f"mc{mc['len']}.bin"
                f.write_bytes(mpat[: mc["len"]])
                got_b3 = subprocess.run(
                    [b3sum_bin, "--keyed", "--no-names", str(f)],
                    input=bytes.fromhex(mc["key"]), capture_output=True, check=True,
                ).stdout.decode().strip()
                check(got_b3 == mc["out"], f"b3sum boundary {mc['len']} mismatch")

    neg_count = 0
    iface_count = 0
    for vname in ("vec_a", "vec_b", "vec_c"):
        vec = jdata["end_to_end"][vname]
        opt_rand = bytes.fromhex(vec["opt_rand"])
        ctx32 = bytes.fromhex(vec["ctx32"])
        msg = bytes.fromhex(vec["message_hex"])
        sig = bytes.fromhex(vec["sig_hex"])
        check(len(sig) == SIG_LEN, f"{vname} sig len")
        K_salt = b3_keyed(S_kp, bytes([PID, 0x03]) + b"\x00" * 14 + v48 + opt_rand + ctx32, 32)
        R_calc = b3_keyed(K_salt, msg, 32)
        K_v = b3_keyed(P_kp, bytes([PID, 0x0B]) + b"\x00" * 14 + v48[NB:], 32)
        K_1 = b3_keyed(K_v, bytes([PID, 0x04]) + b"\x00" * 30 + R_calc + ctx32, 32)
        mu = b3_keyed(K_1, msg, 32)
        J = struct.unpack("<Q", mu[:8])[0] & ((1 << 42) - 1)
        K_J = b3_keyed(S_kp, hdr16(0x02, 0, 0, J, 0), NB)
        X = b3_keyed(K_v, bytes([PID, 0x05]) + pack_le48(J) + K_J + mu, 32)
        check(K_salt.hex() == vec["K_salt"] and R_calc.hex() == vec["R"] and R_calc == sig[:32], f"{vname} R")
        check(K_J == sig[32 : 32 + NB], f"{vname} sig[32:56] != K_J")
        check(K_v.hex() == vec["K_v"] and K_1.hex() == vec["K_1"] and mu.hex() == vec["mu"] and J == vec["J"] and K_J.hex() == vec["K_J"] and X.hex() == vec["X"], f"{vname} preamble")
        check(b3_hash(sig, 32).hex() == vec["sig_blake3"] and hashlib.sha256(sig).hexdigest() == vec["sig_sha256"], f"{vname} digests")
        if b3sum_bin:
            got_b3 = subprocess.run([b3sum_bin, "--no-names"], input=sig, capture_output=True, check=True).stdout.decode().strip()
            check(got_b3 == vec["sig_blake3"], f"{vname} b3sum mismatch")
        tr: dict = {}
        ok, vc = verify_blincs160(v48, ctx32, msg, sig, trace=tr)
        check(ok and vc == vec["verify_comps"] == 1917 + b3_comps(len(msg)), f"{vname} verify failed: vc={vc}")
        check(tr["xs"] == vec["xs"], f"{vname} xs mismatch")
        check(tr["fors_root_0"] == vec["fors_root_0"] and tr["fors_root_last"] == vec["fors_root_last"], f"{vname} FORS roots mismatch")
        check(tr["vals"] == vec["vals"] and tr["l0_digits"] == vec["l0_digits"], f"{vname} trace mismatch")

        # 11 core negative checks per vector (33 total)
        check(not verify_blincs160(v48, ctx32, msg, sig[:-1])[0], "accepted short"); neg_count += 1
        check(not verify_blincs160(v48, ctx32, msg, sig + b"\x00")[0], "accepted long"); neg_count += 1
        for off in (0, 32, 56, 5984, 11648, 13231):
            bad = bytearray(sig); bad[off] ^= 1
            check(not verify_blincs160(v48, ctx32, msg, bytes(bad))[0], f"accepted flip @{off}"); neg_count += 1
        bctx = bytearray(ctx32); bctx[0] ^= 1
        check(not verify_blincs160(v48, bytes(bctx), msg, sig)[0], "accepted bad ctx"); neg_count += 1
        bv = bytearray(v48); bv[47] ^= 1
        check(not verify_blincs160(bytes(bv), ctx32, msg, sig)[0], "accepted bad v"); neg_count += 1
        bm = msg + b"\x00" if len(msg) == 0 else bytes([msg[0] ^ 1]) + msg[1:]
        check(not verify_blincs160(v48, ctx32, bm, sig)[0], "accepted bad msg"); neg_count += 1
        # 6 interface / boundary checks per vector (18 total: short/long v & ctx32, pk_seed flip, FORS auth flip)
        check(not verify_blincs160(v48[:-1], ctx32, msg, sig)[0], "accepted short v"); iface_count += 1
        check(not verify_blincs160(v48 + b"\x00", ctx32, msg, sig)[0], "accepted long v"); iface_count += 1
        check(not verify_blincs160(v48, ctx32[:-1], msg, sig)[0], "accepted short ctx32"); iface_count += 1
        check(not verify_blincs160(v48, ctx32 + b"\x00", msg, sig)[0], "accepted long ctx32"); iface_count += 1
        bvp = bytearray(v48); bvp[0] ^= 1
        check(not verify_blincs160(bytes(bvp), ctx32, msg, sig)[0], "accepted bad pk_seed"); iface_count += 1
        bmid = bytearray(sig); bmid[56 + 24] ^= 1
        check(not verify_blincs160(v48, ctx32, msg, bytes(bmid))[0], "accepted bad FORS auth"); iface_count += 1
    check(neg_count == 33 and iface_count == 18, "expected 33 core + 18 interface neg checks")

    for label, y_bytes in [("zero", b"\x00" * 24), ("max", b"\xff" * 24), ("endianness", bytes(range(24)))]:
        ds = encode_hc16(int.from_bytes(y_bytes, "little"))
        check(jdata["winternitz_vectors"][label]["digits"] == ds and sum(ds) == S_FIX, f"WOTS vec {label}")

    for label, nleaves, exp_calls, exp_promotes in [
        ("WOTS_OTK_NODE (52 leaves)", 52, 51, [2, 3]),
        ("H_COMMIT_NODE (20 leaves)", 20, 19, [2, 3]),
    ]:
        nodes, calls, promotes, h = list(range(nleaves)), 0, [], 0
        while len(nodes) > 1:
            nxt = []
            for idx in range(0, len(nodes) - 1, 2):
                calls += 1; nxt.append((h, idx >> 1))
            if len(nodes) & 1:
                promotes.append(h); nxt.append(nodes[-1])
            nodes = nxt; h += 1
        check(calls == exp_calls and promotes == exp_promotes, f"{label} fold mismatch: {calls}, {promotes}")

    print("== 2. Independent pure-Python BLAKE3 + BLINCS-160 (PID=0x5A) KATs & 3 full 13,232 B signatures ==")
    print(f"  Pinned JSON SHA-256, 14 reconstructed domain KATs, CtxHash, 5 boundary KATs, leaf_0/leaf_1 + K_v, 3 full sigs + dynamic comp counts (b3sum all={bool(b3sum_bin)}), 33+18 negative checks, folds VERIFIED")

    # Verify EVERY printed KAT row and transcript field IN PLACE in BLINCS160_SPEC.tex (when present)
    tex_path = pathlib.Path(__file__).resolve().parent / "BLINCS160_SPEC.tex"
    if tex_path.exists():
        tex_src = tex_path.read_text()

        def hex_list(block: str) -> list[str]:
            return [h.replace(" ", "") for h in re.findall(r"\\hx\{([^}]*)\}", block)]

        def ints_in(block: str) -> list[int]:
            return [int(x) for x in re.findall(r"\d+", block)]

        # 1. Pinned JSON SHA-256 in §6 intro
        m_json = re.search(r"blincs160_0x5a_kat\.json\}\s*\(SHA-256:\s*\\hx\{([^}]*)\}\)", tex_src)
        check(m_json is not None and m_json.group(1).replace(" ", "") == PINNED_JSON_SHA256, "TeX JSON SHA-256 mismatch")

        # 2. All 14 domain KAT rows IN PLACE by row number & exact per-\hx{} line split (swapping or boundary-shifting fails!)
        dom_sec = tex_src[tex_src.index(r"\textbf{\#} & \textbf{Domain}") : tex_src.index(r"\noindent\emph{Note on rows 1--2:}")]
        dom_rows = re.findall(r"^(\d+)\s*&(.*?)\\\\$", dom_sec, flags=re.M | re.S)
        check(len(dom_rows) == 14, f"TeX domain KAT row count={len(dom_rows)}")
        for (rnum, body), row in zip(dom_rows, rows):
            out_h = row["out"]
            exp_parts = [out_h[:48], out_h[48:]] if len(out_h) == 96 else ([out_h[:32], out_h[32:]] if len(out_h) == 64 else [out_h])
            check(rnum == row["num"] and hex_list(body) == exp_parts, f"TeX domain KAT #{row['num']} in-place mismatch")

        # 3. CtxHash example + 5 block/chunk boundary KAT rows IN PLACE by length
        m_ctx = re.search(r'example-context"\}\s*the 32-byte digest is\s*\\hx\{([^}]*)\}', tex_src)
        check(m_ctx is not None and m_ctx.group(1).replace(" ", "") == jdata["ctx_hash"]["example_context_ctx32"], "TeX CtxHash mismatch")
        mc_sec = tex_src[tex_src.index(r"\textbf{$|M|$ (B)}") : tex_src.index(r"\subsection{End-to-End Transcript KATs}")]
        mc_rows = re.findall(r"^([0-9,]+)\s*&\s*(\d+)\s*&\s*\\hx\{([^}]*)\}\s*\\\\$", mc_sec, flags=re.M)
        check(len(mc_rows) == 5, f"TeX boundary KAT row count={len(mc_rows)}")
        for (ml_s, cm_s, hx_s), mc in zip(mc_rows, jdata["multi_chunk_kats"]):
            check(int(ml_s.replace(",", "")) == mc["len"] and int(cm_s) == mc["comps"] and hx_s.replace(" ", "") == mc["out"],
                  f"TeX boundary KAT len={mc['len']} in-place mismatch")

        # 4. KeyGen_internal fields IN PLACE
        for label, key in [("Layer-4 leaf~0:", "leaf_0"), ("Layer-4 leaf~1:", "leaf_1"), ("Public root:", "root"), ("Derived $K_v$:", "K_v")]:
            m_kp = re.search(re.escape(label) + r"\s*\\hx\{([^}]*)\}", tex_src)
            check(m_kp is not None and m_kp.group(1).replace(" ", "") == kp[key], f"TeX keypair.{key} in-place mismatch")

        # 5. Vectors B & C IN PLACE (exact token match on J_hex, verify_comps, BLAKE3-256, SHA-256)
        for vlabel, vname in [("Vector~B", "vec_b"), ("Vector~C", "vec_c")]:
            v = jdata["end_to_end"][vname]
            m_v = re.search(
                re.escape(vlabel) + r".*?\$J = \\tg\{(0x[0-9a-f]+)\}\$\s*\(Verify:\s*([0-9,]+)\s*comps\).*?"
                r"\\tg\{BLAKE3-256\(sig\)\}\s*\$=\$\s*\\hx\{([^}]*)\}.*?"
                r"\\tg\{SHA-256\(sig\)\}\s*\$=\$\s*\\hx\{([^}]*)\}",
                tex_src, flags=re.S,
            )
            check(m_v is not None, f"TeX {vname} block not found")
            check(m_v.group(1) == v["J_hex"] and int(m_v.group(2).replace(",", "")) == v["verify_comps"], f"TeX {vname} J/comps mismatch")
            check(m_v.group(3).replace(" ", "") == v["sig_blake3"] and m_v.group(4).replace(" ", "") == v["sig_sha256"], f"TeX {vname} digests mismatch")

        # 6. Vector A full table IN PLACE (every row checked by field label, paired \hx{} compared separately, complete numeric tokens!)
        va = jdata["end_to_end"]["vec_a"]
        va_sig = bytes.fromhex(va["sig_hex"])
        va_full = tex_src[tex_src.index(r"\textbf{Stage / field}") : tex_src.index(r"\noindent\textbf{Required negative conformance checks.}")]
        va_body = va_full[va_full.index(r"\midrule") + len(r"\midrule") : va_full.index(r"\bottomrule")]
        va_map: dict[str, str] = {}
        for raw_row in va_body.split(r"\\"):
            if "&" in raw_row:
                k_part, v_part = raw_row.split("&", 1)
                va_map[k_part.strip()] = v_part.strip()
        check(len(va_map) == 17, f"TeX vec_a row count={len(va_map)}")
        for label, expected_list in [
            (r"$K_{\mathrm{salt}}$", [va["K_salt"]]),
            (r"$R = \mathrm{sig}[0:32)$", [va["R"]]),
            (r"$K_1$", [va["K_1"]]),
            (r"$\mu$", [va["mu"]]),
            (r"$K_J = \mathrm{sig}[32:56)$", [va["K_J"]]),
            (r"$X$", [va["X"]]),
            (r"FORS $\mathrm{root}_0 / \mathrm{root}_{18}$", [va["fors_root_0"], va["fors_root_last"]]),
            (r"$\mathrm{val}_0$ (L0 target)", [va["vals"][0]]),
            (r"$\mathrm{val}_1 / \mathrm{val}_2$", [va["vals"][1], va["vals"][2]]),
            (r"$\mathrm{val}_3 / \mathrm{val}_4$", [va["vals"][3], va["vals"][4]]),
            (r"$\mathrm{val}_5$ ($= \tg{root}$)", [va["vals"][5]]),
            (r"$\mathrm{sig}[56:80)$ / $[13208:13232)$", [va_sig[56:80].hex(), va_sig[13208:13232].hex()]),
            (r"\tg{BLAKE3-256(sig)}", [va["sig_blake3"]]),
            (r"\tg{SHA-256(sig)}", [va["sig_sha256"]]),
        ]:
            check(label in va_map and hex_list(va_map[label]) == expected_list, f"TeX vec_a field {label} in-place mismatch")
        m_j = re.fullmatch(r"\\tg\{(0x[0-9a-f]+)\}\s*\(\$([0-9{},]+)\$\)", va_map[r"$J = \operatorname{low}_{42}(\mu)$"])
        check(m_j is not None and m_j.group(1) == va["J_hex"] and int(m_j.group(2).replace("{,}", "")) == va["J"], "TeX vec_a J exact mismatch")
        m_vc = re.search(r"\(Verify:\s*([0-9,]+)\s*comps\)$", va_map[r"$\mathrm{val}_5$ ($= \tg{root}$)"])
        check(m_vc is not None and int(m_vc.group(1).replace(",", "")) == va["verify_comps"], "TeX vec_a verify_comps exact mismatch")
        check(ints_in(re.search(r"\\texttt\{([^}]*)\}", va_map[r"$(x_0, \dots, x_{18})$"]).group(1)) == va["xs"], "TeX vec_a xs mismatch")
        l0_blocks = re.findall(r"\\texttt\{([^}]*)\}", va_map[r"L0 digits $v_{0..51}$"])
        check(ints_in(" ".join(l0_blocks)) == va["l0_digits"], "TeX vec_a l0_digits mismatch")
        m_v0 = re.search(r"\(\$V_0\{=\}(\d+)\$\)$", va_map[r"L0 digits $v_{0..51}$"])
        check(m_v0 is not None and int(m_v0.group(1)) == S_FIX, "TeX vec_a l0_V exact mismatch")

        # 7. Section 6.3 row-51 LE24, row-51 SHA-256, and Hypercube boundary/endianness digit vectors IN PLACE
        s63 = tex_src[tex_src.index(r"\subsection{Hypercube Winternitz Encoding Vectors") : tex_src.index(r"\section{Informative Recommendations")]
        s63_hx = re.findall(r"\\hx\{([^}]*)\}", s63)
        check(len(s63_hx) == 2 and s63_hx[0].replace(" ", "") == PINNED_T51_270_LE and s63_hx[1].replace(" ", "") == PINNED_PEEL_SHA256, "TeX §6.3 row-51 hex mismatch")
        s63_tt = re.findall(r"\\texttt\{([0-9,\s]+)\}", s63)
        check(len(s63_tt) == 4, f"TeX §6.3 digit blocks={len(s63_tt)}")
        check(ints_in(s63_tt[0] + " " + s63_tt[1]) == jdata["winternitz_vectors"]["max"]["digits"], "TeX §6.3 max digits mismatch")
        check(ints_in(s63_tt[2] + " " + s63_tt[3]) == jdata["winternitz_vectors"]["endianness"]["digits"], "TeX §6.3 endianness digits mismatch")
        print("  BLINCS160_SPEC.tex in-place transcription audit (all 14 KAT rows, 5 boundary rows, KeyGen, Vec A/B/C fields & slices, §6.3 table/digits) VERIFIED")


def verify_counts_and_security() -> None:
    check(32 + NB + K_FORS * (A_FORS + 1) * NB + 5 * L_HC * NB + 42 * NB == SIG_LEN, "wire != 13232")
    check(((1 << 14) - 1) * NB == 393192, "cache != 393192")
    wots_pk = (L_HC // 2) + L_HC * 15 + (L_HC - 1)
    check(wots_pk == 857, f"wots_pk={wots_pk}")
    kg = (1 << 14) * wots_pk + ((1 << 14) - 1)
    check(kg == 14057471, f"kg={kg}")
    fors_build = K_FORS * (2048 + 4096 + 4095) + K_FORS
    check(fors_build == 194560, "fors")
    lower_build = 4 * (128 * wots_pk + 127)
    check(lower_build == 439292, "lower")
    l4_active = (L_HC // 2) + L_HC * 15 - S_FIX
    check(l4_active == 536, "l4_active")
    sign_2p_base = 7 + fors_build + lower_build + l4_active + wots_pk
    check(sign_2p_base == 635252, f"sign_2p_base={sign_2p_base}")
    sign_uncached_full = sign_2p_base - (l4_active + wots_pk) + kg
    check(sign_uncached_full == 14691330, f"sign_uncached_full={sign_uncached_full}")
    ver_exact_base = 4 + K_FORS * (A_FORS + 2) + 5 * (L_HC - 1) + 42 + 5 * S_FIX
    check(ver_exact_base == 1917, f"ver_exact_base={ver_exact_base}")
    sign_3p_base = sign_2p_base + ver_exact_base
    check(sign_3p_base == 637169, f"sign_3p_base={sign_3p_base}")
    check(kg + 1 == 14057472, "kg+K_v")
    check(ver_exact_base + b3_comps(1024) == 1933 and ver_exact_base + b3_comps(4096) == 1984, "ver 1K/4K")
    check(sign_2p_base + 2 * b3_comps(1024) == 635284 and sign_2p_base + 2 * b3_comps(4096) == 635386, "sign 1K/4K")
    check(sign_3p_base + 3 * b3_comps(1024) == 637217 and sign_3p_base + 3 * b3_comps(4096) == 637370, "sign+ver 1K/4K")
    check(sign_uncached_full + 2 * b3_comps(1024) == 14691362 and sign_uncached_full + 2 * b3_comps(4096) == 14691464, "uncached 1K/4K")
    print("== 3. BLINCS-160 (PID = 0x5A) exact zero-variance compression counts ==")
    print(f"  VK=48 B | Sig=13,232 B (12.922 KiB) | cache=393,192 B (383.98 KiB) | WOTS_pk={wots_pk} | KeyGen={kg:,d} (+1 KDF_VK = {kg+1:,d})")
    for ml in (0, 64, 1024, 4096):
        cm = b3_comps(ml)
        print(f"  msg={ml:4d} B (c={cm:2d}): Verify={ver_exact_base+cm:,d} | Sign(cache)={sign_2p_base+2*cm:,d} | Sign+Ver={sign_3p_base+3*cm:,d} | Sign(full-uncached)={sign_uncached_full+2*cm:,d}")

    # Pin and assert EVERY published FORS occupancy floor
    exp_u_floors = {0: 16468, 10: 16042, 20: 15697, 30: 15358, 40: 15052}
    u_floors = {e: exact_abel_fors_bound(42, 4096, 19, 40, U=1 << e) for e in exp_u_floors}
    for e, want in exp_u_floors.items():
        check(u_floors[e][1] == want, f"U=2^{e} occupancy floor mismatch: got {u_floors[e][1]}, want {want}")
    exp_ov = [(1, "2x", 15944), (2, "4x", 15307), (4, "16x", 13642)]
    ov_res = {}
    for add_e, label, want in exp_ov:
        ov_res[label] = exact_abel_fors_bound(42, 4096, 19, 40 + add_e, U=1)
        check(ov_res[label][1] == want, f"overrun {label} floor mismatch: got {ov_res[label][1]}, want {want}")
    print("  unrouted occupancy floors (q_s=2^40, asserted): " + "  ".join(f"U=2^{e}: {fmt_x100(u_floors[e][1])}" for e in exp_u_floors))
    print("  overrun floors (U=1, asserted): " + "  ".join(f"{m}: {fmt_x100(ov_res[m][1])}" for m in ("2x", "4x", "16x")))

    # Theorem 2 direct ideal-compression ledger (C_192 = 1,913, W_192 = 279) — assert EVERY published point
    B1 = u_floors[0][0]
    C_192, W_192 = 1913, 279
    N192, D256 = 1 << 192, 1 << 256
    check(b3_comps(1 << 20) == 17407 and b3_comps(1 << 30) == 17825791, "1 MiB / 1 GiB c(m)")
    print("\n== 4. Theorem 2 direct ideal-compression ledger (PID = 0x5A, asserted) ==")
    classical_cases = [
        (128, 1, 6241, 3668, 8483, 3668),
        (128, 17407, 6241, 3668, 7232, 3668),
        (128, 17825791, 6241, 3668, 6232, 3668),
        (144, 1, 4641, 2068, 6883, 2068),
        (144, 17407, 4641, 2068, 5632, 2068),
        (144, 17825791, 4641, 2068, 4632, 2068),
        (160, 1, 3041, 468, 5283, 468),
        (160, 17407, 3041, 468, 4032, 468),
        (160, 17825791, 3041, 468, 3032, 468),
    ]
    for qc_exp, cm, w192, wfors, w256, wtot in classical_cases:
        qc, qs = 1 << qc_exp, 1 << 40
        q0 = qc + 3 + cm
        R1 = 2 + qs * (2 * cm + 3)
        Rpriv = 2 + qs * (1 + cm)
        t192 = Fraction(3 * qc + C_192 + W_192, N192)
        tfors = Fraction(qc + 1, 1) * B1
        t256 = Fraction(
            R1 * (R1 - 1) // 2 + 2 * R1 + qs * qs * (cm + 2) + q0 * Rpriv + qs * (cm + 3) * qc + q0 * (qs * (cm + 2) + 2),
            D256,
        )
        tot = t192 + tfors + t256
        e192, efors, e256, etot = (
            exact_floor_neg_log2_x100(t192),
            exact_floor_neg_log2_x100(tfors),
            exact_floor_neg_log2_x100(t256),
            exact_floor_neg_log2_x100(tot),
        )
        check((e192, efors, e256, etot) == (w192, wfors, w256, wtot), f"classical mismatch at (2^{qc_exp}, {cm}): got {(e192, efors, e256, etot)}")
        print(f"  q_c=2^{qc_exp:<3d}, c_max={cm:8,d}: 192b={fmt_x100(e192)} | FORS={fmt_x100(efors)} | 256b={fmt_x100(e256)} => total <= 2^(-{fmt_x100(etot)})")

    # Theorem 5 exact sharp adaptive QROM ledger (assert EVERY published point)
    def sqrt_up(x: Fraction, precision: int = 448) -> Fraction:
        scale = 1 << precision
        num = x.numerator * scale * scale
        den = x.denominator
        k = isqrt(num // den)
        k += k * k * den != num
        check(k * k * den >= num and (k == 0 or (k - 1) * (k - 1) * den < num), "sqrt_up")
        return Fraction(k, scale)

    def upper_qrom(U: int, n_exp: int, s: int, Q: int, c_max: int) -> Fraction:
        q = Q + 1917 + c_max
        q0 = Q + 3 + c_max
        R_priv = 2 * U + s * (1 + c_max)
        R_res = 3 * U + s * (2 * c_max + 3)
        B = exact_abel_fors_bound(42, 4096, 19, n_exp, U)[0]
        a = Fraction(comb(U, 2), N192)
        b = Fraction(comb(R_res, 2) + U * R_res + s * s * (c_max + 2), D256)
        L_msg = Fraction(4 * q0 * q0 * (s * (c_max + 2) + 2 * U), D256)
        L = Fraction(4 * q * q, N192) + (2 * q + sqrt_up(Fraction(C_192))) ** 2 / N192 + 4 * q * q * B + L_msg
        e0 = 2 * s * (6 + 2 * c_max) * sqrt_up(Fraction(Q, D256)) + 2 * q0 * sqrt_up(Fraction(R_priv, D256))
        return min(Fraction(1), a + (sqrt_up(min(Fraction(1), L + b)) + e0) ** 2)

    print("\n== 5. Theorem 5 sharp adaptive QROM ledger (PID = 0x5A, exact sqrt_up enclosure, asserted) ==")
    qrom_cases = [
        (1, 40, 64, 17407, 3468),
        (1, 40, 72, 17407, 1868),
        (1, 40, 76, 17407, 1068),
        (1, 40, 80, 17407, 268),
        (1 << 40, 80, 64, 1, 1976),
    ]
    for U, s_exp, q_exp, cm, want in qrom_cases:
        p = upper_qrom(U, 40, 1 << s_exp, 1 << q_exp, cm)
        got = exact_floor_neg_log2_x100(p)
        check(got == want, f"QROM mismatch at (U={U}, Q=2^{q_exp}, c_max={cm}): got {got}, want {want}")
        print(f"  U={U:<13d} s=2^{s_exp:<2d} Q=2^{q_exp:<2d} c_max={cm:<5d} => total <= 2^(-{fmt_x100(got)})")

    # Forward-reachability DP self-test on a small slice (L=4, w=4, S=5):
    # Signer releases z_{w-1-a_c} and z_{w-1-b_c}; earliest is z_{w-1-max(a_c,b_c)}.
    # Target v is forward-reachable iff w-1-v_c >= w-1-max(a_c,b_c) <=> v_c <= max(a_c,b_c).
    def count_forward_reachable(mx: list[int], target_sum: int) -> int:
        dp = [0] * (target_sum + 1)
        dp[0] = 1
        for cap in mx:
            ndp = [0] * (target_sum + 1)
            acc = 0
            for j in range(target_sum + 1):
                acc += dp[j]
                if j > cap:
                    acc -= dp[j - cap - 1]
                ndp[j] = acc
            dp = ndp
        return dp[target_sum]

    # Pair-exhaustive brute-force self-test over ALL pairs (a, b) in S_{4,4,5} (40 x 40 = 1,600 pairs)
    small_slice = [list(tup) for tup in product(range(4), repeat=4) if sum(tup) == 5]
    check(len(small_slice) == 40, "expected |S_{4,4,5}| == 40")
    for ta in small_slice:
        for tb in small_slice:
            tmx = [max(x, y) for x, y in zip(ta, tb)]
            brute = sum(1 for tup in small_slice if all(3 - tup[c] >= 3 - tmx[c] for c in range(4)))
            check(count_forward_reachable(tmx, 5) == brute, "forward-reachability DP self-test failed")

    # Empirical 2-signature HC16 reuse check over full slice S_{52,16,270} (2,000 random target pairs)
    rng = random.Random(202651)
    cov_sum = Fraction(0)
    trials = 2000
    for _ in range(trials):
        a = rng.randrange(1 << 192)
        b = rng.randrange(1 << 192)
        da, db = encode_hc16(a), encode_hc16(b)
        mx = [max(x, y) for x, y in zip(da, db)]
        cov_sum += Fraction(count_forward_reachable(mx, S_FIX), T_HC[L_HC][S_FIX])
    avg_cov = cov_sum / trials
    cov_exp = exact_floor_neg_log2_x100(avg_cov)
    check(cov_exp == 5114, f"empirical 2-sig forward-reachability mismatch: got {cov_exp}")
    print(f"\n== 6. Empirical 2-signature HC16 forward-reachability ({trials} random pairs, 1,600-pair S_{{4,4,5}} brute-force self-test PASSED) ==")
    print(f"  mean forward-reachable fraction in full slice S_{{52,16,270}} (v_c <= max(a_c, b_c)): 2^(-51.15) < mean <= 2^(-{fmt_x100(cov_exp)})")


if __name__ == "__main__":
    req_b3 = "--require-b3sum" in sys.argv[1:]
    verify_hypercube_properties()
    verify_kats_and_sigs(require_b3sum=req_b3)
    verify_counts_and_security()
    print("\nALL BLINCS-160 (PID = 0x5A) EXACT & CRYPTOGRAPHIC CHECKS PASSED.")
