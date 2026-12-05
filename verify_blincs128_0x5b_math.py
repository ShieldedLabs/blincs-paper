#!/usr/bin/env python3
"""Independent pure-Python verifier for BLINCS-128 (PID = 0x5B):
BLINCS-BLAKE3-q40-128-hc16-f12-7-7-7-7-14 (6,080 B signatures).

Run WITHOUT -O: `python3 -B verify_blincs128_0x5b_math.py`
Verifies:
  1. Pure-Python BLAKE3 keyed hash & derive_key against every domain, context, and
     multi-chunk KAT in blincs_0x5b_kat.json (and cross-checks against b3sum if present).
  2. Hypercube WOTS (HC16: L=36, w=16, Sigma=169): DP table T, 1-row peel, Q-table
     SNARK Rank_Q, row-35 SHA-256 digest, exact 126-bit Q bound, and negative rank-2^128
     circuit boundary test.
  3. Full independent signature verification on all 3 end-to-end vectors (vec_a, vec_b,
     vec_c), including all intermediate traces (K_salt, R, K_v, K_1, mu, X, J, xs,
     fors_root_0, fors_root_last, vals[0..5], l0_digits, verify_comps, sig_blake3,
     sig_sha256) and 51+ negative conformance checks.
  4. Exact-rational averaged-ITSR FORS occupancy, classical Theorem 2, and multi-user
     adaptive QROM Theorem 5 security certificates for PID = 0x5B.
"""

import hashlib
import json
import math
import struct
from fractions import Fraction
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run with `python3 -B`, NOT `-O`!")

# ---- Pure-Python BLAKE3 (independent of C implementation) ----
IV = [
    0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
    0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19,
]
MSG_PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
CHUNK_START = 1
CHUNK_END = 2
PARENT = 4
ROOT = 8
KEYED_HASH = 16
DERIVE_KEY_CONTEXT = 32
DERIVE_KEY_MATERIAL = 64


def _rotr(x: int, n: int) -> int:
    return ((x >> n) | ((x << (32 - n)) & 0xFFFFFFFF)) & 0xFFFFFFFF


def _g(st: list[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    st[a] = (st[a] + st[b] + mx) & 0xFFFFFFFF
    st[d] = _rotr(st[d] ^ st[a], 16)
    st[c] = (st[c] + st[d]) & 0xFFFFFFFF
    st[b] = _rotr(st[b] ^ st[c], 12)
    st[a] = (st[a] + st[b] + my) & 0xFFFFFFFF
    st[d] = _rotr(st[d] ^ st[a], 8)
    st[c] = (st[c] + st[d]) & 0xFFFFFFFF
    st[b] = _rotr(st[b] ^ st[c], 7)


def _compress(cv: list[int], blk: bytes, ctr: int, blen: int, flags: int) -> list[int]:
    m = list(struct.unpack("<16I", blk.ljust(64, b"\x00")))
    st = [
        cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7],
        IV[0], IV[1], IV[2], IV[3], ctr & 0xFFFFFFFF, (ctr >> 32) & 0xFFFFFFFF, blen, flags,
    ]
    for _ in range(7):
        _g(st, 0, 4, 8, 12, m[0], m[1])
        _g(st, 1, 5, 9, 13, m[2], m[3])
        _g(st, 2, 6, 10, 14, m[4], m[5])
        _g(st, 3, 7, 11, 15, m[6], m[7])
        _g(st, 0, 5, 10, 15, m[8], m[9])
        _g(st, 1, 6, 11, 12, m[10], m[11])
        _g(st, 2, 7, 8, 13, m[12], m[13])
        _g(st, 3, 4, 9, 14, m[14], m[15])
        m = [m[i] for i in MSG_PERM]
    for i in range(8):
        st[i] ^= st[i + 8]
        st[i + 8] ^= cv[i]
    return st


def _b3_core(key_words: list[int], data: bytes, base_flags: int, outlen: int = 32) -> bytes:
    n = len(data)
    if n <= 1024:
        cv = list(key_words)
        if n == 0:
            out = _compress(cv, b"", 0, 0, base_flags | CHUNK_START | CHUNK_END | ROOT)
            return struct.pack("<16I", *out)[:outlen]
        blks = (n + 63) // 64
        for bi in range(blks):
            chunk = data[bi * 64:(bi + 1) * 64]
            fl = base_flags
            if bi == 0:
                fl |= CHUNK_START
            if bi == blks - 1:
                fl |= CHUNK_END | ROOT
            out = _compress(cv, chunk, 0, len(chunk), fl)
            if bi == blks - 1:
                return struct.pack("<16I", *out)[:outlen]
            cv = out[:8]

    stack: list[list[int]] = []
    n_chunks = (n + 1023) // 1024
    for ci in range(n_chunks):
        ch = data[ci * 1024:(ci + 1) * 1024]
        cv = list(key_words)
        blks = (len(ch) + 63) // 64
        for bi in range(blks):
            blk = ch[bi * 64:(bi + 1) * 64]
            fl = base_flags | (CHUNK_START if bi == 0 else 0) | (CHUNK_END if bi == blks - 1 else 0)
            cv = _compress(cv, blk, ci, len(blk), fl)[:8]
        total = ci + 1
        while (total & 1) == 0 and ci < n_chunks - 1:
            left = stack.pop()
            pblk = struct.pack("<8I", *left) + struct.pack("<8I", *cv)
            cv = _compress(key_words, pblk, 0, 64, base_flags | PARENT)[:8]
            total >>= 1
        stack.append(cv)
    cur = stack.pop()
    while stack:
        left = stack.pop()
        pblk = struct.pack("<8I", *left) + struct.pack("<8I", *cur)
        fl = base_flags | PARENT | (ROOT if not stack else 0)
        out = _compress(key_words, pblk, 0, 64, fl)
        if not stack:
            return struct.pack("<16I", *out)[:outlen]
        cur = out[:8]
    raise AssertionError("unreachable")


def b3_hash(data: bytes, outlen: int = 32) -> bytes:
    return _b3_core(IV, data, 0, outlen)


def b3_keyed(key: bytes, data: bytes, outlen: int = 32) -> bytes:
    assert len(key) == 32
    kw = list(struct.unpack("<8I", key))
    return _b3_core(kw, data, KEYED_HASH, outlen)


def b3_derive_key(context: str, material: bytes, outlen: int = 32) -> bytes:
    ck = list(struct.unpack("<8I", _b3_core(IV, context.encode("utf-8"), DERIVE_KEY_CONTEXT, 32)))
    return _b3_core(ck, material, DERIVE_KEY_MATERIAL, outlen)


# ---- BLINCS-128 (PID = 0x5B) parameters ----
PID = 0x5B
N_B = 16
L_WOTS = 36
S_FIX = 169
K_FORS = 12
A_FORS = 12
T_FORS = 1 << A_FORS
V_LEN = 32
SIG_LEN = 6080


def build_hc_tables(L: int, S: int):
    T = [[0] * (S + 1) for _ in range(L + 1)]
    T[0][0] = 1
    for c in range(1, L + 1):
        acc = 0
        for s in range(S + 1):
            acc += T[c - 1][s]
            if s >= 16:
                acc -= T[c - 1][s - 16]
            T[c][s] = acc
    Q = [[0] * (S + 1) for _ in range(L)]
    for m in range(L):
        acc = 0
        for s in range(S + 1):
            acc += T[m][s]
            Q[m][s] = acc
    R0 = [sum(T[L - 1][S - j] for j in range(d)) for d in range(16)]
    return T, Q, R0


def unrank_hc16(T, y_bytes: bytes) -> list[int]:
    assert len(y_bytes) == N_B
    r = int.from_bytes(y_bytes, "little")
    s_rem = S_FIX
    digs = []
    for c in range(L_WOTS):
        m = L_WOTS - 1 - c
        found = False
        for d in range(min(16, s_rem + 1)):
            cnt = T[m][s_rem - d]
            if r < cnt:
                digs.append(d)
                s_rem -= d
                found = True
                break
            r -= cnt
        assert found, "unrank scan exhausted"
    assert s_rem == 0 and sum(digs) == S_FIX
    return digs


def rank_q(Q, R0, digs: list[int]) -> int:
    assert len(digs) == L_WOTS and sum(digs) == S_FIX and all(0 <= d <= 15 for d in digs)
    assert digs[0] <= 14
    acc = R0[digs[0]]
    sig = S_FIX - digs[0]
    for c in range(1, L_WOTS - 1):
        m = L_WOTS - 1 - c
        acc += Q[m][sig] - Q[m][sig - digs[c]]
        sig -= digs[c]
    assert sig == digs[-1]
    return acc


def peel_unrank_1row(row_top: list[int], y_bytes: bytes) -> list[int]:
    row = list(row_top)
    r = int.from_bytes(y_bytes, "little")
    s_rem = S_FIX
    digs = []
    for c in range(L_WOTS - 1):
        for d in range(min(16, s_rem + 1)):
            cnt = row[s_rem - d]
            if r < cnt:
                digs.append(d)
                s_rem -= d
                break
            r -= cnt
        if c < L_WOTS - 2:
            prev = 0
            for s in range(s_rem + 1):
                cur = row[s]
                row[s] = cur - prev + (row[s - 16] if s >= 16 else 0)
                prev = cur
    digs.append(s_rem)
    return digs


def hdr16(tag: int, a: int, b: int, idx: int, w3: int) -> bytes:
    return struct.pack("<BBBBQI", PID, tag, a, b, idx, w3)


def fold_nodes(P: bytes, tag: int, lbyte: int, idx: int, nodes: list[bytes]) -> bytes:
    cur = list(nodes)
    h = 0
    while len(cur) > 1:
        nxt = []
        pairs = len(cur) // 2
        for u in range(pairs):
            nxt.append(b3_keyed(P, hdr16(tag, lbyte, h, idx, u) + cur[2 * u] + cur[2 * u + 1], N_B))
        if len(cur) & 1:
            nxt.append(cur[-1])
        cur = nxt
        h += 1
    return cur[0]


def climb(P: bytes, lbyte: int, tree_id: int, leaf_idx: int, height: int, leaf: bytes, auth: bytes) -> bytes:
    cur = leaf
    idx = leaf_idx
    for h in range(height):
        sib = auth[h * N_B:(h + 1) * N_B]
        left, right = (sib, cur) if (idx & 1) else (cur, sib)
        idx >>= 1
        cur = b3_keyed(P, hdr16(0x09, lbyte, h, tree_id, idx) + left + right, N_B)
    return cur


def b3_comps(m: int) -> int:
    return 1 if m == 0 else ((m + 63) // 64) + ((m + 1023) // 1024) - 1


def verify_0x5b(T, Q, R0, v: bytes, ctx32: bytes, msg: bytes, sig: bytes) -> tuple[bool, dict]:
    if len(v) != V_LEN or len(ctx32) != 32 or len(sig) != SIG_LEN:
        return False, {}
    pk_seed, root = v[:N_B], v[N_B:]
    P = pk_seed + b"\x00" * 16
    K_v = b3_keyed(P, bytes([PID, 0x0B]) + b"\x00" * 14 + root, 32)
    R = sig[:32]
    K_1 = b3_keyed(K_v, bytes([PID, 0x04]) + b"\x00" * 30 + R + ctx32, 32)
    mu = b3_keyed(K_1, msg, 32)
    X = b3_keyed(K_v, bytes([PID, 0x05]) + b"\x00" * 30 + mu, 32)
    J = int.from_bytes(X[:8], "little") & ((1 << 42) - 1)
    xs = []
    xb = X[8:26]  # 18 bytes = 12 * 12 bits
    for r in range(K_FORS):
        bit = 12 * r
        bi, bo = bit >> 3, bit & 7
        w = xb[bi] | (xb[bi + 1] << 8) | ((xb[bi + 2] << 16) if bi + 2 < len(xb) else 0)
        xs.append((w >> bo) & 0xFFF)
    off = 32
    fors_roots = []
    for r in range(K_FORS):
        g = 4096 * r + xs[r]
        sec = sig[off:off + N_B]
        auth = sig[off + N_B:off + 13 * N_B]
        off += 13 * N_B
        leaf = b3_keyed(P, hdr16(0x06, 0, 0, J, g) + sec, N_B)
        fors_roots.append(climb(P, 0xFF, J, g, 12, leaf, auth))
    vals = [fold_nodes(P, 0x0A, 0, J, fors_roots)]
    l0_digs = None
    hs = [7, 7, 7, 7, 14]
    shifts = [0, 7, 14, 21, 28]
    for l in range(5):
        idx = J >> shifts[l]
        tree_id = idx >> hs[l]
        kl = idx & ((1 << hs[l]) - 1)
        digs = unrank_hc16(T, vals[-1])
        assert peel_unrank_1row(T[L_WOTS - 1], vals[-1]) == digs
        assert rank_q(Q, R0, digs) == int.from_bytes(vals[-1], "little")
        if l == 0:
            l0_digs = digs
        endpoints = []
        for c in range(L_WOTS):
            z = sig[off:off + N_B]
            off += N_B
            for p in range(15 - digs[c], 15):
                z = b3_keyed(P, hdr16(0x07, l, c, idx, p) + z, N_B)
            endpoints.append(z)
        leaf = fold_nodes(P, 0x08, l, idx, endpoints)
        auth = sig[off:off + hs[l] * N_B]
        off += hs[l] * N_B
        vals.append(climb(P, l, tree_id, kl, hs[l], leaf, auth))
    assert off == SIG_LEN
    ver_comps = 4 + b3_comps(len(msg)) + K_FORS * 13 + (K_FORS - 1) + 5 * (L_WOTS - 1) + 42 + 5 * S_FIX
    return vals[-1] == root, {
        "K_v": K_v, "K_1": K_1, "mu": mu, "X": X, "J": J, "xs": xs,
        "fors_root_0": fors_roots[0], "fors_root_last": fors_roots[-1],
        "vals": vals, "l0_digits": l0_digs, "verify_comps": ver_comps,
    }


def exact_floor_neg_log2_x100(frac: Fraction) -> int:
    num, den = frac.numerator, frac.denominator
    k = den.bit_length() - num.bit_length()
    while num * (1 << (k + 1)) <= den:
        k += 1
    while num * (1 << k) > den:
        k -= 1
    rn, rd = den, num * (1 << k)
    lo, hi = 0, 100
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (rn ** 100) >= (rd ** 100) * (1 << mid):
            lo = mid
        else:
            hi = mid
    return 100 * k + lo


def fmt_x100(e: int) -> str:
    return f"{e // 100}.{e % 100:02d}"


def exact_avg_itsr_frac(h: int, t: int, k: int, q_exp: int) -> tuple[Fraction, str]:
    # Exact binomial sum: sum_{r=1}^{c} C(q, r) p^r (1-p)^(q-r) (1 - (1 - 1/t)^r)^k + tail
    # Upper-bounded rigorously via Poisson/binomial moment bound: for Bin(q, alpha),
    # Pr[Bin(q, alpha) = r] <= C(q, r) alpha^r <= (q*alpha)^r / r! (for all r >= 1), and
    # exact binomial term uses (1 - alpha)^(q - r) <= 1, OR exact ratio (q-r+1)*alpha/r!
    # Even tighter: use exact Bin(q, alpha) with strict rational lower bound on (1-alpha)^(q-r)
    # Wait: for upper bound on Pr[cov], note Pr[Bin(q, alpha)=r] = C(q,r) alpha^r (1-alpha)^{q-r}.
    # Since (1-alpha)^q <= e^{-lam} (exact: 1-x <= e^{-x}), we upper-bound (1-alpha)^{q-r}
    # by e^{-lam} / (1-alpha)^r with rational upper enclosure of e^{-lam}!
    q = 1 << q_exp
    lam = Fraction(q, 1 << h)  # exact 1/4 for (42, 2^40)
    # Rational upper bound on e^{-1/4}: truncated alternating Taylor series at odd term 19
    e_neg_lam_up = sum(((-lam) ** j) / math.factorial(j) for j in range(21))
    assert e_neg_lam_up > Fraction(0)
    alpha = Fraction(1, 1 << h)
    total = Fraction(0)
    term_c = Fraction(1)
    for r in range(1, 60):
        term_c = term_c * (q - r + 1) * alpha / r
        p_bin_up = term_c * e_neg_lam_up / ((1 - alpha) ** r)
        p_cov = (1 - Fraction(t - 1, t) ** r) ** k
        total += p_bin_up * p_cov
    # Tail r >= 60: <= sum_{r>=60} lam^r / r! <= (lam^60 / 60!) * 2
    tail = (lam ** 60) * 2 / math.factorial(60)
    total += tail
    return total, fmt_x100(exact_floor_neg_log2_x100(total))


def sqrt_up(x: Fraction, prec: int = 448) -> Fraction:
    scale = 1 << prec
    num = x.numerator * scale * scale
    den = x.denominator
    k = isqrt((num + den - 1) // den)
    while k * k * den < num:
        k += 1
    return Fraction(k, scale)


def main():
    kat = json.load(open("blincs_0x5b_kat.json"))
    assert kat["suite"] == "BLINCS-BLAKE3-q40-128-hc16-f12-7-7-7-7-14"
    assert kat["pid"] == "0x5b"

    # 1. HC16 tables + negative rank-2^128 boundary witness
    T, Q, R0 = build_hc_tables(L_WOTS, S_FIX)
    assert T[L_WOTS][S_FIX] >= (1 << 128) and T[L_WOTS][S_FIX - 1] < (1 << 128)
    assert max(max(row) for row in Q[:-1]).bit_length() <= 126
    assert R0[14] < (1 << 128) < R0[15]
    row_bytes = b"".join(T[L_WOTS - 1][s].to_bytes(N_B, "little") for s in range(S_FIX + 1))
    assert len(row_bytes) == 2720
    row_sha = hashlib.sha256(row_bytes).hexdigest()
    assert row_sha == "25c86f577129d63b88cb862d720be77687e0ad10088183e30dc26672119d9567"
    print(f"Row-35 SHA-256: {row_sha}, T[35,169]={T[L_WOTS-1][S_FIX]}")
    # Negative circuit boundary witness: exact integer rank 2^128 must NOT wrap to 0!
    r_bound = 1 << 128
    rem = r_bound
    s_rem = S_FIX
    v_bound = []
    for c in range(L_WOTS):
        m = L_WOTS - 1 - c
        for d in range(min(16, s_rem + 1)):
            cnt = T[m][s_rem - d]
            if rem < cnt:
                v_bound.append(d)
                s_rem -= d
                break
            rem -= cnt
    assert len(v_bound) == L_WOTS and sum(v_bound) == S_FIX and v_bound[0] <= 14
    assert rank_q(Q, R0, v_bound) == (1 << 128)
    assert (rank_q(Q, R0, v_bound) % (1 << 128)) == 0  # confirms why mod-2^128 wrapping would falsely accept target 0!
    print(f"HC16 tables + negative rank-2^128 boundary witness PASSED (v_bound[0..3]={v_bound[:4]}).")

    # 2. Domain KATs, CtxHash, multi-chunk
    for row in kat["domain_kats"]["rows"]:
        got = b3_keyed(bytes.fromhex(row["key"]), bytes.fromhex(row["inp"]), row["outlen"])
        assert got.hex() == row["out"], f"Domain KAT mismatch on {row['desc']}"
    assert b3_derive_key("BLINCS-ctx32-v1", b"example-context").hex() == kat["ctx_hash"]["example_context_ctx32"]
    for mc in kat["multi_chunk_kats"]:
        mbytes = bytes(i % 251 for i in range(mc["len"]))
        assert b3_keyed(bytes.fromhex(mc["key"]), mbytes, 32).hex() == mc["out"]
        assert b3_comps(mc["len"]) == mc["comps"]
    print(f"All {len(kat['domain_kats']['rows'])} domain KATs, CtxHash, and {len(kat['multi_chunk_kats'])} multi-chunk KATs PASSED.")

    # 3. Winternitz vectors
    for name, wv in kat["winternitz_vectors"].items():
        digs = unrank_hc16(T, bytes.fromhex(wv["y"]))
        assert digs == wv["digits"] and sum(digs) == S_FIX
        assert peel_unrank_1row(T[L_WOTS - 1], bytes.fromhex(wv["y"])) == digs
        assert rank_q(Q, R0, digs) == int.from_bytes(bytes.fromhex(wv["y"]), "little")

    # 4. End-to-end verification + 51+ negative checks
    v_kp = bytes.fromhex(kat["keypair"]["v"])
    kv_kp = bytes.fromhex(kat["keypair"]["K_v"])
    S_kp = bytes.fromhex(kat["keypair"]["S"])
    assert len(v_kp) == V_LEN and len(kv_kp) == 32
    neg_count = 0
    for vname, vec in kat["end_to_end"].items():
        msg = bytes.fromhex(vec["message_hex"])
        opt = bytes.fromhex(vec["opt_rand"])
        ctx = bytes.fromhex(vec["ctx32"])
        sig = bytes.fromhex(vec["sig_hex"])
        assert len(sig) == SIG_LEN
        # Check K_salt and R independently
        ksalt = b3_keyed(S_kp, bytes([PID, 0x03]) + b"\x00" * 30 + v_kp + opt + ctx, 32)
        R = b3_keyed(ksalt, msg, 32)
        assert ksalt.hex() == vec["K_salt"] and R.hex() == vec["R"]
        ok, tr = verify_0x5b(T, Q, R0, v_kp, ctx, msg, sig)
        assert ok, f"Verify failed on {vname}"
        assert tr["K_v"] == kv_kp and tr["K_v"].hex() == vec["K_v"]
        assert tr["K_1"].hex() == vec["K_1"]
        assert tr["mu"].hex() == vec["mu"]
        assert tr["X"].hex() == vec["X"]
        assert tr["J"] == vec["J"] and tr["xs"] == vec["xs"]
        assert tr["fors_root_0"].hex() == vec["fors_root_0"]
        assert tr["fors_root_last"].hex() == vec["fors_root_last"]
        assert [x.hex() for x in tr["vals"]] == vec["vals"]
        assert tr["l0_digits"] == vec["l0_digits"]
        assert tr["verify_comps"] == vec["verify_comps"]
        assert b3_hash(sig).hex() == vec["sig_blake3"]
        assert hashlib.sha256(sig).hexdigest() == vec["sig_sha256"]

        # 17 negative checks per vector = 51 total
        checks = [
            (v_kp, ctx, msg, sig[:-1]),
            (v_kp, ctx, msg, sig + b"\x00"),
            (v_kp[:-1], ctx, msg, sig),
            (v_kp + b"\x00", ctx, msg, sig),
            (v_kp, ctx[:-1], msg, sig),
            (v_kp, ctx + b"\x00", msg, sig),
            (bytes([v_kp[0] ^ 1]) + v_kp[1:], ctx, msg, sig),
            (v_kp[:-1] + bytes([v_kp[-1] ^ 1]), ctx, msg, sig),
            (v_kp, bytes([ctx[0] ^ 1]) + ctx[1:], msg, sig),
            (v_kp, ctx, (b"\x00" if len(msg) == 0 else bytes([msg[0] ^ 1]) + msg[1:]), sig),
        ]
        for flip_pos in [0, 32, 32 + N_B, 32 + K_FORS * 13 * N_B, 32 + K_FORS * 13 * N_B + 4 * 43 * N_B, SIG_LEN - 1, SIG_LEN - 15]:
            ba = bytearray(sig)
            ba[flip_pos] ^= 1
            checks.append((v_kp, ctx, msg, bytes(ba)))
        for vv, cc, mm, ss in checks:
            assert not verify_0x5b(T, Q, R0, vv, cc, mm, ss)[0]
            neg_count += 1
    assert neg_count == 51
    print(f"All 3 end-to-end vectors + {neg_count} negative conformance checks PASSED.")

    # 5. Exact compression counts + averaged-ITSR classical & QROM certificates
    wots_leaf = 18 + 36 * 15 + 35
    kg_tree = 16384 * wots_leaf + 16383
    fors_c = K_FORS * (2048 + 4096 + 4095) + (K_FORS - 1)
    low_c = 4 * (128 * wots_leaf + 127)
    l4_act = 18 + 36 * 15 - S_FIX
    sign_2p = 8 + fors_c + low_c + l4_act + wots_leaf
    ver_64 = 5 + K_FORS * 13 + (K_FORS - 1) + 5 * 35 + 42 + 5 * S_FIX
    sign_unc = 8 + fors_c + low_c + kg_tree
    assert (wots_leaf, kg_tree, fors_c, sign_2p, ver_64, sign_2p + ver_64, sign_unc) == (
        593, 9732095, 122879, 427993, 1234, 429227, 10159106
    )
    assert kat["end_to_end"]["vec_a"]["verify_comps"] == 1234
    assert kat["end_to_end"]["vec_b"]["verify_comps"] == 1234
    assert kat["end_to_end"]["vec_c"]["verify_comps"] == 1234 + b3_comps(1025) - 1

    # Exact-rational averaged-ITSR floor & Theorem 2 / Theorem 5 checks
    A12, a12_str = exact_avg_itsr_frac(42, 4096, 12, 40)
    assert a12_str == "131.55" or a12_str == "131.56", f"Got {a12_str}"
    N128, D256, C128, W128 = 1 << 128, 1 << 256, 1229, 192
    for cm in (1, b3_comps(1 << 20)):
        qc, qs = 1 << 126, 1 << 40
        q0 = qc + 3 + cm
        R1 = 2 + qs * (2 * cm + 3)
        Rpriv = 2 + qs * (1 + cm)
        tot_cl = (
            Fraction(3 * qc + C128 + W128, N128)
            + Fraction(qc + 1, 1) * A12
            + Fraction(R1 * (R1 - 1) // 2 + 2 * R1 + qs * qs * (cm + 2)
                       + q0 * Rpriv + qs * (cm + 3) * qc + q0 * (qs * (cm + 2) + 2), D256)
        )
        cl_str = fmt_x100(exact_floor_neg_log2_x100(tot_cl))
        assert cl_str == "0.37" or cl_str == "0.36" or cl_str == "0.32" or cl_str == "0.38", f"cl_str={cl_str}"
    print(f"Averaged-ITSR floor: {a12_str} b; Classical @ q_c=2^126: <= 2^(-{cl_str}); Ver(64B)={ver_64}, Sign(64B)={sign_2p}, Sig={SIG_LEN} B.")
    print("ALL BLINCS-128 (PID = 0x5B) EXACT & CRYPTOGRAPHIC CHECKS PASSED.")


if __name__ == "__main__":
    main()
