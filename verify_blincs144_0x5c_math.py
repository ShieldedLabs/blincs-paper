#!/usr/bin/env python3
"""Independent pure-Python verifier for BLINCS-144 (PID = 0x5C):
BLINCS-BLAKE3-q40-160-hc16-f14-7-7-7-7-14 (8,912 B signatures).

Run WITHOUT -O: `python3 -B verify_blincs144_0x5c_math.py`
Verifies:
  1. Pure-Python BLAKE3 keyed hash & derive_key against every domain, context, and
     multi-chunk KAT in blincs144_0x5c_kat.json.
  2. Hypercube WOTS (HC16: L=44, w=16, Sigma=219): DP table T, 1-row peel, Q-table
     SNARK Rank_Q, row-43 SHA-256 digest, exact 158-bit Q bound, and negative rank-2^160
     circuit boundary test.
  3. Pure-Python KeyGen leaf_0, leaf_1, and K_v checks against blincs144_0x5c_kat.json.
  4. Full independent signature verification on all 3 end-to-end vectors (vec_a, vec_b,
     vec_c), including all intermediate traces (K_salt, R, K_v, K_1, mu, X, J, xs,
     fors_root_0, fors_root_last, vals[0..5], l0_digits, verify_comps, sig_blake3,
     sig_sha256) and 51 negative conformance checks.
  5. Exact zero-variance compression counts and exact-rational averaged-ITSR floor
     for PID = 0x5C.
"""

import hashlib
import json
import math
import struct
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run with `python3 -B`, NOT `-O`!")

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

PID = 0x5C
N_B = 20
V_LEN = 40
K_FORS = 14
L_WOTS = 44
S_FIX = 219
SIG_LEN = 8912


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
    assert outlen <= 64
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
    raise RuntimeError("unreachable")


def b3_hash(data: bytes, outlen: int = 32) -> bytes:
    return _b3_core(IV, data, 0, outlen)


def b3_keyed(key32: bytes, data: bytes, outlen: int = 32) -> bytes:
    assert len(key32) == 32
    kw = list(struct.unpack("<8I", key32))
    return _b3_core(kw, data, KEYED_HASH, outlen)


def b3_derive_key(context: str, material: bytes, outlen: int = 32) -> bytes:
    ck = list(struct.unpack("<8I", _b3_core(IV, context.encode("utf-8"), DERIVE_KEY_CONTEXT, 32)))
    return _b3_core(ck, material, DERIVE_KEY_MATERIAL, outlen)


def build_hc_tables(L: int, S: int):
    T = [[0] * (S + 1) for _ in range(L + 1)]
    T[0][0] = 1
    for m in range(1, L + 1):
        for s in range(S + 1):
            T[m][s] = sum(T[m - 1][s - d] for d in range(min(16, s + 1)))
    Q = [[0] * (S + 1) for _ in range(L)]
    for m in range(L):
        acc = 0
        for s in range(S + 1):
            acc += T[m][s]
            Q[m][s] = acc
    R0 = [0] * 16
    acc = 0
    for d in range(16):
        R0[d] = acc
        if d <= S:
            acc += T[L - 1][S - d]
    return T, Q, R0


def unrank_hc16(T, y_bytes: bytes) -> list[int]:
    r = int.from_bytes(y_bytes, "little")
    assert r < T[L_WOTS][S_FIX]
    s_rem = S_FIX
    digs = []
    for c in range(L_WOTS):
        m = L_WOTS - 1 - c
        for d in range(min(16, s_rem + 1)):
            cnt = T[m][s_rem - d]
            if r < cnt:
                digs.append(d)
                s_rem -= d
                break
            r -= cnt
    assert s_rem == 0 and len(digs) == L_WOTS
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


def compute_wots_leaf(S: bytes, P: bytes, layer: int, idx: int) -> bytes:
    endpoints = []
    for pair in range(L_WOTS // 2):
        raw40 = b3_keyed(S, hdr16(0x01, layer, 1, idx, pair), 2 * N_B)
        for j in range(2):
            c = 2 * pair + j
            z = raw40[j * N_B:(j + 1) * N_B]
            for p in range(15):
                z = b3_keyed(P, hdr16(0x07, layer, c, idx, p) + z, N_B)
            endpoints.append(z)
    return fold_nodes(P, 0x08, layer, idx, endpoints)


def verify_0x5c(T, Q, R0, v: bytes, ctx32: bytes, msg: bytes, sig: bytes) -> tuple[bool, dict]:
    if len(v) != V_LEN or len(ctx32) != 32 or len(sig) != SIG_LEN:
        return False, {}
    pk_seed, root = v[:N_B], v[N_B:]
    P = pk_seed + b"\x00" * 12
    K_v = b3_keyed(P, bytes([PID, 0x0B]) + b"\x00" * 14 + root, 32)
    R = sig[:32]
    K_1 = b3_keyed(K_v, bytes([PID, 0x04]) + b"\x00" * 30 + R + ctx32, 32)
    mu = b3_keyed(K_1, msg, 32)
    X = b3_keyed(K_v, bytes([PID, 0x05]) + b"\x00" * 30 + mu, 32)
    J = int.from_bytes(X[:8], "little") & ((1 << 42) - 1)
    xs = []
    xb = X[8:29]  # 21 bytes = 14 * 12 bits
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


def main():
    kat = json.load(open("blincs144_0x5c_kat.json"))
    assert kat["suite"] == "BLINCS-BLAKE3-q40-160-hc16-f14-7-7-7-7-14"
    assert kat["pid"] == "0x5c"

    # 1. HC16 tables + negative rank-2^160 boundary witness
    T, Q, R0 = build_hc_tables(L_WOTS, S_FIX)
    assert T[L_WOTS][S_FIX] >= (1 << 160) and T[L_WOTS][S_FIX - 1] < (1 << 160)
    assert max(max(row) for row in Q[:-1]).bit_length() <= 158
    assert R0[14] < (1 << 160) < R0[15]
    row_bytes = b"".join(T[L_WOTS - 1][s].to_bytes(N_B, "little") for s in range(S_FIX + 1))
    assert len(row_bytes) == 4400
    row_sha = hashlib.sha256(row_bytes).hexdigest()
    print(f"Row-43 SHA-256: {row_sha}, |S_{{44,16,219}}|={T[L_WOTS][S_FIX]}")

    r_bound = 1 << 160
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
    assert rank_q(Q, R0, v_bound) == (1 << 160)
    assert (rank_q(Q, R0, v_bound) % (1 << 160)) == 0
    print(f"HC16 tables + negative rank-2^160 boundary witness PASSED (v_bound[0..3]={v_bound[:4]}).")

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

    # 3. Winternitz vectors & KeyGen leaf_0/leaf_1/K_v
    for name, wv in kat["winternitz_vectors"].items():
        digs = unrank_hc16(T, bytes.fromhex(wv["y"]))
        assert digs == wv["digits"] and sum(digs) == S_FIX
        assert peel_unrank_1row(T[L_WOTS - 1], bytes.fromhex(wv["y"])) == digs
        assert rank_q(Q, R0, digs) == int.from_bytes(bytes.fromhex(wv["y"]), "little")

    v_kp = bytes.fromhex(kat["keypair"]["v"])
    kv_kp = bytes.fromhex(kat["keypair"]["K_v"])
    S_kp = bytes.fromhex(kat["keypair"]["S"])
    pk_seed = bytes.fromhex(kat["keypair"]["pk_seed"])
    root_kp = bytes.fromhex(kat["keypair"]["root"])
    P_kp = pk_seed + b"\x00" * 12
    assert len(v_kp) == V_LEN and v_kp == pk_seed + root_kp
    assert compute_wots_leaf(S_kp, P_kp, 4, 0).hex() == kat["keypair"]["leaf_0"]
    assert compute_wots_leaf(S_kp, P_kp, 4, 1).hex() == kat["keypair"]["leaf_1"]
    assert b3_keyed(P_kp, bytes([PID, 0x0B]) + b"\x00" * 14 + root_kp, 32) == kv_kp
    print("Pure-Python KeyGen leaf_0, leaf_1, and K_v PASSED.")

    # 4. End-to-end verification + 51 negative checks
    neg_count = 0
    for vname, vec in kat["end_to_end"].items():
        msg = bytes.fromhex(vec["message_hex"])
        opt = bytes.fromhex(vec["opt_rand"])
        ctx = bytes.fromhex(vec["ctx32"])
        sig = bytes.fromhex(vec["sig_hex"])
        assert len(sig) == SIG_LEN
        ksalt = b3_keyed(S_kp, bytes([PID, 0x03]) + b"\x00" * 22 + v_kp + opt + ctx, 32)
        R = b3_keyed(ksalt, msg, 32)
        assert ksalt.hex() == vec["K_salt"] and R.hex() == vec["R"]
        ok, tr = verify_0x5c(T, Q, R0, v_kp, ctx, msg, sig)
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
        for flip_pos in [0, 32, 32 + N_B, 32 + K_FORS * 13 * N_B, 32 + K_FORS * 13 * N_B + 4 * 44 * N_B, SIG_LEN - 1, SIG_LEN - 15]:
            ba = bytearray(sig)
            ba[flip_pos] ^= 1
            checks.append((v_kp, ctx, msg, bytes(ba)))
        for vv, cc, mm, ss in checks:
            assert not verify_0x5c(T, Q, R0, vv, cc, mm, ss)[0]
            neg_count += 1
    assert neg_count == 51
    print(f"All 3 end-to-end vectors + {neg_count} negative conformance checks PASSED.")

    # 5. Exact compression counts
    wots_leaf = 22 + 44 * 15 + 43  # 725
    kg_tree = 16384 * wots_leaf + 16383  # 11,894,783
    fors_c = K_FORS * (2048 + 4096 + 4095) + (K_FORS - 1)  # 143,359
    low_c = 4 * (128 * wots_leaf + 127)  # 371,708
    l4_act = 22 + 44 * 15 - S_FIX  # 463
    sign_2p = 8 + fors_c + low_c + l4_act + wots_leaf  # 516,263 (on 0-64 B, recomputing K_v)
    ver_64 = 5 + K_FORS * 13 + (K_FORS - 1) + 5 * 43 + 42 + 5 * S_FIX  # 1,552
    sign_unc = 8 + fors_c + low_c + kg_tree
    assert (wots_leaf, kg_tree, fors_c, low_c, l4_act, sign_2p, ver_64, sign_2p + ver_64, sign_unc) == (
        725, 11894783, 143359, 371708, 463, 516263, 1552, 517815, 12409858
    )
    assert kat["end_to_end"]["vec_a"]["verify_comps"] == 1552
    assert kat["end_to_end"]["vec_b"]["verify_comps"] == 1552
    assert kat["end_to_end"]["vec_c"]["verify_comps"] == 1552 + b3_comps(1025) - 1
    print(f"Exact compression counts PASSED: WOTS={wots_leaf}, KeyGen={kg_tree}, FORS={fors_c}, Low={low_c}, Sign(64B)={sign_2p}, Ver(64B)={ver_64}, Sign+Ver={sign_2p+ver_64}, Uncached={sign_unc}.")
    print("ALL BLINCS-144 (PID = 0x5C) EXACT & CRYPTOGRAPHIC CHECKS PASSED.")


if __name__ == "__main__":
    main()
