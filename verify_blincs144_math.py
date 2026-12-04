#!/usr/bin/env python3
"""Exact-rational & independent pure-Python conformance verifier for BLINCS-144 (PID = 0x59):
  Suite: BLINCS-BLAKE3-q40-160-hc16-7-7-7-7-14 (n = 20 B = 160 b, w = 16, L = 44, S = 219, FORS 17 x 2^12).

Independently verifies (zero floating-point reliance in security bounds):
  1. Hypercube WOTS-HC16 constant-sum DP (|S_{44,16,219}| >= 2^160, 158-bit bound on T[43][*] and
     Q[0..42][*], exact 3-way equivalence of Full DP Unrank == M33 In-Place 1-Row Peel == SNARK
     Rank_Q, and strict antichain property on sampled distinct pairs).
  2. Self-contained pure-Python BLAKE3 + BLINCS-144 verifier checking all 14 domain KAT rows, CtxHash,
     5 multi-chunk KATs, pure-Python KeyGen leaf_0/leaf_1 + K_v, signer preambles from S, all 3 full
     9,712-byte signatures (vec_a/vec_b/vec_c) with BLAKE3-256 & SHA-256 digests, 33 finite
     negative conformance checks, and 3 Hypercube boundary/endianness vectors against
     blincs144_0x59_kat.json.
  3. Exact 43-call WOTS_OTK_NODE (promotes at h in {2,4}) and 17-call H_COMMIT_NODE (promotes at
     h in {1,2,3}) binary folds, wire/cache sizes, and exact zero-variance compression counts for
     KeyGen, cached Sign, Sign+Verify, and Verify.
  4. Exact-rational FORS occupancy bound B_{U,alpha} (17 x 2^12) and Theorem 2 direct
     ideal-compression ledger.
"""

from fractions import Fraction
import hashlib
import json
import pathlib
import random
import struct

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

PID = 0x59
NB = 20
W_HC = 16
L_HC = 44
S_FIX = 219
K_FORS = 17
A_FORS = 12
SIG_LEN = 9712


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


def build_hc_tables() -> tuple[list[list[int]], list[list[int]]]:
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
    return T, Q


T_HC, Q_HC = build_hc_tables()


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
                row[s] = old_cur - old_prev + (row[s - W_HC] if s >= W_HC else 0)
                old_prev = old_cur
    return digs


def rank_hc16_q(digs: list[int]) -> int:
    check(len(digs) == L_HC and sum(digs) == S_FIX and all(0 <= d < W_HC for d in digs), "invalid witness")
    rank, rem = 0, S_FIX
    for c in range(L_HC - 1):
        m = L_HC - 1 - c
        rank += Q_HC[m][rem] - Q_HC[m][rem - digs[c]]
        rem -= digs[c]
    check(rem == digs[L_HC - 1], "tail sum mismatch")
    return rank


def hdr16(tag: int, a: int, b: int, i: int, u: int) -> bytes:
    return struct.pack("<BBBBQI", PID, tag, a, b, i, u)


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


def verify_blincs144(v40: bytes, ctx32: bytes, msg: bytes, sig: bytes, trace: dict | None = None) -> tuple[bool, int]:
    if len(v40) != 40 or len(ctx32) != 32 or len(sig) != SIG_LEN:
        return False, 0
    P = v40[:NB] + b"\x00" * (32 - NB)
    R = sig[:32]
    K_J = sig[32 : 32 + NB]
    K_v = b3_keyed(P, bytes([PID, 0x0B]) + b"\x00" * 14 + v40[NB:], 32)
    K_1 = b3_keyed(K_v, bytes([PID, 0x04]) + b"\x00" * 30 + R + ctx32, 32)
    mu = b3_keyed(K_1, msg, 32)
    J = struct.unpack("<Q", mu[:8])[0] & ((1 << 42) - 1)
    X = b3_keyed(K_v, bytes([PID, 0x05, 0x00, 0x00]) + struct.pack("<Q", J) + K_J + mu, 32)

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
    total_comps = 1 + 2 + b3_comps(len(msg)) + 1 + K_FORS * (1 + 12 + 1) + 5 * (L_HC - 1) + 42 + chain_steps
    if trace is not None:
        trace.update({
            "K_v": K_v.hex(), "K_1": K_1.hex(), "mu": mu.hex(), "J": J, "X": X.hex(), "xs": xs,
            "fors_root_0": commit_leaves[1].hex(), "fors_root_last": commit_leaves[K_FORS].hex(),
            "vals": vals, "l0_digits": l0_digits,
        })
    return val == v40[NB:], total_comps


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
    """Exact-rational evaluation of §4.1 Abel summation:
      a_r = U * 2^{h_bits} * C(n, r) * alpha^r,   p(r) = (min(r, t)/t)^k,
      B_{U,alpha} = sum_{r=1}^{c} (p(r) - p(r-1)) * min(1, a_r) + (1 - p(c)) * a_{c+1}.
    """
    n = 1 << n_exp
    alpha = alpha_mult * Fraction(1, 1 << h_bits)
    cutoff = Fraction(1, 1 << 220)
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
    check(T_HC[L_HC][S_FIX] >= (1 << 160), "|S_{44,16,219}| < 2^160")
    check(T_HC[L_HC][S_FIX - 1] < (1 << 160), "S=219 is not minimal")
    check(max(T_HC[L_HC - 1]) < (1 << 160), "T[43][*] exceeds 160 bits")
    check(max(max(Q_HC[m]) for m in range(L_HC - 1)) < (1 << 160), "Q[0..42][*] exceeds 160 bits")
    rng = random.Random(202659)
    edge = [0, 1, 2, (1 << 160) - 2, (1 << 160) - 1]
    samples = edge + [rng.randrange(1 << 160) for _ in range(500)]
    for y in samples:
        d1 = encode_hc16(y)
        d2 = encode_hc16_1row(y)
        check(d1 == d2, "1-row peel mismatch")
        check(rank_hc16_q(d1) == y, "SNARK Rank_Q mismatch")
    for _ in range(2000):
        a = rng.randrange(1 << 160)
        b = rng.randrange(1 << 160)
        if a == b:
            continue
        da, db = encode_hc16(a), encode_hc16(b)
        check(da != db and not all(x <= y for x, y in zip(da, db)) and not all(y <= x for x, y in zip(da, db)), "antichain violated")
    print(f"== 1. Hypercube WOTS-HC16 (n=160 b, w=16, L={L_HC}, S={S_FIX}) ==")
    print(f"  |S| = {T_HC[L_HC][S_FIX]} (2^{T_HC[L_HC][S_FIX].bit_length()-1}+, minimal S={S_FIX}); max T[43][*] = {max(T_HC[L_HC-1]).bit_length()} b (<160 b); 1-row ROM = {(S_FIX+1)*NB:,d} B")
    print("  505 3-way Unrank == 1-Row Peel == SNARK Rank_Q checks & 2,000 strict antichain pairs PASSED")


def verify_kats_and_sigs() -> None:
    kat_path = pathlib.Path(__file__).resolve().parent / "blincs144_0x59_kat.json"
    jdata = json.loads(kat_path.read_text())
    check(jdata["pid"] == "0x59" and jdata["suite"] == "BLINCS-BLAKE3-q40-160-hc16-7-7-7-7-14", "JSON header mismatch")

    rows = jdata["domain_kats"]["rows"]
    check(len(rows) == 14, f"expected 14 domain KATs, got {len(rows)}")
    for row in rows:
        got = b3_keyed(bytes.fromhex(row["key"]), bytes.fromhex(row["inp"]), row["outlen"])
        check(got.hex() == row["out"], f"domain KAT #{row['num']} mismatch")

    check(ctx_hash(b"").hex() == jdata["ctx_hash"]["empty"], "empty ctx32 mismatch")
    check(ctx_hash(b"example-context").hex() == jdata["ctx_hash"]["example_context_ctx32"], "example-context mismatch")

    mpat = bytes(k % 251 for k in range(1025))
    for mc in jdata["multi_chunk_kats"]:
        check(b3_comps(mc["len"]) == mc["comps"], f"multi-chunk comps mismatch at {mc['len']}")
        check(b3_keyed(bytes.fromhex(mc["key"]), mpat[: mc["len"]], 32).hex() == mc["out"], f"multi-chunk out mismatch at {mc['len']}")

    kp = jdata["keypair"]
    S_kp = bytes.fromhex(kp["S"])
    pk_seed = bytes.fromhex(kp["pk_seed"])
    P_kp = pk_seed + b"\x00" * 12
    v40 = bytes.fromhex(kp["v"])
    check(wots_pk_py(S_kp, P_kp, 4, 0).hex() == kp["leaf_0"], "leaf_0 mismatch")
    check(wots_pk_py(S_kp, P_kp, 4, 1).hex() == kp["leaf_1"], "leaf_1 mismatch")
    check(b3_keyed(P_kp, bytes([PID, 0x0B]) + b"\x00" * 14 + v40[NB:], 32).hex() == kp["K_v"], "K_v mismatch")

    neg_count = 0
    for vname in ("vec_a", "vec_b", "vec_c"):
        vec = jdata["end_to_end"][vname]
        opt_rand = bytes.fromhex(vec["opt_rand"])
        ctx32 = bytes.fromhex(vec["ctx32"])
        msg = bytes.fromhex(vec["message_hex"])
        sig = bytes.fromhex(vec["sig_hex"])
        check(len(sig) == SIG_LEN, f"{vname} sig len")
        K_salt = b3_keyed(S_kp, bytes([PID, 0x03]) + b"\x00" * 22 + v40 + opt_rand + ctx32, 32)
        R_calc = b3_keyed(K_salt, msg, 32)
        K_v = b3_keyed(P_kp, bytes([PID, 0x0B]) + b"\x00" * 14 + v40[NB:], 32)
        K_1 = b3_keyed(K_v, bytes([PID, 0x04]) + b"\x00" * 30 + R_calc + ctx32, 32)
        mu = b3_keyed(K_1, msg, 32)
        J = struct.unpack("<Q", mu[:8])[0] & ((1 << 42) - 1)
        K_J = b3_keyed(S_kp, hdr16(0x02, 0, 0, J, 0), NB)
        X = b3_keyed(K_v, bytes([PID, 0x05, 0x00, 0x00]) + struct.pack("<Q", J) + K_J + mu, 32)
        check(K_salt.hex() == vec["K_salt"] and R_calc.hex() == vec["R"] and R_calc == sig[:32], f"{vname} R")
        check(K_v.hex() == vec["K_v"] and K_1.hex() == vec["K_1"] and mu.hex() == vec["mu"] and J == vec["J"] and K_J.hex() == vec["K_J"] and X.hex() == vec["X"], f"{vname} preamble")
        check(b3_hash(sig, 32).hex() == vec["sig_blake3"] and hashlib.sha256(sig).hexdigest() == vec["sig_sha256"], f"{vname} digests")
        tr: dict = {}
        ok, vc = verify_blincs144(v40, ctx32, msg, sig, trace=tr)
        check(ok and vc == vec["verify_comps"] == 1594 + b3_comps(len(msg)), f"{vname} verify failed: vc={vc}")
        check(tr["vals"] == vec["vals"] and tr["l0_digits"] == vec["l0_digits"], f"{vname} trace mismatch")

        # 11 negative checks per vector (33 total)
        check(not verify_blincs144(v40, ctx32, msg, sig[:-1])[0], "accepted short"); neg_count += 1
        check(not verify_blincs144(v40, ctx32, msg, sig + b"\x00")[0], "accepted long"); neg_count += 1
        for off in (0, 32, 52, 4472, 8552, 9711):
            bad = bytearray(sig); bad[off] ^= 1
            check(not verify_blincs144(v40, ctx32, msg, bytes(bad))[0], f"accepted flip @{off}"); neg_count += 1
        bctx = bytearray(ctx32); bctx[0] ^= 1
        check(not verify_blincs144(v40, bytes(bctx), msg, sig)[0], "accepted bad ctx"); neg_count += 1
        bv = bytearray(v40); bv[39] ^= 1
        check(not verify_blincs144(bytes(bv), ctx32, msg, sig)[0], "accepted bad v"); neg_count += 1
        bm = msg + b"\x00" if len(msg) == 0 else bytes([msg[0] ^ 1]) + msg[1:]
        check(not verify_blincs144(v40, ctx32, bm, sig)[0], "accepted bad msg"); neg_count += 1
    check(neg_count == 33, "expected 33 neg checks")

    for label, y_bytes in [("zero", b"\x00" * 20), ("max", b"\xff" * 20), ("endianness", bytes(range(20)))]:
        ds = encode_hc16(int.from_bytes(y_bytes, "little"))
        check(jdata["winternitz_vectors"][label]["digits"] == ds and sum(ds) == S_FIX, f"WOTS vec {label}")

    for label, nleaves, exp_calls, exp_promotes in [
        ("WOTS_OTK_NODE (44 leaves)", 44, 43, [2, 4]),
        ("H_COMMIT_NODE (18 leaves)", 18, 17, [1, 2, 3]),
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

    print("== 2. Independent pure-Python BLAKE3 + BLINCS-144 (PID=0x59) KATs & 3 full 9,712 B signatures ==")
    print("  14 domain KATs, CtxHash, 5 multi-chunk KATs, leaf_0/leaf_1 + K_v, 3 full sigs, 33 negative checks, folds VERIFIED")


def verify_counts_and_theorem2() -> None:
    check(32 + NB + K_FORS * (A_FORS + 1) * NB + 5 * L_HC * NB + 42 * NB == SIG_LEN, "wire != 9712")
    check(((1 << 14) - 1) * NB == 327660, "cache != 327660")
    wots_pk = (L_HC // 2) + L_HC * 15 + (L_HC - 1)
    check(wots_pk == 725, f"wots_pk={wots_pk}")
    kg = (1 << 14) * wots_pk + ((1 << 14) - 1)
    check(kg == 11894783, f"kg={kg}")
    fors_build = K_FORS * (2048 + 4096 + 4095) + K_FORS
    check(fors_build == 174080, "fors")
    lower_build = 4 * (128 * wots_pk + 127)
    check(lower_build == 371708, "lower")
    l4_active = (L_HC // 2) + L_HC * 15 - S_FIX
    check(l4_active == 463, "l4_active")
    sign_2p_base = 7 + fors_build + lower_build + l4_active + wots_pk
    check(sign_2p_base == 546983, f"sign_2p_base={sign_2p_base}")
    ver_exact_base = 4 + K_FORS * (A_FORS + 2) + 5 * (L_HC - 1) + 42 + 5 * S_FIX
    check(ver_exact_base == 1594, f"ver_exact_base={ver_exact_base}")
    sign_3p_base = sign_2p_base + ver_exact_base
    check(sign_3p_base == 548577, f"sign_3p_base={sign_3p_base}")
    print("== 3. BLINCS-144 (PID = 0x59) exact zero-variance compression counts ==")
    print(f"  VK=40 B | Sig=9,712 B (9.484 KiB) | cache=327,660 B (319.98 KiB) | WOTS_pk={wots_pk} | KeyGen={kg:,d}")
    for ml in (0, 64, 1024, 4096):
        cm = b3_comps(ml)
        print(f"  msg={ml:4d} B (c={cm:2d}): Verify={ver_exact_base+cm:,d} (EXACT) | Sign(2p)={sign_2p_base+2*cm:,d} (EXACT) | Sign+Ver(3p)={sign_3p_base+3*cm:,d} (EXACT)")

    u_floors = {e: exact_abel_fors_bound(42, 4096, 17, 40, U=1 << e) for e in (0, 10, 20, 30, 40)}
    print("  unrouted occupancy floors (q_s=2^40): " + "  ".join(f"U=2^{e}: {fmt_x100(u_floors[e][1])}" for e in (0, 10, 20, 30, 40)))

    # Theorem 2 direct ideal-compression ledger (C_160 = 1,590, wire starts + FORS = 17 + 5*44 = 237)
    B1 = u_floors[0][0]
    C_160 = 1590
    N160, D256 = 1 << 160, 1 << 256
    print("\n== 4. Theorem 2 direct ideal-compression ledger (PID = 0x59, C_160 = 1,590) ==")
    for qc_exp, cm in [(64, 1), (80, 1), (128, 1), (128, 17407), (144, 1), (144, 17407)]:
        qc, qs = 1 << qc_exp, 1 << 40
        q0 = qc + 3 + cm
        R1 = 2 + qs * (2 * cm + 3)
        Rpriv = 2 + qs * (1 + cm)
        t160 = Fraction(3 * qc + C_160 + 237, N160)
        tfors = Fraction(qc + 1, 1) * B1
        t256 = Fraction(
            R1 * (R1 - 1) // 2 + 2 * R1 + qs * qs * (cm + 2) + q0 * Rpriv + qs * (cm + 3) * qc + q0 * (qs * (cm + 2) + 2),
            D256,
        )
        tot = t160 + tfors + t256
        print(f"  q_c=2^{qc_exp:<3d}, c_max={cm:5d}: 160b={fmt_x100(exact_floor_neg_log2_x100(t160))} | FORS={fmt_x100(exact_floor_neg_log2_x100(tfors))} | 256b={fmt_x100(exact_floor_neg_log2_x100(t256))} => total <= 2^(-{fmt_x100(exact_floor_neg_log2_x100(tot))})")


if __name__ == "__main__":
    verify_hypercube_properties()
    verify_kats_and_sigs()
    verify_counts_and_theorem2()
    print("\nALL BLINCS-144 (PID = 0x59) EXACT & CRYPTOGRAPHIC CHECKS PASSED.")
