#!/usr/bin/env python3
"""Arithmetic upper-enclosure verification for BLINCS-144 (PID = 0x59, n = 160 b, w = 16, L = 44, S = 219, FORS 17x2^12):
- Theorem 5 (ideal compression QROM, classical signing, sharp & 3-term summary bounds),
- Appendix C Theorem C.1 (multi-user adaptive corruptions, sharp & 3-term summary bounds),
- Appendix D Theorem D.3 (single-user AI-QROM sample evaluations).
Checks exact rational inequalities only; does not simulate oracle games.
"""
from fractions import Fraction as F
from math import isqrt, comb
from functools import cache
from verify_blincs144_math import exact_abel_fors_bound, exact_floor_neg_log2_x100, fmt_x100, check

N, D = 2**160, 2**256
C = 1590  # exact designated public 160-bit tree compressions (06..0A) in Verify


def sqrt_up(x: F, precision=448) -> F:
    x = F(x)
    scale = 1 << precision
    num = x.numerator * scale**2
    den = x.denominator
    k = isqrt(num // den)
    k += k * k * den != num
    check(k * k * den >= num and (k == 0 or (k - 1)**2 * den < num), 'sqrt enclosure')
    return F(k, scale)


@cache
def occupancy(n_exp, U):
    return exact_abel_fors_bound(42, 4096, 17, n_exp, U)[0]


def upper(U, n_exp, s, Q, c_max):
    check(1 <= U and 0 <= s <= U * (1 << n_exp) and Q >= 0 and c_max >= 1, 'caps')
    q = Q + 1594 + c_max
    q0 = Q + 3 + c_max
    R_priv = 2 * U + s * (1 + c_max)
    R_res = 3 * U + s * (2 * c_max + 3)
    B = occupancy(n_exp, U)
    a = F(comb(U, 2), N)
    b = F(comb(R_res, 2) + U * R_res + s * s * (c_max + 2), D)
    L_msg = F(4 * q0 * q0 * (s * (c_max + 2) + 2 * U), D)
    L = F(4 * q * q, N) + (2 * q + sqrt_up(F(C)))**2 / N + 4 * q * q * B + L_msg
    e0 = 2 * s * (6 + 2 * c_max) * sqrt_up(F(Q, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0)**2)


def upper_short(U, n_exp, s, Q, c_max):
    check(1 <= U and 0 <= s <= U * (1 << n_exp) and Q >= 0 and c_max >= 1, 'caps')
    q = Q + 1594 + c_max
    q0 = Q + 3 + c_max
    R = 3 * U + s * (2 * c_max + 3)
    B = occupancy(n_exp, U)
    return min(
        F(1),
        F(comb(U, 2) + 10 * q * q, N)
        + 5 * q * q * B
        + F(2 * R * R + 64 * q0 * q0 * R + 144 * R * R * Q, D),
    )


def upper_corr(U, n_exp, s, Q, c_max):
    check(1 <= U and 0 <= s <= U * (1 << n_exp) and Q >= 0 and c_max >= 1, 'caps')
    q = Q + 1594 + c_max
    q0 = Q + 3 + c_max
    R_priv = 2 * U + s * (1 + c_max)
    R_res = 3 * U + s * (2 * c_max + 3)
    B = occupancy(n_exp, U)
    a = F(comb(U, 2), N)
    b = F(comb(R_res, 2) + U * R_res + s * s * (c_max + 2), D)
    L_msg = F(4 * q0 * q0 * (R_res + U), D)
    L_hid = (2 * q + sqrt_up(F(C)))**2 / N
    L = F(4 * q * q, N) + L_hid + 4 * q * q * B + L_msg
    e0 = 2 * s * (6 + 2 * c_max) * sqrt_up(F(Q, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    return min(F(1), a + (sqrt_up(min(F(1), L + b)) + e0)**2)


def upper_corr_short(U, n_exp, s, Q, c_max):
    return upper_short(U, n_exp, s, Q, c_max)


def ai_qrom_single(S_adv, n_exp, s, Q, c_max):
    r = max(1, S_adv)
    check(r <= N // 2 and 0 <= s <= (1 << n_exp) and Q >= 0 and c_max >= 1, 'ai-qrom caps')
    q = Q + 1594 + c_max
    q0 = Q + 3 + c_max
    R_priv = 2 + s * (1 + c_max)
    R_res = 3 + s * (2 * c_max + 3)
    B = occupancy(n_exp, 1)
    M_prev = (r - 1) * (q + R_res + 1)
    K_prev = (r - 1) * (q + 11894784 + s * (548577 + 3 * c_max))
    delta_seed = F((r - 1) * (q + R_res), N - (r - 1))
    delta_kv = F(M_prev, D)
    b = F(comb(R_res, 2) + R_res + s * s * (c_max + 2), D)
    m_j = s * (c_max + 2) + 2
    eta0 = F(K_prev * s * (c_max + 2), D) + F(K_prev, N - (r - 1)) + F(K_prev, D)
    p_msg = min(F(1), (sqrt_up(min(F(1), eta0)) + q0 * sqrt_up(F(10 * m_j, D)) + sqrt_up(F(1, D)))**2)
    L = F(4 * q * q, N) + (2 * q + sqrt_up(F(C)))**2 / N + 4 * q * q * B + p_msg
    e0 = 2 * (2 + s * (6 + 2 * c_max)) * sqrt_up(F(Q + M_prev, D)) + 2 * q0 * sqrt_up(F(R_priv, D))
    p_clean = min(F(1), (sqrt_up(min(F(1), L + b)) + e0)**2)
    p_j = min(F(1), (sqrt_up(p_clean) + sqrt_up(min(F(1), delta_seed)) + sqrt_up(min(F(1), delta_kv)))**2)
    return min(F(1), F(r - 1, N) + 2 * p_j)


def fmt_prob(p: F) -> str:
    return '1 (vacuous)' if p >= 1 else '2^(-' + fmt_x100(exact_floor_neg_log2_x100(p)) + ')'


if __name__ == '__main__':
    check(C * 256 < 1595 * 1595, 'sqrt(C) < q/16 for all q >= 1595')
    check(F(7, 6) * (4 + (2 + F(1, 16))**2) < 10, '1/N coefficient < 10')
    check(F(7, 6) * 4 < 5, 'B coefficient < 5')
    check(F(7, 6) * (F(1, 2) + F(1, 3) + F(3, 25)) == F(1001, 900) and F(1001, 900) < 2, 'R^2 coefficient < 2')
    check(F(7, 6) * 4 + 56 < 64, 'Thm 5 q0^2 R coefficient < 64')
    check(F(7, 6) * 4 * F(4, 3) + 56 < 64, 'Thm C.1 q0^2 R coefficient < 64')
    check(56 * F(64, 25) < 144, 'R^2 Q coefficient < 144')

    print('=== Theorem 5 & Appendix C (BLINCS-144, PID = 0x59, n = 160 b, w=16 L=44 S=219) ===')
    cases = [
        (1, 40, 2**40, 0, 1),
        (1, 40, 2**40, 2**40, 1),
        (1, 40, 2**40, 2**40, 17407),
        (1, 40, 2**40, 2**48, 1),
        (1, 40, 2**40, 2**60, 1),
        (1, 40, 2**40, 2**64, 1),
        (1, 40, 2**40, 2**70, 1),
        (1024, 40, 2**50, 2**40, 1),
        (2**20, 40, 2**60, 2**40, 1),
        (2**40, 40, 2**80, 0, 1),
        (2**40, 40, 2**80, 2**40, 1),
        (2**40, 40, 2**80, 2**48, 1),
        (2**40, 40, 2**80, 2**60, 1),
    ]
    for U, n_exp, s, Q, cm in cases:
        sh, st = upper(U, n_exp, s, Q, cm), upper_short(U, n_exp, s, Q, cm)
        check(sh <= st, f'Thm 5 short < sharp at {U},{Q},{cm}')
        ch, ct = upper_corr(U, n_exp, s, Q, cm), upper_corr_short(U, n_exp, s, Q, cm)
        check(ch <= ct, f'Thm C.1 short < sharp at {U},{Q},{cm}')
        print(f'U={U:>13} s=2^{s.bit_length()-1:<2} Q={Q:>20} c={cm:>5}  Thm5 {fmt_prob(sh):>11}/{fmt_prob(st):>11}  Corr {fmt_prob(ch):>11}/{fmt_prob(ct):>11}')

    print('\n=== Appendix D: AI-QROM (single user, n=s=2^40, c_max=1) ===')
    for S_adv, Q in [(2**40, 2**40), (2**50, 2**40), (2**60, 2**40), (2**64, 2**48)]:
        p = ai_qrom_single(S_adv, 40, 2**40, Q, 1)
        print(f'S_adv=2^{S_adv.bit_length()-1:<2} Q=2^{Q.bit_length()-1:<2}  bound {fmt_prob(p):>11}')
    print('\nALL PID = 0x59 QROM ALGEBRAIC CHECKS PASSED.')
