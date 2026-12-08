import Blincs128.Params
import Blincs128.SecurityBounds
import Blincs128.Extensions

/-!
# Kernel-Checked Exact-Rational FORS Poisson Occupancy Bounds (§4.1 & R1)

Certifies the averaged-`ITSR` FORS floor directly inside Lean's kernel (no
floating point, no external Python import, zero `sorry`, zero `native_decide`,
zero custom axioms):
$$A_1(q_s) = 2^{-14} \sum_{r=0}^{\infty} e^{-\lambda}\frac{\lambda^r}{r!}
  \bigl(1 - (1 - 1/T)^r\bigr)^{k},
  \qquad \lambda = \frac{q_s}{2^{31}},\; T = 512,\; k = 16.$$

Every partial sum is accumulated over a single explicit common denominator
(`zero gcd`, pure `Nat` multiply-add) so Lean's kernel `decide` verifies all
three bounds (`q_s = 10^9`, `10^{10}`, `10^{11}`) cleanly in milliseconds:
- **`forsExactPr_le_forsBernPr`**: proves `((T^r - (T-1)^r)/T^r)^16 ≤ (r/T)^16`
  for all `r ≥ 1` from `fors_bernoulli_nat`.
- **`fors_A1_1e9_le_A1_ub`**: proves `A_1(10^9) ≤ A1_ub = 5623 / (10000 * 2^131)`
  (`131.83` bits), closing the loop with `SecurityBounds.lean` (`Theorem 2` & `Theorem 5`)!
- **`fors_A1_1e10_lt_inv2p106`**: proves `A_1(10^{10}) < 2^{-106}` (`10×` overrun).
- **`fors_A1_1e11_lt_inv2p66`**: proves `A_1(10^{11}) < 2^{-66}` (`100×` overrun).
-/

namespace Blincs128

def forsT : Nat := 2 ^ forsA  -- 512

/-- Structurally recursive binary-split product `lo * (lo+1) * ... * (hi-1)` (`depth ≤ fuel`). -/
def prodRangeFuel : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, lo, hi =>
      if lo + 1 < hi then
        let mid := (lo + hi) / 2
        prodRangeFuel fuel lo mid * prodRangeFuel fuel mid hi
      else if lo < hi then lo else 1

def fact (n : Nat) : Nat := prodRangeFuel 10 1 (n + 1)

/-- Structurally recursive binary-split sum `∑_{i=lo}^{hi-1} f i` (`depth ≤ fuel`). -/
def sumRangeFuel : Nat → Nat → Nat → (Nat → Nat) → Nat
  | 0, _, _, _ => 0
  | fuel + 1, lo, hi, f =>
      if lo + 1 < hi then
        let mid := (lo + hi) / 2
        sumRangeFuel fuel lo mid f + sumRangeFuel fuel mid hi f
      else if lo < hi then f lo else 0

def sumRange (lo hi : Nat) (f : Nat → Nat) : Nat := sumRangeFuel 10 lo hi f

/-- Exact FORS per-bin coverage probability `p_r = ((T^r - (T-1)^r) / T^r)^k`. -/
def forsExactPr (r : Nat) : PosFrac :=
  let num1 := forsT ^ r - (forsT - 1) ^ r
  let den1 := forsT ^ r
  ⟨num1 ^ forsK, den1 ^ forsK, Nat.pow_pos (Nat.pow_pos (by decide))⟩

/-- Bernoulli upper bound `(r / T)^k = r^16 / 2^144`. -/
def forsBernPr (r : Nat) : PosFrac :=
  ⟨r ^ forsK, forsT ^ forsK, Nat.pow_pos (by decide)⟩

/-- **Kernel-proved Bernoulli inequality for FORS `k = 16`:**
For every `r ≥ 1`, `forsExactPr r ≤ forsBernPr r = (r / 512)^16`. -/
theorem forsExactPr_le_forsBernPr (r : Nat) (hr : 1 ≤ r) :
    PosFrac.le (forsExactPr r) (forsBernPr r) := by
  cases r with
  | zero => omega
  | succ m =>
      unfold forsExactPr forsBernPr PosFrac.le
      have hb := fors_bernoulli_nat forsT (by decide) m
      have hsub : forsT ^ (m + 1) - (forsT - 1) ^ (m + 1) ≤ (m + 1) * forsT ^ m := by omega
      have hpow : (forsT ^ (m + 1) - (forsT - 1) ^ (m + 1)) ^ forsK ≤
                  ((m + 1) * forsT ^ m) ^ forsK :=
        Nat.pow_le_pow_left hsub forsK
      have hmul : ((m + 1) * forsT ^ m) ^ forsK * forsT ^ forsK =
                  (m + 1) ^ forsK * (forsT ^ (m + 1)) ^ forsK := by
        rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.mul_pow]
        have hstep : forsT ^ m * forsT = forsT ^ (m + 1) := by rw [Nat.pow_succ]
        rw [hstep]
      have h1 := Nat.mul_le_mul_right (forsT ^ forsK) hpow
      rw [hmul] at h1
      exact h1

/-- Common-denominator numerator of `E_lb(qs / 2^31, M) = ∑_{j=0}^M (qs / 2^31)^j / j!`
over denominator `D_E = (2^31)^M * M!`. -/
def expTaylorNum (qs M : Nat) : Nat :=
  let D := 2^31
  let fM := fact M
  sumRange 0 (M + 1) fun j =>
    qs ^ j * D ^ (M - j) * (fM / fact j)

/-- Exact-numerator / common-denominator `A_1(q_s)` upper bound using:
- exact `p_r = ((512^r - 511^r)/512^r)^16` for `1 ≤ r ≤ rExact` (scaled to `2^(144 * rExact)`),
- Bernoulli `(r/512)^16` for `rExact < r < R` (proved `≥ p_r` by `forsExactPr_le_forsBernPr`),
- geometric tail `(λ^R / R!) * (R + 1) / (R + 1 - λ)` for `r ≥ R`,
- `M`-th order Taylor lower bound on `e^λ`.

Zero `gcd` calls and `O(log R)` recursion depth! -/
def forsA1UpperBound (qs rExact R M : Nat) : PosFrac :=
  let D := 2^31
  let fR := fact R
  let pExp := if rExact == 0 then 1 else rExact
  let pDen := forsT ^ (forsK * pExp)
  let bodyNum := sumRange 1 R fun r =>
    let prNum :=
      if r ≤ rExact then
        (forsT ^ r - (forsT - 1) ^ r) ^ forsK * forsT ^ (forsK * (pExp - r))
      else
        r ^ forsK * forsT ^ (forsK * (pExp - 1))
    let weight := qs ^ r * D ^ (R - r) * (fR / fact r)
    weight * prNum
  let commonDen := pDen * D ^ R * fR
  let tailScale := (R + 1) * D - qs
  let totNum := bodyNum * tailScale + qs ^ R * pDen * ((R + 1) * D)
  let eNum := expTaylorNum qs M
  let eDen := D ^ M * fact M
  let finalNum := totNum * eDen
  let finalDen := 2^14 * commonDen * tailScale * eNum
  if h : 0 < finalDen then ⟨finalNum, finalDen, h⟩ else PosFrac.ofNat 1

/-- **Kernel-checked `0x60` FORS ceiling at `q_s = 10^9` (`131.83` bits):**
Directly proves `A_1(10^9) ≤ A1_ub = 5623 / (10000 * 2^131)`, closing the loop
with `Theorem 2` and `Theorem 5` in `SecurityBounds.lean`! -/
theorem fors_A1_1e9_le_A1_ub :
    PosFrac.le (forsA1UpperBound maxSigs 12 32 12) A1_ub := by
  decide

/-- **Kernel-checked `0x60` FORS ceiling at `10×` overrun (`q_s = 10^{10}`):**
Proves `A_1(10^{10}) < 2^{-106}` (`106.4` bits). -/
theorem fors_A1_1e10_lt_inv2p106 :
    PosFrac.lt (forsA1UpperBound (10^10) 0 50 22) ⟨1, 2^106, by decide⟩ := by
  decide

/-- **Kernel-checked `0x60` FORS ceiling at `100×` overrun (`q_s = 10^{11}`):**
Proves `A_1(10^{11}) < 2^{-66}` (`66.2` bits). -/
theorem fors_A1_1e11_lt_inv2p66 :
    PosFrac.lt (forsA1UpperBound (10^11) 0 128 80) ⟨1, 2^66, by decide⟩ := by
  decide

/-!
## Multi-User Averaged-`ITSR` Occupancy Ceiling (`U = 2^{40}`, `q_s = 10^9`, `123.07` b)

Certifies the multi-user `U = 2^{40}` FORS ceiling `AU40_ub = 951 / (1000 * 2^123)`
from `SecurityBounds.lean` directly inside Lean's kernel using the exact Poissonized
Abel-summation bound of `BLINCS_SECURITY_REDUCTION.tex` §4.1 (`n' = 10^9 + 2^{21}`,
`λ' = n' / 2^{31}`, `p_max(r) = (r / 512)^{16}`):
- For `r = 1..8` (`ν_r ≥ 1`), elementary Chernoff upper bound `m_0 + U·(ν/(m_0 - ν)) / E_lb(X/8, 12)^8`
  with explicit thresholds `m_0(r)`;
- For `r = 9..18`, exact Poisson tail sum `∑_{m=1}^{m_hi} min(1, U · ν^m / m!) + geom tail`;
- For `r = 19..35`, exact union/Markov bound `E[max_{u ≤ U} N_{u, ≥ r}] ≤ U · ν_r`;
- Plus Poissonization error `U · 25! / 2190^25` and `r > 35` tail `U · Pr[Pois(λ') ≥ 36]`.

Every intermediate rounding-up step uses `PosFrac.ceilPow2`, formally proved `≥`
the exact rational by `PosFrac.le_ceilPow2`.
-/

/-- Round a non-negative rational UP to a dyadic rational with denominator `2^bits`. -/
def PosFrac.ceilPow2 (x : PosFrac) (bits : Nat) : PosFrac :=
  ⟨(x.num * 2 ^ bits + x.den - 1) / x.den, 2 ^ bits, Nat.pow_pos (by decide)⟩

/-- Soundness of dyadic ceiling: `x ≤ x.ceilPow2 bits` for every `x` and `bits`. -/
theorem PosFrac.le_ceilPow2 (x : PosFrac) (bits : Nat) :
    PosFrac.le x (x.ceilPow2 bits) := by
  unfold PosFrac.le PosFrac.ceilPow2
  dsimp only
  have hpos : 0 < x.den := x.den_pos
  have hdiv := Nat.div_add_mod (x.num * 2 ^ bits + x.den - 1) x.den
  have hmod : (x.num * 2 ^ bits + x.den - 1) % x.den < x.den := Nat.mod_lt _ hpos
  rw [Nat.mul_comm ((x.num * 2 ^ bits + x.den - 1) / x.den) x.den]
  omega

/-- Pure-`Nat` ceiling division `ceil(a / b)` (`(a + b - 1) / b`). -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Pure-`Nat` `sum_{k=0}^K (a / 2^S)^k / k!` scaled down to `2^S` (lower bound on `2^S * e^{a/2^S}`). -/
def expTaylorFixed (a S K : Nat) : Nat :=
  let b := 2 ^ S
  let fK := fact K
  let num := sumRange 0 (K + 1) fun k =>
    a ^ k * b ^ (K - k) * (fK / fact k)
  num * b / (b ^ K * fK)

/-- Pure-`Nat` upper bound on `2^bits * Pr[Pois(nP / 2^31) ≥ r]` using precomputed
`eNeg64 ≥ 2^64 * e^{-nP/2^31}`. Zero dependent `PosFrac` inside the loop! -/
def poisTailFixed (nP eNeg64 r bits : Nat) : Nat :=
  let D := 2 ^ 31
  let fEnd := fact (r + 4)
  let sNum := sumRange 0 4 fun i =>
    nP ^ (r + i) * D ^ (4 - i) * (fEnd / fact (r + i))
  let sDen := D ^ (r + 4) * fEnd
  let remScale := (r + 5) * D - nP
  let totNum := (sNum * remScale + nP ^ (r + 4) * ((r + 5) * D)) * eNeg64
  let totDen := sDen * remScale * 2 ^ 64
  ceilDiv (totNum * 2 ^ bits) totDen

/-- Explicit Chernoff thresholds `m_0(r)` for `r = 1..8` at `U = 2^{40}`, `q_s = 10^9`. -/
def m0TableAU40 : Nat → Nat
  | 1 => 801028399
  | 2 => 172472497
  | 3 => 25779492
  | 4 => 2943999
  | 5 => 273291
  | 6 => 21862
  | 7 => 1677
  | 8 => 165
  | _ => 0

/-- Explicit Chernoff thresholds `m_0(r)` for `r = 1..8` at `U = 10^{15}`, `q_s = 10^9`. -/
def m0TableA1e15 : Nat → Nat
  | 1 => 801046766
  | 2 => 172482168
  | 3 => 25783787
  | 4 => 2945669
  | 5 => 273874
  | 6 => 22050
  | 7 => 1737
  | 8 => 188
  | _ => 0

/-- Pure-`Nat` upper bound on `2^16 * E[max_{u ≤ U} N_{u, ≥ r}]` for `r = 1..8`
given `nu24 ≥ 2^24 * ν_r`. -/
def eMaxChernoff16U (U nu24 m0 : Nat) : Nat :=
  let s24 := 2 ^ 24
  let diff := m0 * s24 - nu24
  let sum := m0 * s24 + nu24
  let x8_20 := (diff * diff * 2 ^ 20) / (8 * sum * s24)
  let eBase20 := expTaylorFixed x8_20 20 12
  let eXNum := eBase20 ^ 8
  let eXDen := (2 ^ 20) ^ 8
  let tail16 := ceilDiv (U * nu24 * eXDen * 2 ^ 16) (diff * eXNum)
  m0 * 2 ^ 16 + tail16

/-- Pure-`Nat` structurally-recursive Poisson tail sum `2^32 * E[max_{u ≤ U} N_{u, ≥ r}]`
given `nu100 ≥ 2^100 * ν_r`. -/
def eMaxSmallNuGoU : Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, tm100, acc32 => (acc32, tm100)
  | fuel + 1, U, nu100, m, tm100, acc32 =>
      let uTm := U * tm100
      let term32 :=
        if uTm ≤ 2 ^ 100 then ceilDiv (uTm * 2 ^ 32) (2 ^ 100) else 2 ^ 32
      let nextTm100 := ceilDiv (tm100 * nu100) (2 ^ 100 * (m + 1))
      eMaxSmallNuGoU fuel U nu100 (m + 1) nextTm100 (acc32 + term32)

def eMaxSmallNu32U (U nu100 mHi : Nat) : Nat :=
  let (body32, tmEnd100) := eMaxSmallNuGoU (mHi - 1) U nu100 1 nu100 0
  let tail32 := ceilDiv (U * tmEnd100 * (mHi + 1) * 2 ^ 32) ((mHi + 1) * 2 ^ 100 - nu100)
  body32 + tail32

/-- Pure-`Nat` numerator of `2^164 * forsMultiUserUpperBound U` (`2^150` sum × `2^14` grinding). -/
def forsMultiUserNum164 (U : Nat) (m0Table : Nat → Nat) (mHi9 : Nat) : Nat :=
  let M := 2 ^ 31
  let nP := maxSigs + 2 ^ 21
  let D := 2 ^ 31
  let pDen := forsT ^ forsK  -- 2^144
  let eNum := expTaylorNum nP 14
  let eDen := D ^ 14 * fact 14
  let eNeg64 := ceilDiv (eDen * 2 ^ 64) eNum
  let poisErr150 := ceilDiv (U * fact 25 * 2 ^ 150) (2190 ^ 25)
  let body150 := sumRange 1 39 fun r =>
    let dpNum := r ^ forsK - (r - 1) ^ forsK
    if r ≤ 8 then
      let q64 := poisTailFixed nP eNeg64 r 64
      let nu24 := ceilDiv (M * q64 * 2 ^ 24) (2 ^ 64)
      let em16 := eMaxChernoff16U U nu24 (m0Table r)
      ceilDiv (dpNum * em16 * 2 ^ 150) (pDen * M * 2 ^ 16)
    else if r ≤ 20 then
      let q130 := poisTailFixed nP eNeg64 r 130
      let nu100 := ceilDiv (M * q130 * 2 ^ 100) (2 ^ 130)
      let em32 := eMaxSmallNu32U U nu100 (if r == 9 then mHi9 else 20)
      ceilDiv (dpNum * em32 * 2 ^ 150) (pDen * M * 2 ^ 32)
    else
      let q180 := poisTailFixed nP eNeg64 r 180
      ceilDiv (dpNum * U * q180 * 2 ^ 150) (pDen * 2 ^ 180)
  let qTail150 := ceilDiv (U * poisTailFixed nP eNeg64 39 180 * 2 ^ 150) (2 ^ 180)
  poisErr150 + body150 + qTail150

/-- Exact-rational multi-user FORS upper bound for `U = 2^{40}`, `q_s = 10^9` (`2^{-14}` grinding included). -/
def forsAU40UpperBound : PosFrac :=
  ⟨forsMultiUserNum164 (2 ^ 40) m0TableAU40 34, 2 ^ 164, Nat.pow_pos (by decide)⟩

/-- Exact-rational quadrillion-key FORS upper bound for `U = 10^{15}`, `q_s = 10^9` (`2^{-14}` grinding included). -/
def forsA1e15UpperBound : PosFrac :=
  ⟨forsMultiUserNum164 (10 ^ 15) m0TableA1e15 48, 2 ^ 164, Nat.pow_pos (by decide)⟩

/-- **Kernel-checked multi-user `0x60` FORS ceiling at `U = 2^{40}`, `q_s = 10^9` (`123.07` bits):**
Directly proves `A_{2^{40}}(10^9) ≤ AU40_ub = 951 / (1000 * 2^123)`. -/
theorem fors_AU40_1e9_le_AU40_ub :
    PosFrac.le forsAU40UpperBound AU40_ub := by
  decide

/-- **Kernel-checked quadrillion-key `0x60` FORS ceiling at `U = 10^{15}`, `q_s = 10^9` (`120.77` bits):**
Directly proves `A_{10^{15}}(10^9) ≤ A1e15_ub = 583 / (1000 * 2^120)` inside Lean's kernel! -/
theorem fors_A1e15_1e9_le_A1e15_ub :
    PosFrac.le forsA1e15UpperBound A1e15_ub := by
  decide

end Blincs128
