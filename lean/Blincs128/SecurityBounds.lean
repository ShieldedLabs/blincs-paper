import Blincs128.Params

/-!
# Exact-Rational Concrete Security Ledger Verification (Theorems 2 & 5, Corollary 4)

Kernel-checked exact-rational verification of the concrete `0x60` classical and
QROM security ledger formulas from `BLINCS_SECURITY_REDUCTION.tex` (§§4–5,
Tables 2–3, and `check_qrom_ledger_0x60.py`).

Uses a transparent pure-`Nat` non-negative rational type `PosFrac` so every
inequality is verified directly by Lean's kernel via `decide` (zero `native_decide`,
zero `sorry`, zero custom axioms).
-/

namespace Blincs128

/-- Non-negative rational `num / den` (`den > 0`), transparent for kernel `decide`. -/
structure PosFrac where
  num : Nat
  den : Nat
  den_pos : 0 < den := by decide

namespace PosFrac

def ofNat (n : Nat) : PosFrac := ⟨n, 1, Nat.zero_lt_one⟩

def add (a b : PosFrac) : PosFrac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : PosFrac) : PosFrac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def le (a b : PosFrac) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : PosFrac) : Prop := a.num * b.den < b.num * a.den

instance : DecidableRel le := fun a b => inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance : DecidableRel lt := fun a b => inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

end PosFrac

def N128 : Nat := 2^128
def D256 : Nat := 2^256
def C128 : Nat := 466        -- 128-bit verifier tree/chain calls
def W128 : Nat := 208        -- silent-comparison helper bound
def VBase : Nat := 469       -- Verify = 469 + c_M (470 on 0..64 B)
def cMax1MiB : Nat := 17407  -- ceil(1 MiB / 64) + ceil(1 MiB / 1024) - 1

theorem C128_exact :
    forsK + forsK * forsA + 5 + 3 + 3 * wotsSigma + 3 * 21 + htHeight = C128 := by
  decide

theorem cMax1MiB_exact : 2^20 / 64 + 2^20 / 1024 - 1 = cMax1MiB := by decide

def choose2 (n : Nat) : Nat := n * (n - 1) / 2

/-- Certified exact rational upper bounds on `A_1` (`0.56229 / 2^131`, floor `131.83` b)
and `A_{2^40}` (`0.95049 / 2^123`, floor `123.07` b) from `check_qrom_ledger_0x60.py`. -/
def A1_ub : PosFrac := ⟨5623, 10000 * 2^131, by decide⟩
def AU40_ub : PosFrac := ⟨951, 1000 * 2^123, by decide⟩

/-- Theorem 2 classical ledger (`BLINCS_SECURITY_REDUCTION.tex` §4.3). -/
def thm2Classical (qc qs cm : Nat) (A1 : PosFrac) : PosFrac :=
  let q0 := qc + 3 + cm
  let R1 := 2 + qs * (2 * cm + 2)
  let Rpriv := 1 + qs * cm
  let t128 : PosFrac := ⟨2 * qc + C128 + W128, N128, by decide⟩
  let tfors : PosFrac := PosFrac.mul (PosFrac.ofNat (qc + 1)) A1
  let t256num : Nat :=
    choose2 R1 + 2 * R1 + q0 * (Rpriv + qs * (cm + 1) + 3) + qs * (cm + 2) * qc
  let t256 : PosFrac := ⟨t256num, D256, by decide⟩
  PosFrac.add (PosFrac.add t128 tfors) t256

/-- Corollary 4 multi-user classical ledger (`BLINCS_SECURITY_REDUCTION.tex` §4.4). -/
def cor4MultiUser (U qc s cm : Nat) (AU : PosFrac) : PosFrac :=
  let q0 := qc + 3 + cm
  let RU := 2 * U + s * (2 * cm + 2)
  let Rpriv := U + s * cm
  let tpk : PosFrac := ⟨choose2 U, N128, by decide⟩
  let t128 : PosFrac := ⟨2 * qc + C128 + W128, N128, by decide⟩
  let tfors : PosFrac := PosFrac.mul (PosFrac.ofNat (qc + 1)) AU
  let t256num : Nat :=
    choose2 RU + 2 * U * RU + q0 * (Rpriv + s * (cm + 1) + 3 * U) + s * (cm + 2) * qc
  let t256 : PosFrac := ⟨t256num, D256, by decide⟩
  PosFrac.add (PosFrac.add (PosFrac.add tpk t128) tfors) t256

/-- Radicand `L + b` inside Theorem 5's sharp QROM bound (`§5.3`). -/
def thm5Radicand (U s Q cm : Nat) (AU sC : PosFrac) : PosFrac :=
  let q0 := Q + 3 + cm
  let q := Q + VBase + cm
  let R := 2 * U + s * (2 * cm + 2)
  let b : PosFrac := ⟨choose2 R + 2 * U * R, D256, by decide⟩
  let term1 : PosFrac := ⟨4 * q * q, N128, by decide⟩
  let q2sC := PosFrac.add (PosFrac.ofNat (2 * q)) sC
  let term2 : PosFrac := PosFrac.mul (PosFrac.mul q2sC q2sC) ⟨1, N128, by decide⟩
  let term3 : PosFrac := PosFrac.mul (PosFrac.ofNat (4 * q * q)) AU
  let term4 : PosFrac := ⟨4 * q0 * q0 * (s * (cm + 1) + 3 * U), D256, by decide⟩
  PosFrac.add (PosFrac.add (PosFrac.add (PosFrac.add term1 term2) term3) term4) b

/-- Theorem 5 sharp QROM bound evaluated with certified rational square-root
upper witnesses `sLb`, `sQ`, `sRpriv`. -/
def thm5SharpWithWitness (U s Q cm : Nat) (sLb sQ sRpriv : PosFrac) : PosFrac :=
  let q0 := Q + 3 + cm
  let a : PosFrac := ⟨choose2 U, N128, by decide⟩
  let e0 : PosFrac :=
    PosFrac.add
      (PosFrac.mul (PosFrac.ofNat (2 * s * (4 + 2 * cm))) sQ)
      (PosFrac.mul (PosFrac.ofNat (2 * q0)) sRpriv)
  let sTotal := PosFrac.add sLb e0
  PosFrac.add a (PosFrac.mul sTotal sTotal)

/-! ## Machine-Checked Headline Security Bounds (`BLINCS_SECURITY_REDUCTION.tex`) -/

/-- **Theorem 2 (`q_c = 2^64, q_s = 10^9, |M| ≤ 1 MiB`):** `Adv ≤ 2^{-62.95}`. -/
theorem theorem2_qc64_1MiB :
    PosFrac.lt (thm2Classical (2^64) maxSigs cMax1MiB A1_ub)
      ⟨103526, 100000 * 2^63, by decide⟩ := by
  decide

/-- **Theorem 2 (`q_c = 2^126, q_s = 10^9, |M| ≤ 1 MiB`):** `Adv ≤ 2^{-0.95}`. -/
theorem theorem2_qc126_1MiB :
    PosFrac.lt (thm2Classical (2^126) maxSigs cMax1MiB A1_ub)
      ⟨103526, 100000 * 2^1, by decide⟩ := by
  decide

/-- **Corollary 4 (`U = 2^40, q_c = 2^64, |M| ≤ 1 MiB`):** `Adv ≤ 2^{-48.99}`. -/
theorem corollary4_U40_qc64_1MiB :
    PosFrac.lt (cor4MultiUser (2^40) (2^64) (2^40 * maxSigs) cMax1MiB AU40_ub)
      ⟨100695, 100000 * 2^49, by decide⟩ := by
  decide

/-- Rational upper-bound witness for `sqrt(C128) = sqrt(466)`: `22^2 = 484 ≥ 466`. -/
def sC_ub : PosFrac := PosFrac.ofNat 22
theorem sC_ub_valid : PosFrac.le (PosFrac.ofNat C128) (PosFrac.mul sC_ub sC_ub) := by decide

/-- **Theorem 5 (`U = 1, Q = 2^40, |M| ≤ 1 MiB`):** `Adv ≤ 2^{-44.95}`. -/
theorem theorem5_U1_Q40_1MiB :
    let sQ : PosFrac := ⟨1, 2^108, by decide⟩
    let sRpriv : PosFrac := ⟨1, 2^105, by decide⟩
    let sLb : PosFrac := ⟨28778, 10000 * 2^24, by decide⟩
    PosFrac.le ⟨2^40, D256, by decide⟩ (PosFrac.mul sQ sQ) ∧
    PosFrac.le ⟨1 + maxSigs * cMax1MiB, D256, by decide⟩ (PosFrac.mul sRpriv sRpriv) ∧
    PosFrac.le (thm5Radicand 1 maxSigs (2^40) cMax1MiB A1_ub sC_ub) (PosFrac.mul sLb sLb) ∧
    PosFrac.lt (thm5SharpWithWitness 1 maxSigs (2^40) cMax1MiB sLb sQ sRpriv)
      ⟨103526, 100000 * 2^45, by decide⟩ := by
  decide

/-- **Theorem 5 (`U = 1, Q = 2^60, |M| ≤ 64 B`):** `Adv ≤ 2^{-4.95}`. -/
theorem theorem5_U1_Q60_64B :
    let sQ : PosFrac := ⟨1, 2^98, by decide⟩
    let sRpriv : PosFrac := ⟨1, 2^113, by decide⟩
    let sLb : PosFrac := ⟨28778, 10000 * 2^4, by decide⟩
    PosFrac.le ⟨2^60, D256, by decide⟩ (PosFrac.mul sQ sQ) ∧
    PosFrac.le ⟨1 + maxSigs * 1, D256, by decide⟩ (PosFrac.mul sRpriv sRpriv) ∧
    PosFrac.le (thm5Radicand 1 maxSigs (2^60) 1 A1_ub sC_ub) (PosFrac.mul sLb sLb) ∧
    PosFrac.lt (thm5SharpWithWitness 1 maxSigs (2^60) 1 sLb sQ sRpriv)
      ⟨103526, 100000 * 2^5, by decide⟩ := by
  decide

/-- **Theorem 5 (`U = 2^40, Q = 2^40, |M| ≤ 64 B`):** `Adv ≤ 2^{-40.97}`. -/
theorem theorem5_U40_Q40_64B :
    let s := 2^40 * maxSigs
    let sQ : PosFrac := ⟨1, 2^108, by decide⟩
    let sRpriv : PosFrac := ⟨1, 2^92, by decide⟩
    let sLb : PosFrac := ⟨114, 10 * 2^24, by decide⟩
    PosFrac.le ⟨2^40, D256, by decide⟩ (PosFrac.mul sQ sQ) ∧
    PosFrac.le ⟨2^40 + s * 1, D256, by decide⟩ (PosFrac.mul sRpriv sRpriv) ∧
    PosFrac.le (thm5Radicand (2^40) s (2^40) 1 AU40_ub sC_ub) (PosFrac.mul sLb sLb) ∧
    PosFrac.lt (thm5SharpWithWitness (2^40) s (2^40) 1 sLb sQ sRpriv)
      ⟨102101, 100000 * 2^41, by decide⟩ := by
  decide

end Blincs128
