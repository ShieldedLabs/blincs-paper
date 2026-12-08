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
def A1e15_ub : PosFrac := ⟨5827, 10000 * 2^120, by decide⟩

def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

/-- Exact per-pair virtual-tree collision count `q_leaf + q2_tcr` (`53,354,618,552,320`). -/
def qCollPair : Nat := 53354618552320

/-- Bounded-multiplicity (`μ = 2`) seed-separation + cross-user virtual-tree collision event
`a_2(U) = (C(U,3) + C(U,2) * (q_leaf + q2_tcr)) / 2^256`. -/
def a2Mu (U : Nat) : PosFrac :=
  ⟨choose3 U + choose2 U * qCollPair, D256, by decide⟩

/-- Corollary 4 multi-user classical ledger under bounded multiplicity `μ = 2`. -/
def cor4MultiUserMu2 (U qc s cm : Nat) (AU : PosFrac) : PosFrac :=
  let q0 := qc + 3 + cm
  let RU := 2 * U + s * (2 * cm + 2)
  let Rpriv := U + s * cm
  let tpk := a2Mu U
  let t128 : PosFrac := ⟨2 * (2 * qc + C128 + W128), N128, by decide⟩
  let tfors : PosFrac := PosFrac.mul (PosFrac.ofNat (qc + 1)) AU
  let t256num : Nat :=
    choose2 RU + 2 * U * RU + q0 * (Rpriv + s * (cm + 1) + 3 * U) + s * (cm + 2) * qc
  let t256 : PosFrac := ⟨t256num, D256, by decide⟩
  PosFrac.add (PosFrac.add (PosFrac.add tpk t128) tfors) t256

/-- Theorem 5 (`μ = 2`) and Theorem C.1 (`μ = 2`) QROM radicands & sharp bound. -/
def thm5RadicandMu2 (U s Q cm : Nat) (AU sC : PosFrac) : PosFrac :=
  let q0 := Q + 3 + cm
  let q := Q + VBase + cm
  let R := 2 * U + s * (2 * cm + 2)
  let b : PosFrac := ⟨choose2 R + 2 * U * R, D256, by decide⟩
  let term1 : PosFrac := ⟨8 * q * q, N128, by decide⟩
  let q2sC := PosFrac.add (PosFrac.ofNat (2 * q)) sC
  let term2 : PosFrac := PosFrac.mul (PosFrac.mul (PosFrac.ofNat 2) (PosFrac.mul q2sC q2sC)) ⟨1, N128, by decide⟩
  let term3 : PosFrac := PosFrac.mul (PosFrac.ofNat (4 * q * q)) AU
  let term4 : PosFrac := ⟨4 * q0 * q0 * (s * (cm + 1) + 3 * U), D256, by decide⟩
  PosFrac.add (PosFrac.add (PosFrac.add (PosFrac.add term1 term2) term3) term4) b

def thmC1RadicandMu2 (U s Q cm : Nat) (AU sC : PosFrac) : PosFrac :=
  let q0 := Q + 3 + cm
  let q := Q + VBase + cm
  let R := 2 * U + s * (2 * cm + 2)
  let b : PosFrac := ⟨choose2 R + 2 * U * R, D256, by decide⟩
  let term1 : PosFrac := ⟨8 * q * q, N128, by decide⟩
  let q2sC := PosFrac.add (PosFrac.ofNat (2 * q)) sC
  let term2 : PosFrac := PosFrac.mul (PosFrac.mul (PosFrac.ofNat 2) (PosFrac.mul q2sC q2sC)) ⟨1, N128, by decide⟩
  let term3 : PosFrac := PosFrac.mul (PosFrac.ofNat (4 * q * q)) AU
  let term4 : PosFrac := ⟨4 * q0 * q0 * (R + 2 * U), D256, by decide⟩
  PosFrac.add (PosFrac.add (PosFrac.add (PosFrac.add term1 term2) term3) term4) b

def thm5SharpWithWitnessMu2 (U s Q cm : Nat) (sLb sQ sRpriv : PosFrac) : PosFrac :=
  let q0 := Q + 3 + cm
  let e0 : PosFrac :=
    PosFrac.add
      (PosFrac.mul (PosFrac.ofNat (2 * s * (4 + 2 * cm))) sQ)
      (PosFrac.mul (PosFrac.ofNat (2 * q0)) sRpriv)
  let sTotal := PosFrac.add sLb e0
  PosFrac.add (a2Mu U) (PosFrac.mul sTotal sTotal)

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

/-! ## Appendices B, C, & D Concrete Security Ledgers -/

/-- Appendix B full-budget Exclusive Ownership (`EO`) ledger (`BLINCS_SECURITY_REDUCTION.tex` App. B). -/
def eoLedger (qc s cm : Nat) (A1 : PosFrac) : PosFrac :=
  let sigHon := 21364736 + s * (166847 + 2 * cm)
  let qext := qc + VBase + cm
  let sig := sigHon + qext
  let n0A := 2^16 + (2^7 + 2^8) * s
  let epsSuf := thm2Classical qc s cm A1
  let pEoCap : PosFrac := ⟨1, 2^184, by decide⟩
  let t128 : PosFrac :=
    ⟨6 * qext * (qext + 1) + 24 * qext * sigHon + 5 * sigHon + (qext + 9372 * s) * (qext + n0A),
     N128, by decide⟩
  let t189 : PosFrac := ⟨qext * (qext + s) * s, 2^189, by decide⟩
  let t256 : PosFrac :=
    ⟨choose2 sig + 3 * sig * (sig + 1) + (s + 1) * (qc + 2 * s + 3) + 384 * n0A * n0A,
     D256, by decide⟩
  PosFrac.add (PosFrac.add (PosFrac.add (PosFrac.add epsSuf pEoCap) t128) t189) t256

/-- **Appendix B (`EO` full budget, `q_c = 0, q_s = 10^9, |M| ≤ 64 B`):** `Adv ≤ 2^{-46.42}`. -/
theorem eo_ledger_qc0 :
    PosFrac.lt (eoLedger 0 maxSigs 1 A1_ub) ⟨149485, 100000 * 2^47, by decide⟩ := by
  decide

/-- **Appendix B (`EO` full budget, `q_c = 2^40, q_s = 10^9, |M| ≤ 64 B`):** `Adv ≤ 2^{-36.16}`. -/
theorem eo_ledger_qc40 :
    PosFrac.lt (eoLedger (2^40) maxSigs 1 A1_ub) ⟨179005, 100000 * 2^37, by decide⟩ := by
  decide

/-- Appendix C adaptive-corruption QROM radicand `L_corr + b` (`Theorem C.1`). -/
def thmC1Radicand (U s Q cm : Nat) (AU sC : PosFrac) : PosFrac :=
  let q0 := Q + 3 + cm
  let q := Q + VBase + cm
  let R := 2 * U + s * (2 * cm + 2)
  let b : PosFrac := ⟨choose2 R + 2 * U * R, D256, by decide⟩
  let term1 : PosFrac := ⟨4 * q * q, N128, by decide⟩
  let q2sC := PosFrac.add (PosFrac.ofNat (2 * q)) sC
  let term2 : PosFrac := PosFrac.mul (PosFrac.mul q2sC q2sC) ⟨1, N128, by decide⟩
  let term3 : PosFrac := PosFrac.mul (PosFrac.ofNat (4 * q * q)) AU
  let term4 : PosFrac := ⟨4 * q0 * q0 * (R + 2 * U), D256, by decide⟩
  PosFrac.add (PosFrac.add (PosFrac.add (PosFrac.add term1 term2) term3) term4) b

/-- **Appendix C (`Theorem C.1`, adaptive corruptions, `U = 2^40, Q = 2^40, |M| ≤ 64 B`):**
`Adv ≤ 2^{-40.97}` (identical to `Theorem 5` at 2 decimals). -/
theorem theoremC1_U40_Q40_64B :
    let s := 2^40 * maxSigs
    let sQ : PosFrac := ⟨1, 2^108, by decide⟩
    let sRpriv : PosFrac := ⟨1, 2^92, by decide⟩
    let sLb : PosFrac := ⟨114, 10 * 2^24, by decide⟩
    PosFrac.le ⟨2^40, D256, by decide⟩ (PosFrac.mul sQ sQ) ∧
    PosFrac.le ⟨2^40 + s * 1, D256, by decide⟩ (PosFrac.mul sRpriv sRpriv) ∧
    PosFrac.le (thmC1Radicand (2^40) s (2^40) 1 AU40_ub sC_ub) (PosFrac.mul sLb sLb) ∧
    PosFrac.lt (thm5SharpWithWitness (2^40) s (2^40) 1 sLb sQ sRpriv)
      ⟨102101, 100000 * 2^41, by decide⟩ := by
  decide

/-- Appendix D `AI-QROM` preprocessing radicand & final bound (`Theorem D.3`, `U = 1`). -/
def aiQromSingleRadicand (S s Q cm : Nat) (A1 sC sEta sMsg : PosFrac) : PosFrac :=
  let r := S
  let q := Q + VBase + cm
  let q0 := Q + 3 + cm
  let rRes1 := 2 + s * (2 * cm + 2)
  let b1 : PosFrac := ⟨choose2 rRes1 + 2 * rRes1, D256, by decide⟩
  let pMsgBase :=
    PosFrac.add
      (PosFrac.add sEta (PosFrac.mul (PosFrac.mul ⟨272, 100, by decide⟩ (PosFrac.ofNat q0)) sMsg))
      ⟨1, 2^128, by decide⟩
  let pMsg := PosFrac.mul pMsgBase pMsgBase
  let term1 : PosFrac := ⟨4 * q * q, N128, by decide⟩
  let q2sC := PosFrac.add (PosFrac.ofNat (2 * q)) sC
  let term2 : PosFrac := PosFrac.mul (PosFrac.mul q2sC q2sC) ⟨1, N128, by decide⟩
  let term3 : PosFrac := PosFrac.mul (PosFrac.ofNat (4 * q * q)) A1
  let pCf : PosFrac := ⟨1, 2^154, by decide⟩
  PosFrac.add (PosFrac.add (PosFrac.add (PosFrac.add (PosFrac.add term1 term2) term3) pMsg) b1) pCf

def aiQromSingleEta0 (S s Q cm : Nat) (hS : 0 < N128 - (S - 1)) : PosFrac :=
  let r := S
  let q := Q + VBase + cm
  let signCap := 115335 + VBase + 3 * cm + 2^21 + 3 * 2^19
  let kRm1 := (r - 1) * (q + 16121855 + 1 + s * signCap)
  let t1 : PosFrac := ⟨kRm1 * (s * (cm + 1) + 1), D256, by decide⟩
  let t2 : PosFrac := ⟨kRm1, N128 - (r - 1), hS⟩
  let t3 : PosFrac := ⟨kRm1, N128 * (N128 - (r - 1)), Nat.mul_pos (by decide) hS⟩
  PosFrac.add (PosFrac.add t1 t2) t3

def aiQromSingleWithWitness (S s Q cm : Nat) (sRad sQM sRpriv sKv sSeed : PosFrac) : PosFrac :=
  let q0 := Q + 3 + cm
  let eAi :=
    PosFrac.add
      (PosFrac.mul (PosFrac.ofNat (2 * (1 + s * (4 + 2 * cm)))) sQM)
      (PosFrac.mul (PosFrac.ofNat (2 * q0)) sRpriv)
  let tot := PosFrac.add (PosFrac.add (PosFrac.add sRad eAi) sKv) sSeed
  PosFrac.add ⟨S - 1, N128, by decide⟩ (PosFrac.mul (PosFrac.ofNat 2) (PosFrac.mul tot tot))

/-- **Appendix D (`Theorem D.3`, `AI-QROM` preprocessing `S_adv = 2^40, Q = 2^40, |M| ≤ 64 B`):**
`Adv ≤ 2^{-35.19}`. -/
theorem theoremD3_AIQROM_S40 :
    let S := 2^40
    let Q := 2^40
    let q := Q + VBase + 1
    let rRes1 := 2 + maxSigs * 4
    let mRm1 := (S - 1) * (q + rRes1 + 2)
    let sEta : PosFrac := ⟨60098, 2^34, by decide⟩
    let sMsg : PosFrac := ⟨35358, 2^126, by decide⟩
    let sSeed : PosFrac := ⟨32830, 2^39, by decide⟩
    let sKv : PosFrac := ⟨32830, 2^103, by decide⟩
    let sQM : PosFrac := ⟨32830, 2^103, by decide⟩
    let sRpriv : PosFrac := ⟨63248, 2^129, by decide⟩
    let sRad : PosFrac := ⟨60175, 2^34, by decide⟩
    PosFrac.le (aiQromSingleEta0 S maxSigs Q 1 (by decide)) (PosFrac.mul sEta sEta) ∧
    PosFrac.le ⟨10 * (maxSigs * 2 + 3), D256, by decide⟩ (PosFrac.mul sMsg sMsg) ∧
    PosFrac.le ⟨(S - 1) * (q + rRes1), N128 - (S - 1), by decide⟩ (PosFrac.mul sSeed sSeed) ∧
    PosFrac.le ⟨mRm1, D256, by decide⟩ (PosFrac.mul sKv sKv) ∧
    PosFrac.le ⟨Q + mRm1, D256, by decide⟩ (PosFrac.mul sQM sQM) ∧
    PosFrac.le ⟨1 + maxSigs, D256, by decide⟩ (PosFrac.mul sRpriv sRpriv) ∧
    PosFrac.le (aiQromSingleRadicand S maxSigs Q 1 A1_ub sC_ub sEta sMsg) (PosFrac.mul sRad sRad) ∧
    PosFrac.lt (aiQromSingleWithWitness S maxSigs Q 1 sRad sQM sRpriv sKv sSeed)
      ⟨175321, 100000 * 2^36, by decide⟩ := by
  decide

/-- **Appendix D (`Theorem D.3`, `AI-QROM` preprocessing `S_adv = 2^60, Q = 2^40, |M| ≤ 64 B`):**
`Adv ≤ 2^{-15.20}`. -/
theorem theoremD3_AIQROM_S60 :
    let S := 2^60
    let Q := 2^40
    let q := Q + VBase + 1
    let rRes1 := 2 + maxSigs * 4
    let mRm1 := (S - 1) * (q + rRes1 + 2)
    let sEta : PosFrac := ⟨60098, 2^24, by decide⟩
    let sMsg : PosFrac := ⟨35358, 2^126, by decide⟩
    let sSeed : PosFrac := ⟨32830, 2^29, by decide⟩
    let sKv : PosFrac := ⟨32830, 2^93, by decide⟩
    let sQM : PosFrac := ⟨32830, 2^93, by decide⟩
    let sRpriv : PosFrac := ⟨63248, 2^129, by decide⟩
    let sRad : PosFrac := ⟨60105, 2^24, by decide⟩
    PosFrac.le (aiQromSingleEta0 S maxSigs Q 1 (by decide)) (PosFrac.mul sEta sEta) ∧
    PosFrac.le ⟨10 * (maxSigs * 2 + 3), D256, by decide⟩ (PosFrac.mul sMsg sMsg) ∧
    PosFrac.le ⟨(S - 1) * (q + rRes1), N128 - (S - 1), by decide⟩ (PosFrac.mul sSeed sSeed) ∧
    PosFrac.le ⟨mRm1, D256, by decide⟩ (PosFrac.mul sKv sKv) ∧
    PosFrac.le ⟨Q + mRm1, D256, by decide⟩ (PosFrac.mul sQM sQM) ∧
    PosFrac.le ⟨1 + maxSigs, D256, by decide⟩ (PosFrac.mul sRpriv sRpriv) ∧
    PosFrac.le (aiQromSingleRadicand S maxSigs Q 1 A1_ub sC_ub sEta sMsg) (PosFrac.mul sRad sRad) ∧
    PosFrac.lt (aiQromSingleWithWitness S maxSigs Q 1 sRad sQM sRpriv sKv sSeed)
      ⟨174110, 100000 * 2^16, by decide⟩ := by
  decide

/-! ## Quadrillion-Key (`U = 10^{15}`) Multi-Target Security Ledger (`μ = 2`) -/

/-- **Corollary 4 (`U = 10^{15}, q_c = 2^64, |M| ≤ 1 MiB`, `μ = 2`):** `Adv < 2^{-56.74}`. -/
theorem corollary4_U1e15_qc64_1MiB :
    PosFrac.lt (cor4MultiUserMu2 (10^15) (2^64) (10^15 * maxSigs) cMax1MiB A1e15_ub)
      ⟨119748, 100000 * 2^57, by decide⟩ := by
  decide

/-- **Corollary 4 (`U = 10^{15}, q_c = 2^{120}, |M| ≤ 1 MiB`, `μ = 2`):** `Adv < 2^{-0.74}`. -/
theorem corollary4_U1e15_qc120_1MiB :
    PosFrac.lt (cor4MultiUserMu2 (10^15) (2^120) (10^15 * maxSigs) cMax1MiB A1e15_ub)
      ⟨119748, 100000 * 2^1, by decide⟩ := by
  decide

/-- **Theorem 5 (`U = 10^{15}, Q = 2^40, |M| ≤ 64 B`, `μ = 2`):** `Adv < 2^{-38.66}`. -/
theorem theorem5_U1e15_Q40_64B :
    let U := 10^15
    let s := U * maxSigs
    let sQ : PosFrac := ⟨1, 2^108, by decide⟩
    let sRpriv : PosFrac := ⟨59607, 2^104, by decide⟩
    let sLb : PosFrac := ⟨50708, 2^35, by decide⟩
    PosFrac.le ⟨2^40, D256, by decide⟩ (PosFrac.mul sQ sQ) ∧
    PosFrac.le ⟨U + s * 1, D256, by decide⟩ (PosFrac.mul sRpriv sRpriv) ∧
    PosFrac.le (thm5RadicandMu2 U s (2^40) 1 A1e15_ub sC_ub) (PosFrac.mul sLb sLb) ∧
    PosFrac.lt (thm5SharpWithWitnessMu2 U s (2^40) 1 sLb sQ sRpriv)
      ⟨126576, 100000 * 2^39, by decide⟩ := by
  decide

/-- **Appendix C (`Theorem C.1`, adaptive corruptions, `U = 10^{15}, Q = 2^40, |M| ≤ 64 B`, `μ = 2`):**
`Adv < 2^{-38.66}`. -/
theorem theoremC1_U1e15_Q40_64B :
    let U := 10^15
    let s := U * maxSigs
    let sQ : PosFrac := ⟨1, 2^108, by decide⟩
    let sRpriv : PosFrac := ⟨59607, 2^104, by decide⟩
    let sLb : PosFrac := ⟨50708, 2^35, by decide⟩
    PosFrac.le ⟨2^40, D256, by decide⟩ (PosFrac.mul sQ sQ) ∧
    PosFrac.le ⟨U + s * 1, D256, by decide⟩ (PosFrac.mul sRpriv sRpriv) ∧
    PosFrac.le (thmC1RadicandMu2 U s (2^40) 1 A1e15_ub sC_ub) (PosFrac.mul sLb sLb) ∧
    PosFrac.lt (thm5SharpWithWitnessMu2 U s (2^40) 1 sLb sQ sRpriv)
      ⟨126576, 100000 * 2^39, by decide⟩ := by
  decide

end Blincs128
