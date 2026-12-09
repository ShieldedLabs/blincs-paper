import Blincs128.Params
import Blincs128.WotsC
import Blincs128.TraceClassification

/-!
# Standard-Model Security Reduction (Theorem 1 & Proposition 1, §§3.2–3.3)

Formalizes the game-hopping arithmetic of Theorem 1 (9-term EUF-CMA reduction,
given Claims 1–6), Proposition 1(1) (salt-collection hybrid bound), and
Proposition 1(3) (`ITSR` decomposition through 256-bit `m-etcr` + `0x3 H_SUBSET`)
of `BLINCS_SECURITY_REDUCTION.tex`.

Zero `sorry`, zero custom axioms.
-/

namespace Blincs128

/-- Abstract finite-precision probability measure (taking values in `Rat` with
monotonicity and finite union bound). -/
structure ProbMeasure (Ω : Type) where
  prob : (Ω → Prop) → Rat
  nonneg : ∀ E, 0 ≤ prob E
  mono : ∀ {E1 E2 : Ω → Prop}, (∀ ω, E1 ω → E2 ω) → prob E1 ≤ prob E2
  union_le : ∀ (E1 E2 : Ω → Prop), prob (fun ω => E1 ω ∨ E2 ω) ≤ prob E1 + prob E2

theorem ProbMeasure.union3_le {Ω : Type} (μ : ProbMeasure Ω) (E1 E2 E3 : Ω → Prop) :
    μ.prob (fun ω => E1 ω ∨ E2 ω ∨ E3 ω) ≤ μ.prob E1 + μ.prob E2 + μ.prob E3 := by
  have h1 := μ.union_le E1 (fun ω => E2 ω ∨ E3 ω)
  have h2 := μ.union_le E2 E3
  have h3 : μ.prob E1 + μ.prob (fun ω => E2 ω ∨ E3 ω) ≤ μ.prob E1 + (μ.prob E2 + μ.prob E3) :=
    Rat.add_le_add_left.mpr h2
  have h4 := Rat.le_trans h1 h3
  rwa [← Rat.add_assoc] at h4

theorem ProbMeasure.union6_le {Ω : Type} (μ : ProbMeasure Ω)
    (E1 E2 E3 E4 E5 E6 : Ω → Prop) :
    μ.prob (fun ω => E1 ω ∨ E2 ω ∨ E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω) ≤
    μ.prob E1 + μ.prob E2 + μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by
  have h1 := μ.union_le E1 (fun ω => E2 ω ∨ E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω)
  have h2 := μ.union_le E2 (fun ω => E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω)
  have h3 := μ.union_le E3 (fun ω => E4 ω ∨ E5 ω ∨ E6 ω)
  have h4 := μ.union_le E4 (fun ω => E5 ω ∨ E6 ω)
  have h5 := μ.union_le E5 E6
  have s4 : μ.prob (fun ω => E4 ω ∨ E5 ω ∨ E6 ω) ≤ μ.prob E4 + μ.prob E5 + μ.prob E6 := by
    have t := Rat.le_trans h4 (Rat.add_le_add_left.mpr h5)
    rwa [← Rat.add_assoc] at t
  have s3 : μ.prob (fun ω => E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω) ≤
            μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by
    have t := Rat.le_trans h3 (Rat.add_le_add_left.mpr s4)
    have rass : μ.prob E3 + (μ.prob E4 + μ.prob E5 + μ.prob E6) =
                μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by
      simp only [Rat.add_assoc]
    rwa [rass] at t
  have s2 : μ.prob (fun ω => E2 ω ∨ E3 ω ∨ E4 ω ∨ E5 ω ∨ E6 ω) ≤
            μ.prob E2 + μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by
    have t := Rat.le_trans h2 (Rat.add_le_add_left.mpr s3)
    have rass : μ.prob E2 + (μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6) =
                μ.prob E2 + μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by
      simp only [Rat.add_assoc]
    rwa [rass] at t
  have t := Rat.le_trans h1 (Rat.add_le_add_left.mpr s2)
  have rass : μ.prob E1 + (μ.prob E2 + μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6) =
              μ.prob E1 + μ.prob E2 + μ.prob E3 + μ.prob E4 + μ.prob E5 + μ.prob E6 := by
    simp only [Rat.add_assoc]
  rwa [rass] at t

/-- **Game-Hopping Lemma (7 hops):** Telescopes `g0 → g1 → g2 → g2b → g3 → g4 → g4b → g5`
with `g5 ≤ b` into `g0 ≤ d1 + d2 + d2b + d3 + d4 + d4b + d5 + b`. -/
theorem game_hop_7 {g0 g1 g2 g2b g3 g4 g4b g5 d1 d2 d2b d3 d4 d4b d5 b : Rat}
    (h1 : g0 ≤ g1 + d1) (h2 : g1 ≤ g2 + d2) (h2b : g2 ≤ g2b + d2b)
    (h3 : g2b ≤ g3 + d3) (h4 : g3 ≤ g4 + d4) (h4b : g4 ≤ g4b + d4b)
    (h5 : g4b ≤ g5 + d5) (hb : g5 ≤ b) :
    g0 ≤ d1 + d2 + d2b + d3 + d4 + d4b + d5 + b := by
  have step : ∀ {x y z w : Rat}, x ≤ y + z → y ≤ w → x ≤ z + w := fun hxy hyw => by
    have t := Rat.le_trans hxy (Rat.add_le_add_right.mpr hyw)
    rwa [Rat.add_comm] at t
  have t5 : g4b ≤ d5 + b := step h5 hb
  have t4b : g4 ≤ d4b + (d5 + b) := step h4b t5
  have t4 : g3 ≤ d4 + (d4b + (d5 + b)) := step h4 t4b
  have t3 : g2b ≤ d3 + (d4 + (d4b + (d5 + b))) := step h3 t4
  have t2b : g2 ≤ d2b + (d3 + (d4 + (d4b + (d5 + b)))) := step h2b t3
  have t2 : g1 ≤ d2 + (d2b + (d3 + (d4 + (d4b + (d5 + b))))) := step h2 t2b
  have t1 : g0 ≤ d1 + (d2 + (d2b + (d3 + (d4 + (d4b + (d5 + b)))))) := step h1 t2
  simpa only [Rat.add_assoc] using t1

/-- **Theorem 1 (Standard-Model 9-Term EUF-CMA Game-Hopping Arithmetic, `BLINCS_SECURITY_REDUCTION.tex` §3.2):**
Given Claims 1–6 across the exact game sequence
`GAME.0 → GAME.1 (PRF) → GAME.2 (PRF_salt) → GAME.2b (vkColl / tcr(H_vk)) → GAME.3 (ITSR) → GAME.4 (sm-tcr) → GAME.4b (S-TCR(+C)) → GAME.4b(1) → GAME.4b(2) = GAME.5 ((w-2)·sm-ud)`
and Lemma 1's residual preimage split in `GAME.5` (`sm-ow` for WOTS cut-predecessor
and `sm-ow-open` for unopened FORS leaves; zero `sm-dspr` and zero `sm-ud` on FORS),
the EUF-CMA forging probability is bounded by the exact 9-term sum of Theorem 1:
`Adv_PRF + Adv_PRF_salt + Adv_tcr_Hvk + Adv_ITSR + Adv_sm_tcr + Adv_STCR_C + (w - 2) * Adv_sm_ud + Adv_sm_ow + Adv_sm_ow_open`.
(Claims 1–6 themselves are proved on paper in §3.2; this theorem machine-checks the
game-hopping and residual union-bound arithmetic.) -/
theorem theorem1_euf_cma
    {Ω : Type} (μ : ProbMeasure Ω)
    -- Winning probabilities across GAME.0 .. GAME.4b(1)
    (pGame0 pGame1 pGame2 pGame2b pGame3 pGame4 pGame4b pGame4b1 : Rat)
    -- Residual GAME.5 forgery event and its two preimage branches (WOTS cut / FORS leaf)
    (Forge5 E_ow_wots E_ow_open : Ω → Prop)
    (hClassify5 : ∀ ω, Forge5 ω → E_ow_wots ω ∨ E_ow_open ω)
    -- Exact 9 component advantage upper bounds from Theorem 1
    (advPRF advPRFsalt advTCR_vk advITSR advSM_tcr advSTCR_C advUD_wots advOW_wots advOW_open : Rat)
    (hClaim1 : pGame0 ≤ pGame1 + advPRF)
    (hClaim2 : pGame1 ≤ pGame2 + advPRFsalt)
    (hClaim2b : pGame2 ≤ pGame2b + advTCR_vk)
    (hClaim3 : pGame2b ≤ pGame3 + advITSR)
    (hClaim4 : pGame3 ≤ pGame4 + advSM_tcr)
    (hClaim4b : pGame4 ≤ pGame4b + advSTCR_C)
    -- Claim 5: (w - 2) = 2 sm-ud hybrids on WOTS chains (GAME.4b → GAME.4b(1) → GAME.5)
    (hClaim5a : pGame4b ≤ pGame4b1 + advUD_wots)
    (hClaim5b : pGame4b1 ≤ μ.prob Forge5 + advUD_wots)
    -- Claim 6: WOTS cut-predecessor sm-ow + FORS sm-ow-open
    (hClaim6a : μ.prob E_ow_wots ≤ advOW_wots)
    (hClaim6b : μ.prob E_ow_open ≤ advOW_open) :
    pGame0 ≤
      advPRF + advPRFsalt + advTCR_vk + advITSR + advSM_tcr + advSTCR_C +
      ((wotsW - 2 : Nat) : Rat) * advUD_wots + (advOW_wots + advOW_open) := by
  have h5_combined : pGame4b ≤ μ.prob Forge5 + ((wotsW - 2 : Nat) : Rat) * advUD_wots := by
    have hstep := Rat.le_trans hClaim5a (Rat.add_le_add_right.mpr hClaim5b)
    have h2 : ((wotsW - 2 : Nat) : Rat) * advUD_wots = advUD_wots + advUD_wots := by
      have h11 : ((wotsW - 2 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat) := by
        have hnat : wotsW - 2 = 1 + 1 := by decide
        rw [hnat]
        exact Rat.natCast_add 1 1
      rw [h11, Rat.add_mul]
      change (1 : Rat) * advUD_wots + (1 : Rat) * advUD_wots = advUD_wots + advUD_wots
      rw [Rat.one_mul]
    rw [h2]
    simpa only [Rat.add_assoc] using hstep
  have hForge5 : μ.prob Forge5 ≤ advOW_wots + advOW_open := by
    have hm := μ.mono hClassify5
    have hu := μ.union_le E_ow_wots E_ow_open
    have hsum := Rat.le_trans (Rat.add_le_add_right.mpr hClaim6a) (Rat.add_le_add_left.mpr hClaim6b)
    exact Rat.le_trans (Rat.le_trans hm hu) hsum
  exact game_hop_7 hClaim1 hClaim2 hClaim2b hClaim3 hClaim4 hClaim4b h5_combined hForge5

/-- **Proposition 1(1) (Salt-Collection Hybrid Telescoping, §3.3):**
If `H 0, H 1, ..., H q` is a sequence of hybrids with `H j ≤ H (j + 1) + eps`
for every `j < q`, then `H 0 ≤ H q + q * eps`. -/
theorem prop1_1_hybrid_telescope (H : Nat → Rat) (eps : Rat) :
    ∀ (q : Nat), (∀ j, j < q → H j ≤ H (j + 1) + eps) →
    H 0 ≤ H q + (q : Rat) * eps
  | 0, _ => by
      have h0 : ((0 : Nat) : Rat) * eps = 0 := Rat.zero_mul eps
      rw [h0, Rat.add_zero]
      exact Rat.le_refl
  | q + 1, hstep => by
      have ih := prop1_1_hybrid_telescope H eps q (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
      have hlast := hstep q (Nat.lt_succ_self q)
      have hcomb := Rat.le_trans ih (Rat.add_le_add_right.mpr hlast)
      have hcast : ((q + 1 : Nat) : Rat) * eps = eps + (q : Rat) * eps := by
        have hc : ((q + 1 : Nat) : Rat) = (1 : Rat) + (q : Rat) := by
          have : (q + 1 : Nat) = 1 + q := by omega
          rw [this]
          exact Rat.natCast_add 1 q
        rw [hc, Rat.add_mul, Rat.one_mul]
      rw [hcast, ← Rat.add_assoc]
      exact hcomb

/-- **Proposition 1(3) (Factoring `ITSR` through 256-bit `m-etcr` + `0x3 H_SUBSET`, §3.3):**
Partitioning the `ITSR` winning event on whether the forged message digest `μ*`
collides with a previously queried digest `μ_i` (`MuHit`) or is fresh (`¬ MuHit`):
`Pr[ITSR] ≤ Pr[m-etcr] + Pr[ITSR-fresh-μ]`. -/
theorem prop1_3_itsr_decomposition
    {Ω : Type} (μ : ProbMeasure Ω)
    (WinITSR MuHit : Ω → Prop)
    (advMetcr advFresh : Rat)
    (hMetcr : μ.prob (fun ω => WinITSR ω ∧ MuHit ω) ≤ advMetcr)
    (hFresh : μ.prob (fun ω => WinITSR ω ∧ ¬ MuHit ω) ≤ advFresh) :
    μ.prob WinITSR ≤ advMetcr + advFresh := by
  have hPart : ∀ ω, WinITSR ω → (WinITSR ω ∧ MuHit ω) ∨ (WinITSR ω ∧ ¬ MuHit ω) := by
    intro ω hw
    by_cases hm : MuHit ω
    · exact Or.inl ⟨hw, hm⟩
    · exact Or.inr ⟨hw, hm⟩
  have h1 := μ.mono hPart
  have h2 := μ.union_le (fun ω => WinITSR ω ∧ MuHit ω) (fun ω => WinITSR ω ∧ ¬ MuHit ω)
  have h3 := Rat.le_trans h1 h2
  have h4 := Rat.le_trans (Rat.add_le_add_right.mpr hMetcr) (Rat.add_le_add_left.mpr hFresh)
  exact Rat.le_trans h3 h4

end Blincs128
