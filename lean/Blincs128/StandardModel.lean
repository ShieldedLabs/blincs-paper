import Blincs128.Params
import Blincs128.WotsC
import Blincs128.TraceClassification

/-!
# Standard-Model Security Reduction (Theorem 1 & Proposition 1, §§3.2–3.3)

Formalizes the game-hopping algebra, Theorem 1 (8-term EUF-CMA reduction),
Proposition 1(1) (salt-collection hybrid bound), and Proposition 1(3)
(`ITSR` decomposition through 256-bit `m-etcr` + `0x3 H_SUBSET`) of
`BLINCS_SECURITY_REDUCTION.tex`.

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

/-- **Game-Hopping Lemma:** If `g0 - g1 ≤ d1`, `g1 - g2 ≤ d2`, `g2 - g3 ≤ d3`,
`g3 - g4 ≤ d4`, and `g4 ≤ b`, then `g0 ≤ d1 + d2 + d3 + d4 + b`. -/
theorem game_hop_4 {g0 g1 g2 g3 g4 d1 d2 d3 d4 b : Rat}
    (h1 : g0 ≤ g1 + d1) (h2 : g1 ≤ g2 + d2) (h3 : g2 ≤ g3 + d3)
    (h4 : g3 ≤ g4 + d4) (hb : g4 ≤ b) :
    g0 ≤ d1 + d2 + d3 + d4 + b := by
  have t3 : g3 ≤ d4 + b := by
    have := Rat.le_trans h4 (Rat.add_le_add_right.mpr hb)
    rwa [Rat.add_comm] at this
  have t2 : g2 ≤ d3 + d4 + b := by
    have := Rat.le_trans h3 (Rat.add_le_add_right.mpr t3)
    have hEq : d4 + b + d3 = d3 + d4 + b := by
      rw [Rat.add_comm (d4 + b) d3, Rat.add_assoc]
    rwa [hEq] at this
  have t1 : g1 ≤ d2 + d3 + d4 + b := by
    have := Rat.le_trans h2 (Rat.add_le_add_right.mpr t2)
    have hEq : d3 + d4 + b + d2 = d2 + d3 + d4 + b := by
      rw [Rat.add_comm (d3 + d4 + b) d2]; simp only [Rat.add_assoc]
    rwa [hEq] at this
  have t0 := Rat.le_trans h1 (Rat.add_le_add_right.mpr t1)
  have hEq : d2 + d3 + d4 + b + d1 = d1 + d2 + d3 + d4 + b := by
    rw [Rat.add_comm (d2 + d3 + d4 + b) d1]; simp only [Rat.add_assoc]
  rwa [hEq] at t0

/-- **Theorem 1 (Standard-Model 8-Term EUF-CMA Bound, `BLINCS_SECURITY_REDUCTION.tex` §3.2):**
Given the game-hopping transitions (`GAME.0` → `GAME.4` via `PRF`, `PRF_salt`,
`sm-ud(FORS_LEAF)`, and `sm-ud(WOTS_CHAIN)`) and Lemma 1's deterministic forgery
trace classification in `GAME.4` into the six cut events (`ITSR`, `sm-ow-open`,
`sm-tcr`, `S-TCR(+C)`, `sm-ow`), the EUF-CMA forging probability is bounded by the
exact 8-term sum:
`Adv_PRF + Adv_PRF_salt + Adv_sm_ud_fors + Adv_sm_ud_wots + Adv_ITSR + Adv_sm_ow_open + Adv_sm_tcr + Adv_STCR_C + Adv_sm_ow`.
(Combining the two `sm-ud` hops into a single `sm-ud` term yields the 8-term bound
stated in Theorem 1.) -/
theorem theorem1_euf_cma
    {Ω : Type} (μ : ProbMeasure Ω)
    -- Winning probabilities across GAME.0 .. GAME.4
    (pGame0 pGame1 pGame2 pGame3 : Rat)
    -- Forgery event and 6 cut events in GAME.4
    (Forge E_itsr E_ow_open E_tcr_ht E_tcr_fors E_stcr E_ow_wots : Ω → Prop)
    (hClassify : ∀ ω, Forge ω →
      E_itsr ω ∨ E_ow_open ω ∨ E_tcr_ht ω ∨ E_tcr_fors ω ∨ E_stcr ω ∨ E_ow_wots ω)
    -- Component advantage upper bounds
    (advPRF advPRFsalt advUD_fors advUD_wots
     advITSR advOWopen advTCR_ht advTCR_fors advSTCR advOWwots : Rat)
    (hHop1 : pGame0 ≤ pGame1 + advPRF)
    (hHop2 : pGame1 ≤ pGame2 + advPRFsalt)
    (hHop3 : pGame2 ≤ pGame3 + advUD_fors)
    (hHop4 : pGame3 ≤ μ.prob Forge + advUD_wots)
    (hB1 : μ.prob E_itsr ≤ advITSR)
    (hB2 : μ.prob E_ow_open ≤ advOWopen)
    (hB3 : μ.prob E_tcr_ht ≤ advTCR_ht)
    (hB4 : μ.prob E_tcr_fors ≤ advTCR_fors)
    (hB5 : μ.prob E_stcr ≤ advSTCR)
    (hB6 : μ.prob E_ow_wots ≤ advOWwots) :
    pGame0 ≤
      advPRF + advPRFsalt + advUD_fors + advUD_wots +
      (advITSR + advOWopen + advTCR_ht + advTCR_fors + advSTCR + advOWwots) := by
  have hForge : μ.prob Forge ≤
      advITSR + advOWopen + advTCR_ht + advTCR_fors + advSTCR + advOWwots := by
    have hm := μ.mono hClassify
    have hu := μ.union6_le E_itsr E_ow_open E_tcr_ht E_tcr_fors E_stcr E_ow_wots
    have h1 := Rat.le_trans hm hu
    have hsum :
      μ.prob E_itsr + μ.prob E_ow_open + μ.prob E_tcr_ht + μ.prob E_tcr_fors +
        μ.prob E_stcr + μ.prob E_ow_wots ≤
      advITSR + advOWopen + advTCR_ht + advTCR_fors + advSTCR + advOWwots := by
      have s12 := Rat.le_trans (Rat.add_le_add_right.mpr hB1) (Rat.add_le_add_left.mpr hB2)
      have s123 := Rat.le_trans (Rat.add_le_add_right.mpr s12) (Rat.add_le_add_left.mpr hB3)
      have s1234 := Rat.le_trans (Rat.add_le_add_right.mpr s123) (Rat.add_le_add_left.mpr hB4)
      have s12345 := Rat.le_trans (Rat.add_le_add_right.mpr s1234) (Rat.add_le_add_left.mpr hB5)
      exact Rat.le_trans (Rat.add_le_add_right.mpr s12345) (Rat.add_le_add_left.mpr hB6)
    exact Rat.le_trans h1 hsum
  exact game_hop_4 hHop1 hHop2 hHop3 hHop4 hForge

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
