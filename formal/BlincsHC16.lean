/-!
# BLINCS (`PID = 0x58`, 128-bit) & BLINCS-144 (`PID = 0x59`, ≥144-bit) — Lean 4 Formalization

Standalone Lean 4.36.0 formalization (core `Init` only; zero external dependencies,
zero `sorry`, zero `native_decide`, zero custom axioms) covering BOTH active `HC16` suites:
  - **BLINCS (`PID = 0x58`)**: 16 B (128-bit) nodes, `HC16` `(L = 36, w = 16, Σ = 169)`,
    FORS `15 × 2^12`, hypertree `[7, 7, 7, 7, 14]`, 6,720 B signatures, 1,276 verify comps.
  - **BLINCS-144 (`PID = 0x59`)**: 20 B (160-bit) nodes, `HC16` `(L = 44, w = 16, Σ = 219)`,
    FORS `17 × 2^12`, hypertree `[7, 7, 7, 7, 14]`, 9,712 B signatures, 1,595 verify comps.

Contents:
  - **Section 1**: Constant-sum Hypercube (`HC16`) DP, constructive unranking/ranking bijection,
    antichain & no-forward-forgery & nonzero-digit theorems, kernel-checked capacity &
    sum-minimality at fixed `L` for `0x58` (`2^128 ≤ T[36,169]`, `∀ s < 169, T[36,s] < 2^128`)
    and `0x59` (`2^160 ≤ T[44,219]`, `∀ s < 219, T[44,s] < 2^160`), SNARK `Rank_Q` integer
    witness equivalence (`csRankQ`), `Q`-table row-34/42 & peel-row (`∀ s ≤ Σ, T[L-1,s] < 2^(n-2)`)
    & `R_0` bit-width bounds, and Cortex-M33 1-row inverse-recurrence peel equivalence over `Nat`.
  - **Section 2**: Unified `Node n := Fin (2 ^ (8 * n))` binary-fold merge (= Proposition 2(2a)),
    Merkle climb merge, chain merge, hypertree completeness, non-vacuous unused-key extraction
    (`wots_unused_key_event`), visited-only address split (`htEvent_split_used_unused`),
    FORS tree classification, full EUF-CMA & SUF-CMA forgery-trace classification
    (`blincs_fresh_message_classification` = Lemma 1 & Prop 2(2b); `blincs_forgery_classification`
    = Lemma A.1), BUFF `MBS` case split with trace-pinned FORS/`H_COMMIT_NODE` collision extraction
    (`climbMerkle_distinct_idx_lca`, `blincs_mbs_case_split`), and concrete non-empty-transcript
    non-vacuity fixtures for both `PID = 0x58` and `PID = 0x59`.
  - **Section 3**: Concrete byte packers (with `< 256` byte-range proofs), semantic address
    serializers bridging Section 2's 5-component addresses into `packHdr16` via `encodeGlobalIdx`,
    **Lemma 0** (`lemma0_58_tweak_injective`, `lemma0_59_tweak_injective`, `01`/`02`/`05`/`0B`/
    `06`--`0A` injectivity & disjointness, FORS leaf & parent-tree separation), a concrete
    byte-backed `Oracles` bridge (`mkByteBackedOracles` with concrete little-endian prefix decoder
    `unpackNode` and fixed 32-byte `packLeBytes 32` digest codec, proving `unpackNode_eq_iff_take_eq`,
    `byteBacked_forsLeaf_merge`, `byteBacked_chainStep_merge`, `byteBacked_merkle_climbMerge`,
    `byteBacked_wotsOtk_foldMerge`, `byteBacked_commit_foldMerge`, and `byteBacked_hSubset_single_block`),
    **Proposition 2(1) & 2(3)** deriving `blake3Comps (serializeInternalCall ...).length = 1`
    directly from the concrete serializers across all 8 internal domains (`0x58`) / 9 internal
    domains (`0x59`) and covering all 4 multi-block-capable domains (`03 KDF_SALT`, `04 KDF_MSG`,
    raw `H_SALT`, raw `H_MSG`), plus exact arithmetic wire-size / compression-count identities.
  - **Section 4**: Kernel-checked exact-rational Abel FORS occupancy certificates (`B_{U, 2^-42}`)
    for `0x58` (`130.04` / `118.85` bits + overrun curve) and `0x59` (`147.36` / `134.69` bits
    + overrun curve), **proving** the exact untruncated `t = 4096`-term rational sum
    `abelExactSum` is sandwiched between `abelBoundLower` and `abelBound` inside the certified
    centibit interval `⌊-100 log₂ B⌋ = m`.
  - **Section 5**: Abstract ordered-additive union-bound & game-hopping algebra (`NNRat`,
    `ProbSpace`, `hybrid_telescope`) wiring `blincs_fresh_message_classification` (Lemma 1)
    into Theorem 1's 8-term EU-CMA bound (`theorem1_euf_cma_bound`, with unified single
    `epsSmtcr` and `WinG2`-scoped claim hypotheses) and Proposition 1(1)'s multi-key hybrid
    telescoping inequality (`prop1_multikey_hybrid`).
-/

set_option maxRecDepth 20000

namespace BlincsHC16

/-! ## Section 1: Constant-Sum Hypercube (`HC16`), Capacity/Minimality, `Rank_Q`, and 1-Row Peel -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem list_eq_of_ge_of_sum_eq :
    ∀ (xs ys : List Nat),
      xs.length = ys.length →
      listSum xs = listSum ys →
      (∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i]'hx ≥ ys[i]'hy) →
      xs = ys
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hsum, hge => by
      have hxy : x ≥ y := hge 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have hsub_ge : ∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i]'hx ≥ ys[i]'hy :=
        fun i hx hy => hge (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
      have hsum_ge : ∀ (as bs : List Nat), as.length = bs.length →
          (∀ i (ha : i < as.length) (hb : i < bs.length), as[i]'ha ≥ bs[i]'hb) →
          listSum as ≥ listSum bs := by
        intro as
        induction as with
        | nil => intro bs hl _; cases bs <;> simp at hl ⊢
        | cons a as' ih =>
            intro bs hl h
            cases bs with
            | nil => simp at hl
            | cons b bs' =>
                simp only [listSum]
                have h0 : a ≥ b := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                have ht := ih bs' (by simp at hl; exact hl)
                  (fun i ha hb => h (i + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb))
                omega
      have htail_ge := hsum_ge xs ys (by simp at hlen; exact hlen) hsub_ge
      simp only [listSum] at hsum
      have hx_eq : x = y := by omega
      have htail_eq := list_eq_of_ge_of_sum_eq xs ys (by simp at hlen; exact hlen) (by omega) hsub_ge
      rw [hx_eq, htail_eq]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

/-- Constant-sum antichain: distinct equal-length lists with equal sums must have some
    coordinate where `v[i] < v'[i]` (and symmetrically some coordinate where `v'[j] < v[j]`). -/
theorem hc_antichain (v v' : List Nat)
    (hlen : v.length = v'.length) (hsum : listSum v = listSum v') (hne : v ≠ v') :
    ∃ (i : Nat) (hv : i < v.length) (hv' : i < v'.length), v[i]'hv < v'[i]'hv' := by
  apply Classical.byContradiction
  intro hno
  apply hne
  apply list_eq_of_ge_of_sum_eq v v' hlen hsum
  intro i hv hv'
  apply Classical.byContradiction
  intro hlt
  exact hno ⟨i, hv, hv', by omega⟩

/-- No-forward-forgery in signing-cut orientation: if `v ≠ v'` have equal length and sum and
    every digit is `≤ w - 1`, then at some coordinate `(w - 1) - v'[i] < (w - 1) - v[i]`. -/
theorem hc_no_forward_forge (w : Nat) (v v' : List Nat)
    (hlen : v.length = v'.length) (hsum : listSum v = listSum v') (hne : v ≠ v')
    (hbnd : ∀ i (h : i < v.length), v[i]'h ≤ w - 1)
    (hbnd' : ∀ i (h : i < v'.length), v'[i]'h ≤ w - 1) :
    ∃ (i : Nat) (hv : i < v.length) (hv' : i < v'.length),
      (w - 1) - v'[i]'hv' < (w - 1) - v[i]'hv := by
  rcases hc_antichain v v' hlen hsum hne with ⟨i, hv, hv', hlt⟩
  have h1 := hbnd i hv
  have h2 := hbnd' i hv'
  exact ⟨i, hv, hv', by omega⟩

/-- Unused-key extraction: any vector with positive constant sum has a nonzero digit `v[i] > 0`,
    so `(w - 1) - v[i] < w - 1` (at least one chain must step upward from strictly below the tip). -/
theorem hc_has_nonzero_digit :
    ∀ (v : List Nat), 0 < listSum v → ∃ (i : Nat) (h : i < v.length), 0 < v[i]'h
  | [], h => by simp [listSum] at h
  | x :: xs, h => by
      simp only [listSum] at h
      by_cases hx : 0 < x
      · exact ⟨0, Nat.zero_lt_succ _, hx⟩
      · rcases hc_has_nonzero_digit xs (by omega) with ⟨j, hj, hpos⟩
        exact ⟨j + 1, Nat.succ_lt_succ hj, hpos⟩

/-! ### Exact Constant-Sum DP `csWays` and Constructive Unrank/Rank Bijection -/

def sumRange (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | a, n + 1 => f a + sumRange f (a + 1) n

theorem sumRange_add (f : Nat → Nat) (a m n : Nat) :
    sumRange f a (m + n) = sumRange f a m + sumRange f (a + m) n := by
  induction m generalizing a with
  | zero => simp [sumRange]
  | succ k ih =>
      have h1 : k + 1 + n = (k + n) + 1 := by omega
      rw [h1]
      simp only [sumRange]
      rw [ih (a + 1)]
      have h2 : a + 1 + k = a + (k + 1) := by omega
      rw [h2]
      omega

theorem sumRange_succ_last (f : Nat → Nat) (a n : Nat) :
    sumRange f a (n + 1) = sumRange f a n + f (a + n) := by
  have h := sumRange_add f a n 1
  simp only [sumRange, Nat.add_zero] at h
  exact h

theorem sumRange_congr (a n : Nat) (f g : Nat → Nat)
    (h : ∀ i, a ≤ i → i < a + n → f i = g i) :
    sumRange f a n = sumRange g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
      simp only [sumRange]
      rw [h a (Nat.le_refl a) (by omega)]
      rw [ih (a + 1) (fun i h1 h2 => h i (by omega) (by omega))]

def csWays : Nat → Nat → Nat → Nat
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | m + 1, w, s => sumRange (fun d => csWays m w (s - d)) 0 (min w (s + 1))

def csFindDigit (m w s : Nat) : Nat → Nat → Nat → (Nat × Nat)
  | 0, d, r => (d, r)
  | fuel + 1, d, r =>
      let c := csWays m w (s - d)
      if r < c then (d, r)
      else csFindDigit m w s fuel (d + 1) (r - c)

theorem csFindDigit_spec (m w s : Nat) :
    ∀ fuel d r,
      r < sumRange (fun k => csWays m w (s - k)) d fuel →
      let res := csFindDigit m w s fuel d r
      d ≤ res.1 ∧ res.1 < d + fuel ∧
      res.2 < csWays m w (s - res.1) ∧
      sumRange (fun k => csWays m w (s - k)) d (res.1 - d) + res.2 = r := by
  intro fuel
  induction fuel with
  | zero => intro d r hlt; simp [sumRange] at hlt
  | succ t ih =>
      intro d r hlt
      simp only [sumRange] at hlt
      by_cases hrc : r < csWays m w (s - d)
      · have hfd : csFindDigit m w s (t + 1) d r = (d, r) := by simp [csFindDigit, hrc]
        show d ≤ (csFindDigit m w s (t + 1) d r).1 ∧
             (csFindDigit m w s (t + 1) d r).1 < d + (t + 1) ∧
             (csFindDigit m w s (t + 1) d r).2 < csWays m w (s - (csFindDigit m w s (t + 1) d r).1) ∧
             sumRange (fun k => csWays m w (s - k)) d ((csFindDigit m w s (t + 1) d r).1 - d) +
               (csFindDigit m w s (t + 1) d r).2 = r
        rw [hfd]
        exact ⟨Nat.le_refl d, by omega, hrc, by simp [sumRange]⟩
      · have hfd : csFindDigit m w s (t + 1) d r =
            csFindDigit m w s t (d + 1) (r - csWays m w (s - d)) := by simp [csFindDigit, hrc]
        have hr' : r - csWays m w (s - d) < sumRange (fun k => csWays m w (s - k)) (d + 1) t := by omega
        rcases ih (d + 1) (r - csWays m w (s - d)) hr' with ⟨h1, h2, h3, h4⟩
        show d ≤ (csFindDigit m w s (t + 1) d r).1 ∧
             (csFindDigit m w s (t + 1) d r).1 < d + (t + 1) ∧
             (csFindDigit m w s (t + 1) d r).2 < csWays m w (s - (csFindDigit m w s (t + 1) d r).1) ∧
             sumRange (fun k => csWays m w (s - k)) d ((csFindDigit m w s (t + 1) d r).1 - d) +
               (csFindDigit m w s (t + 1) d r).2 = r
        rw [hfd]
        refine ⟨by omega, by omega, h3, ?_⟩
        have hsub : (csFindDigit m w s t (d + 1) (r - csWays m w (s - d))).1 - d =
                    1 + ((csFindDigit m w s t (d + 1) (r - csWays m w (s - d))).1 - (d + 1)) := by omega
        rw [hsub]
        have hsplit := sumRange_add (fun k => csWays m w (s - k)) d 1
          ((csFindDigit m w s t (d + 1) (r - csWays m w (s - d))).1 - (d + 1))
        simp only [sumRange, Nat.add_zero] at hsplit
        rw [hsplit]
        omega

def csUnrank : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | m + 1, w, s, r =>
      let res := csFindDigit m w s (min w (s + 1)) 0 r
      res.1 :: csUnrank m w (s - res.1) res.2

def csRank (w : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | d :: rest, s =>
      sumRange (fun k => csWays rest.length w (s - k)) 0 d + csRank w rest (s - d)

theorem csUnrank_props :
    ∀ (L w V r : Nat),
      r < csWays L w V →
      let v := csUnrank L w V r
      v.length = L ∧
      listSum v = V ∧
      (∀ i (h : i < v.length), v[i]'h ≤ w - 1) ∧
      csRank w v V = r := by
  intro L
  induction L with
  | zero =>
      intro w V r hlt
      cases V with
      | zero =>
          simp only [csWays] at hlt
          have hr0 : r = 0 := by omega
          simp [csUnrank, listSum, csRank, hr0]
      | succ _ => simp [csWays] at hlt
  | succ m ih =>
      intro w V r hlt
      simp only [csWays] at hlt
      rcases csFindDigit_spec m w V (min w (V + 1)) 0 r hlt with ⟨_, hlt_d, hr', hsum_r⟩
      simp only [Nat.zero_add, Nat.sub_zero] at hlt_d hsum_r
      rcases ih w (V - (csFindDigit m w V (min w (V + 1)) 0 r).1)
        (csFindDigit m w V (min w (V + 1)) 0 r).2 hr' with ⟨hlen, hsum, hbnd, hrank⟩
      have hd_le_V : (csFindDigit m w V (min w (V + 1)) 0 r).1 ≤ V := by omega
      have hd_lt_w : (csFindDigit m w V (min w (V + 1)) 0 r).1 < w := by omega
      simp only [csUnrank]
      refine ⟨by simp only [List.length_cons, hlen], ?_, ?_, ?_⟩
      · show (csFindDigit m w V (min w (V + 1)) 0 r).1 +
          listSum (csUnrank m w (V - (csFindDigit m w V (min w (V + 1)) 0 r).1)
            (csFindDigit m w V (min w (V + 1)) 0 r).2) = V
        rw [hsum]; omega
      · intro i hi
        cases i with
        | zero => simp; omega
        | succ j => exact hbnd j (by simp at hi; exact hi)
      · simp only [csRank]
        rw [hlen, hrank]
        exact hsum_r

theorem csUnrank_inj (L w V r1 r2 : Nat)
    (h1 : r1 < csWays L w V) (h2 : r2 < csWays L w V)
    (heq : csUnrank L w V r1 = csUnrank L w V r2) : r1 = r2 := by
  have p1 := (csUnrank_props L w V r1 h1).2.2.2
  have p2 := (csUnrank_props L w V r2 h2).2.2.2
  rw [← p1, ← p2, heq]

/-- Right inverse (`csUnrank` inverts `csRank` on every valid constant-sum vector):
    establishes a complete bijection between `{0, ..., csWays L w V - 1}` and the
    constant-sum slice `S_{L, w, V}` (used directly for SNARK `Rank_Q` soundness!). -/
theorem csRank_lt_and_unrank :
    ∀ (w : Nat) (v : List Nat) (V : Nat),
      listSum v = V →
      (∀ i (h : i < v.length), v[i]'h < w) →
      csRank w v V < csWays v.length w V ∧
      csUnrank v.length w V (csRank w v V) = v := by
  intro w v
  induction v with
  | nil =>
      intro V hsum _
      simp only [listSum] at hsum
      subst hsum
      simp [csRank, csWays, csUnrank]
  | cons d rest ih =>
      intro V hsum hbnd
      simp only [listSum] at hsum
      have hd_lt : d < w := hbnd 0 (Nat.zero_lt_succ _)
      have hd_le_V : d ≤ V := by omega
      have hrest_bnd : ∀ i (h : i < rest.length), rest[i]'h < w :=
        fun i hi => hbnd (i + 1) (Nat.succ_lt_succ hi)
      rcases ih (V - d) (by omega) hrest_bnd with ⟨hr_lt, hr_inv⟩
      have hmin : d < min w (V + 1) := by omega
      -- Show csRank < csWays
      have hsplit : sumRange (fun k => csWays rest.length w (V - k)) 0 (min w (V + 1)) =
          sumRange (fun k => csWays rest.length w (V - k)) 0 d +
          (csWays rest.length w (V - d) +
            sumRange (fun k => csWays rest.length w (V - k)) (d + 1) (min w (V + 1) - d - 1)) := by
        have hlen_split : min w (V + 1) = d + (1 + (min w (V + 1) - d - 1)) := by omega
        conv => lhs; rw [hlen_split]
        rw [sumRange_add]
        simp only [Nat.zero_add]
        rw [sumRange_add]
        simp [sumRange]
      have hrank_lt : csRank w (d :: rest) V < csWays (d :: rest).length w V := by
        simp only [csRank, List.length_cons, csWays]
        rw [hsplit]
        omega
      refine ⟨hrank_lt, ?_⟩
      -- Show csFindDigit recovers (d, csRank w rest (V - d))
      have hfind : ∀ (k : Nat) (hk : k ≤ d) (fuel : Nat) (hfuel : d < k + fuel),
          csFindDigit rest.length w V fuel k
            (sumRange (fun j => csWays rest.length w (V - j)) k (d - k) + csRank w rest (V - d)) =
          (d, csRank w rest (V - d)) := by
        intro k hk fuel
        induction fuel generalizing k with
        | zero => intro hfuel; omega
        | succ f ihf =>
            intro hfuel
            by_cases hkd : k = d
            · subst hkd
              simp only [Nat.sub_self, sumRange, Nat.zero_add, csFindDigit]
              simp [hr_lt]
            · have hkd_lt : k < d := by omega
              have hsub1 : d - k = (d - (k + 1)) + 1 := by omega
              have hsr : sumRange (fun j => csWays rest.length w (V - j)) k (d - k) =
                  csWays rest.length w (V - k) +
                  sumRange (fun j => csWays rest.length w (V - j)) (k + 1) (d - (k + 1)) := by
                have h1 : d - k = 1 + (d - (k + 1)) := by omega
                rw [h1, sumRange_add]
                simp [sumRange]
              rw [hsr]
              simp only [csFindDigit]
              have hnotlt : ¬(csWays rest.length w (V - k) +
                  sumRange (fun j => csWays rest.length w (V - j)) (k + 1) (d - (k + 1)) +
                  csRank w rest (V - d) < csWays rest.length w (V - k)) := by omega
              rw [ite_eq_right_iff.mpr (fun h => False.elim (hnotlt h))]
              have hsub_eq : csWays rest.length w (V - k) +
                  sumRange (fun j => csWays rest.length w (V - j)) (k + 1) (d - (k + 1)) +
                  csRank w rest (V - d) - csWays rest.length w (V - k) =
                  sumRange (fun j => csWays rest.length w (V - j)) (k + 1) (d - (k + 1)) +
                  csRank w rest (V - d) := by omega
              rw [hsub_eq]
              exact ihf (k + 1) (by omega) (by omega)
      simp only [List.length_cons, csUnrank, csRank]
      have hfd0 := hfind 0 (Nat.zero_le d) (min w (V + 1)) (by omega)
      simp only [Nat.sub_zero] at hfd0
      rw [hfd0]
      simp [hr_inv]

/-! ### SNARK Prefix-Sum Table `Q[m, s]` and `Rank_Q` Equivalence -/

/-- Prefix-sum table `Q[m, s] = ∑_{u = 0}^{s} csWays m w u` (used in SNARK circuits). -/
def csPrefixQ (m w s : Nat) : Nat :=
  sumRange (fun u => csWays m w u) 0 (s + 1)

theorem sumRange_rev_eq_prefixQ_sub (m w s d : Nat) (hd : d ≤ s) :
    sumRange (fun k => csWays m w (s - k)) 0 d + csPrefixQ m w (s - d) = csPrefixQ m w s := by
  induction d with
  | zero => simp [sumRange]
  | succ k ih =>
      rw [sumRange_succ_last]
      simp only [Nat.zero_add]
      have hk : k ≤ s := by omega
      have hq : csPrefixQ m w (s - k) = csPrefixQ m w (s - (k + 1)) + csWays m w (s - k) := by
        unfold csPrefixQ
        have h1 : s - k + 1 = (s - (k + 1) + 1) + 1 := by omega
        rw [h1, sumRange_succ_last]
        have h2 : 0 + (s - (k + 1) + 1) = s - k := by omega
        rw [h2]
      have hih := ih hk
      omega

/-- SNARK `Rank_Q` verifier identity: on every digit step with remaining sum `s` and digit `d ≤ s`,
    `∑_{k=0}^{d-1} T[m, s - k] = Q[m, s] - Q[m, s - d]` (zero underflow, two `Q` lookups!). -/
theorem rankQ_step_eq (m w s d : Nat) (hd : d ≤ s) :
    csPrefixQ m w s - csPrefixQ m w (s - d) = sumRange (fun k => csWays m w (s - k)) 0 d := by
  have h := sumRange_rev_eq_prefixQ_sub m w s d hd
  omega

/-- Complete SNARK `Rank_Q` function over a digit list `v` with remaining sum `s`. -/
def csRankQ (w : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | d :: rest, s =>
      (csPrefixQ rest.length w s - csPrefixQ rest.length w (s - d)) + csRankQ w rest (s - d)

theorem csRankQ_eq_csRank (w : Nat) :
    ∀ (v : List Nat) (s : Nat), listSum v ≤ s → csRankQ w v s = csRank w v s
  | [], _, _ => rfl
  | d :: rest, s, hle => by
      simp only [listSum] at hle
      simp only [csRankQ, csRank]
      rw [rankQ_step_eq rest.length w s d (by omega), csRankQ_eq_csRank w rest (s - d) (by omega)]

/-- Complete SNARK witness soundness & completeness: a witness `v` of length `L`, digits `< w`,
    sum `V` satisfies `csRankQ w v V = y` iff `v = csUnrank L w V y` (for any `y < csWays L w V`). -/
theorem snark_rankQ_iff_unrank (L w V y : Nat) (hy : y < csWays L w V) (v : List Nat)
    (hlen : v.length = L) (hsum : listSum v = V) (hbnd : ∀ i (h : i < v.length), v[i]'h < w) :
    csRankQ w v V = y ↔ v = csUnrank L w V y := by
  rw [csRankQ_eq_csRank w v V (by omega)]
  constructor
  · intro heq
    have hinv := (csRank_lt_and_unrank w v V hsum hbnd).2
    rw [heq, hlen] at hinv
    exact hinv.symm
  · intro hv
    subst hv
    exact (csUnrank_props L w V y hy).2.2.2

/-! ### Cortex-M33 1-Row Inverse-Recurrence Peel Equivalence (Exact, Zero-Underflow) -/

/-- Exact 1-row inverse-recurrence peel: recovers row `m` from row `m + 1` in ascending `s = 0..maxS`
    via `T[m, s] = (T[m+1, s] + 1_{s ≥ w} T[m, s - w]) - T[m+1, s - 1]` (zero multiplications!). -/
theorem csWays_peel_identity (m w s : Nat) (hw : 1 ≤ w) :
    csWays m w s + (if s = 0 then 0 else csWays (m + 1) w (s - 1)) =
    csWays (m + 1) w s + (if s ≥ w then csWays m w (s - w) else 0) := by
  cases s with
  | zero =>
      have hge : ¬(0 ≥ w) := by omega
      have hmin : min w 1 = 1 := by omega
      simp [csWays, hge, hmin, sumRange]
  | succ s' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      simp only [csWays]
      have hshift : sumRange (fun d => csWays m w (s' - d)) 0 (min w (s' + 1)) =
          sumRange (fun d => csWays m w (s' + 1 - d)) 1 (min w (s' + 1)) := by
        have hgen : ∀ a n, sumRange (fun d => csWays m w (s' - d)) a n =
            sumRange (fun d => csWays m w (s' + 1 - d)) (a + 1) n := by
          intro a n
          induction n generalizing a with
          | zero => rfl
          | succ r ihr =>
              simp only [sumRange]
              have hsub : s' + 1 - (a + 1) = s' - a := by omega
              rw [hsub, ihr (a + 1)]
        exact hgen 0 (min w (s' + 1))
      by_cases hge : s' + 1 ≥ w
      · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hge))]
        have hm1 : min w (s' + 1) = w := by omega
        have hm2 : min w (s' + 1 + 1) = w := by omega
        rw [hm1] at hshift ⊢
        rw [hm2]
        have hL : sumRange (fun d => csWays m w (s' + 1 - d)) 0 (w + 1) =
            csWays m w (s' + 1) + sumRange (fun d => csWays m w (s' + 1 - d)) 1 w := by
          simp [sumRange]
        have hR : sumRange (fun d => csWays m w (s' + 1 - d)) 0 (w + 1) =
            sumRange (fun d => csWays m w (s' + 1 - d)) 0 w + csWays m w (s' + 1 - w) := by
          simpa using sumRange_succ_last (fun d => csWays m w (s' + 1 - d)) 0 w
        omega
      · rw [ite_eq_right_iff.mpr (fun h => False.elim (hge h))]
        have hm1 : min w (s' + 1) = s' + 1 := by omega
        have hm2 : min w (s' + 1 + 1) = s' + 2 := by omega
        rw [hm1] at hshift ⊢
        rw [hm2]
        have hL : sumRange (fun d => csWays m w (s' + 1 - d)) 0 (s' + 2) =
            csWays m w (s' + 1) + sumRange (fun d => csWays m w (s' + 1 - d)) 1 (s' + 1) := by
          simp [sumRange]
        omega

/-- Exact non-underflow & recovery theorem for Cortex-M33 1-row ascending peel:
    `(T[m+1, s] + 1_{s ≥ w} T[m, s - w]) ≥ T[m+1, s - 1]` and subtracting yields `T[m, s]` exactly! -/
theorem csWays_peel_exact (m w s : Nat) (hw : 1 ≤ w) :
    (if s = 0 then 0 else csWays (m + 1) w (s - 1)) ≤
      csWays (m + 1) w s + (if s ≥ w then csWays m w (s - w) else 0) ∧
    (csWays (m + 1) w s + (if s ≥ w then csWays m w (s - w) else 0)) -
      (if s = 0 then 0 else csWays (m + 1) w (s - 1)) = csWays m w s := by
  have h := csWays_peel_identity m w s hw
  omega

/-! ### Fast Sliding-Window Evaluator Proved Equal to `csWays` + Kernel Capacity/Minimality Certificates -/

def csNextAux : Nat → List Nat → List Nat → Nat → List Nat → List Nat
  | 0, _, _, _, acc => acc.reverse
  | n + 1, addL, subL, win, acc =>
      let win' := win + addL.headD 0 - subL.headD 0
      csNextAux n addL.tail subL.tail win' (win' :: acc)

def csNext (w maxV : Nat) (prev : List Nat) : List Nat :=
  csNextAux (maxV + 1) prev (List.replicate w 0 ++ prev) 0 []

def csRow (w maxV : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate maxV 0
  | m + 1 => csNext w maxV (csRow w maxV m)

theorem csRow_get (w maxV : Nat) (hw : 1 ≤ w) :
    ∀ m s, s ≤ maxV → (csRow w maxV m)[s]?.getD 0 = csWays m w s := by
  have haux : ∀ (f : Nat → Nat) (n k : Nat) (addL subL acc : List Nat) (win : Nat),
      (∀ j, j < n → addL[j]?.getD 0 = f (k + j)) →
      (∀ j, j < n → subL[j]?.getD 0 = if k + j ≥ w then f (k + j - w) else 0) →
      (acc.length = k) →
      (∀ i, i < k → (acc.reverse)[i]?.getD 0 = sumRange (fun d => f (i - d)) 0 (min w (i + 1))) →
      (win = if k = 0 then 0 else sumRange (fun d => f (k - 1 - d)) 0 (min w k)) →
      ∀ s, s < k + n →
        (csNextAux n addL subL win acc)[s]?.getD 0 = sumRange (fun d => f (s - d)) 0 (min w (s + 1)) := by
    intro f n
    induction n with
    | zero =>
        intro k _ _ acc _ _ _ _ hacc _ s hs
        simp only [csNextAux]
        exact hacc s (by omega)
    | succ t ih =>
        intro k addL subL acc win hadd hsub hlen hacc hwin s hs
        simp only [csNextAux]
        have ha0 : addL.headD 0 = f k := by
          have h := hadd 0 (Nat.zero_lt_succ t)
          cases addL <;> simpa using h
        have hs0 : subL.headD 0 = if k ≥ w then f (k - w) else 0 := by
          have h := hsub 0 (Nat.zero_lt_succ t)
          cases subL <;> simpa using h
        have hwin' : win + addL.headD 0 - subL.headD 0 = sumRange (fun d => f (k - d)) 0 (min w (k + 1)) := by
          rw [ha0, hs0, hwin]
          cases k with
          | zero =>
              have hmin : min w 1 = 1 := by omega
              have hge : ¬(0 ≥ w) := by omega
              simp [hmin, hge, sumRange]
          | succ k' =>
              have hne0 : ¬(k' + 1 = 0) := Nat.succ_ne_zero k'
              have hsub1 : (fun d => f (k' + 1 - 1 - d)) = (fun d => f (k' - d)) := by
                funext d; congr 1
              rw [ite_eq_right_iff.mpr (fun h => False.elim (hne0 h)), hsub1]
              have hshift : sumRange (fun d => f (k' - d)) 0 (min w (k' + 1)) =
                            sumRange (fun d => f (k' + 1 - d)) 1 (min w (k' + 1)) := by
                have hgen : ∀ a m, sumRange (fun d => f (k' - d)) a m =
                                   sumRange (fun d => f (k' + 1 - d)) (a + 1) m := by
                  intro a m; induction m generalizing a with
                  | zero => rfl
                  | succ r ihr =>
                      simp only [sumRange]
                      have hsub' : k' + 1 - (a + 1) = k' - a := by omega
                      rw [hsub', ihr (a + 1)]
                exact hgen 0 (min w (k' + 1))
              by_cases hkw : k' + 1 ≥ w
              · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hkw))]
                have hm1 : min w (k' + 1) = w := by omega
                have hm2 : min w (k' + 1 + 1) = w := by omega
                rw [hm1] at hshift ⊢
                rw [hm2]
                have hL : sumRange (fun d => f (k' + 1 - d)) 0 (w + 1) =
                          f (k' + 1) + sumRange (fun d => f (k' + 1 - d)) 1 w := by
                  simp [sumRange]
                have hR : sumRange (fun d => f (k' + 1 - d)) 0 (w + 1) =
                          sumRange (fun d => f (k' + 1 - d)) 0 w + f (k' + 1 - w) := by
                  simpa using sumRange_succ_last (fun d => f (k' + 1 - d)) 0 w
                omega
              · rw [ite_eq_right_iff.mpr (fun h => False.elim (hkw h))]
                have hm1 : min w (k' + 1) = k' + 1 := by omega
                have hm2 : min w (k' + 1 + 1) = k' + 2 := by omega
                rw [hm1] at hshift ⊢
                rw [hm2]
                have hL : sumRange (fun d => f (k' + 1 - d)) 0 (k' + 2) =
                          f (k' + 1) + sumRange (fun d => f (k' + 1 - d)) 1 (k' + 1) := by
                  simp [sumRange]
                omega
        apply ih (k + 1) addL.tail subL.tail ((win + addL.headD 0 - subL.headD 0) :: acc)
          (win + addL.headD 0 - subL.headD 0)
        · intro j hj
          have h := hadd (j + 1) (Nat.succ_lt_succ hj)
          have hidx : (addL.tail)[j]?.getD 0 = addL[j + 1]?.getD 0 := by cases addL <;> simp
          rw [hidx, h]; congr 1; omega
        · intro j hj
          have h := hsub (j + 1) (Nat.succ_lt_succ hj)
          have hidx : (subL.tail)[j]?.getD 0 = subL[j + 1]?.getD 0 := by cases subL <;> simp
          rw [hidx, h]
          have ha : k + 1 + j = k + (j + 1) := by omega
          rw [ha]
        · simp [hlen]
        · intro i hi
          rw [List.reverse_cons]
          by_cases hik : i < k
          · have hlt_rev : i < acc.reverse.length := by simp [hlen, hik]
            rw [List.getElem?_append_left hlt_rev]
            exact hacc i hik
          · have heq_ik : i = k := by omega
            subst heq_ik
            have hle_rev : acc.reverse.length ≤ i := by simp [hlen]
            rw [List.getElem?_append_right hle_rev]
            simp only [List.length_reverse, hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            exact hwin'
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact hwin'
        · omega
  intro m
  induction m with
  | zero =>
      intro s hs
      cases s with
      | zero => simp [csRow, csWays]
      | succ s' =>
          simp only [csRow, csWays]
          have hlt : s' < (List.replicate maxV 0).length := by simp; omega
          simp [List.getElem?_eq_getElem hlt]
  | succ m' ih =>
      intro s hs
      simp only [csRow, csNext, csWays]
      apply haux (fun u => csWays m' w u) (maxV + 1) 0 (csRow w maxV m')
        (List.replicate w 0 ++ csRow w maxV m') [] 0
      · intro j hj; simpa using ih j (by omega)
      · intro j hj
        simp only [Nat.zero_add]
        by_cases hjw : j ≥ w
        · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hjw))]
          have hle : (List.replicate w 0).length ≤ j := by simp; omega
          rw [List.getElem?_append_right hle]
          simp only [List.length_replicate]
          exact ih (j - w) (by omega)
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hjw h))]
          have hlt : j < (List.replicate w 0).length := by simp; omega
          rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
          simp
      · rfl
      · intro i hi; omega
      · rfl
      · omega

theorem csRow_length (w maxV : Nat) : ∀ m, (csRow w maxV m).length = maxV + 1 := by
  have haux_len : ∀ n addL subL win acc, (csNextAux n addL subL win acc).length = acc.length + n := by
    intro n; induction n with
    | zero => intro _ _ _ acc; simp [csNextAux]
    | succ t ih =>
        intro addL subL win acc
        simp only [csNextAux]
        rw [ih]; simp; omega
  intro m; cases m with
  | zero => simp [csRow]
  | succ m' => simp [csRow, csNext, haux_len]

/-- Helper connecting `sumList (csRow w maxV m)` directly to `csPrefixQ m w maxV`. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_eq_sumRange : ∀ (l : List Nat),
    sumList l = sumRange (fun i => l[i]?.getD 0) 0 l.length
  | [] => rfl
  | x :: xs => by
      simp only [sumList, List.length_cons, sumRange]
      have htail : sumRange (fun i => (x :: xs)[i]?.getD 0) 1 xs.length =
          sumRange (fun i => xs[i]?.getD 0) 0 xs.length := by
        have hgen : ∀ a n, sumRange (fun i => (x :: xs)[i]?.getD 0) (a + 1) n =
            sumRange (fun i => xs[i]?.getD 0) a n := by
          intro a n; induction n generalizing a with
          | zero => rfl
          | succ r ihr => simp only [sumRange]; rw [ihr (a + 1)]; rfl
        exact hgen 0 xs.length
      rw [htail, sumList_eq_sumRange xs]; rfl

theorem sumList_csRow_eq_prefixQ (m w maxV : Nat) (hw : 1 ≤ w) :
    sumList (csRow w maxV m) = csPrefixQ m w maxV := by
  rw [sumList_eq_sumRange, csRow_length]
  unfold csPrefixQ
  apply sumRange_congr
  intro i _ hi
  exact csRow_get w maxV hw m i (by omega)

/-- Helper: if `l.all p = true` then `p (l[i]?.getD 0) = true` for every `i < l.length`. -/
theorem all_lt_getD {l : List Nat} {B : Nat} (hall : l.all (fun x => decide (x < B)) = true) :
    ∀ i, i < l.length → l[i]?.getD 0 < B := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
      intro i hi
      cases i with
      | zero => simpa using hall.1
      | succ j => exact ih hall.2 j (by simp at hi; omega)

/-- **Kernel-checked capacity & sum-minimality (at fixed `L`) for BLINCS (`0x58`) and BLINCS-144 (`0x59`)**
    (zero `sorry`, zero `native_decide`!). -/
theorem hc16_58_capacity : 2 ^ 128 ≤ csWays 36 16 169 := by
  rw [← csRow_get 16 169 (by omega) 36 169 (Nat.le_refl 169)]
  decide

theorem hc16_58_minimal : csWays 36 16 168 < 2 ^ 128 := by
  rw [← csRow_get 16 168 (by omega) 36 168 (Nat.le_refl 168)]
  decide

theorem hc16_58_minimal_all : ∀ s < 169, csWays 36 16 s < 2 ^ 128 := by
  have hall : (csRow 16 168 36).all (fun x => decide (x < 2 ^ 128)) = true := by decide
  intro s hs
  rw [← csRow_get 16 168 (by omega) 36 s (by omega)]
  exact all_lt_getD hall s (by rw [csRow_length]; omega)

theorem hc16_59_capacity : 2 ^ 160 ≤ csWays 44 16 219 := by
  rw [← csRow_get 16 219 (by omega) 44 219 (Nat.le_refl 219)]
  decide

theorem hc16_59_minimal : csWays 44 16 218 < 2 ^ 160 := by
  rw [← csRow_get 16 218 (by omega) 44 218 (Nat.le_refl 218)]
  decide

theorem hc16_59_minimal_all : ∀ s < 219, csWays 44 16 s < 2 ^ 160 := by
  have hall : (csRow 16 218 44).all (fun x => decide (x < 2 ^ 160)) = true := by decide
  intro s hs
  rw [← csRow_get 16 218 (by omega) 44 s (by omega)]
  exact all_lt_getD hall s (by rw [csRow_length]; omega)

/-- **Kernel-checked SNARK `Q`-table entry bounds for rows `L - 2` (`Q[34,169] < 2^126`, `Q[42,219] < 2^158`;
    the first digit `v_0` uses `R_0` rather than row `L - 1` of `Q`)** and full Cortex-M33 peel-row
    upper bounds (`∀ s ≤ 169, T[35,s] < 2^126`; `∀ s ≤ 219, T[43,s] < 2^158`). -/
theorem q58_max_lt_2_126 : csPrefixQ 34 16 169 < 2 ^ 126 := by
  rw [← sumList_csRow_eq_prefixQ 34 16 169 (by omega)]
  decide

theorem q59_max_lt_2_158 : csPrefixQ 42 16 219 < 2 ^ 158 := by
  rw [← sumList_csRow_eq_prefixQ 42 16 219 (by omega)]
  decide

theorem peel58_row35_lt_2_126 : ∀ s ≤ 169, csWays 35 16 s < 2 ^ 126 := by
  have hall : (csRow 16 169 35).all (fun x => decide (x < 2 ^ 126)) = true := by decide
  intro s hs
  rw [← csRow_get 16 169 (by omega) 35 s hs]
  exact all_lt_getD hall s (by rw [csRow_length]; omega)

theorem peel59_row43_lt_2_158 : ∀ s ≤ 219, csWays 43 16 s < 2 ^ 158 := by
  have hall : (csRow 16 219 43).all (fun x => decide (x < 2 ^ 158)) = true := by decide
  intro s hs
  rw [← csRow_get 16 219 (by omega) 43 s hs]
  exact all_lt_getD hall s (by rw [csRow_length]; omega)

/-- Exact `R_0` bounds confirming `v_0 ∈ {0..14}` for both `0x58` and `0x59` (`R_0[14] < 2^n < R_0[15]`),
    stated directly on `csWays` and discharged via `csRow_get` + `decide`. -/
theorem r0_58_14_lt_2_128 :
    sumRange (fun j => csWays 35 16 (169 - j)) 0 14 < 2 ^ 128 := by
  have hEq : sumRange (fun j => csWays 35 16 (169 - j)) 0 14 =
      sumRange (fun j => (csRow 16 169 35)[169 - j]?.getD 0) 0 14 := by
    apply sumRange_congr
    intro j _ hj
    exact (csRow_get 16 169 (by omega) 35 (169 - j) (by omega)).symm
  rw [hEq]; decide

theorem r0_58_15_gt_2_128 :
    2 ^ 128 < sumRange (fun j => csWays 35 16 (169 - j)) 0 15 := by
  have hEq : sumRange (fun j => csWays 35 16 (169 - j)) 0 15 =
      sumRange (fun j => (csRow 16 169 35)[169 - j]?.getD 0) 0 15 := by
    apply sumRange_congr
    intro j _ hj
    exact (csRow_get 16 169 (by omega) 35 (169 - j) (by omega)).symm
  rw [hEq]; decide

theorem r0_59_14_lt_2_160 :
    sumRange (fun j => csWays 43 16 (219 - j)) 0 14 < 2 ^ 160 := by
  have hEq : sumRange (fun j => csWays 43 16 (219 - j)) 0 14 =
      sumRange (fun j => (csRow 16 219 43)[219 - j]?.getD 0) 0 14 := by
    apply sumRange_congr
    intro j _ hj
    exact (csRow_get 16 219 (by omega) 43 (219 - j) (by omega)).symm
  rw [hEq]; decide

theorem r0_59_15_gt_2_160 :
    2 ^ 160 < sumRange (fun j => csWays 43 16 (219 - j)) 0 15 := by
  have hEq : sumRange (fun j => csWays 43 16 (219 - j)) 0 15 =
      sumRange (fun j => (csRow 16 219 43)[219 - j]?.getD 0) 0 15 := by
    apply sumRange_congr
    intro j _ hj
    exact (csRow_get 16 219 (by omega) 43 (219 - j) (by omega)).symm
  rw [hEq]; decide

/-! ## Section 4: Exact-Rational Abel FORS Occupancy Certificates (`B_{U, 2^-42}`)

Certifies the **EXACT UNTRUNCATED** `t = 4096`-term rational Abel sum
`abelExactSum uExp hBits t k nExp = ∑_{r=1}^{t} (P_r - P_{r-1}) min(1, A_r)`
where `P_r = r^k / t^k` and `A_r = (U · 2^hBits) ∏_{j=1}^r (N - j + 1) / (j · 2^hBits)`:
  1. Proves positive-denominator invariants and exact rational value semantics (`qLe`, `qEq`, zero
     truncating subtraction on `P_r ≥ P_{r-1}` and `1 ≥ P_C`) for `QPos`;
  2. Proves the exact two-sided sandwich `abelBoundLower ≤ abelExactSum ≤ abelBound` for every
     valid cutoff `1 ≤ C ≤ t ≤ 2^nExp` past the decay threshold `2^nExp ≤ (C + 1) · 2^hBits + C`;
  3. Discharges the 10 endpoint checks via `by decide` and combines them with the algebraic
     sandwich theorem `abel_exactSum_centibit` (using only standard Lean core axioms; zero
     `sorryAx`, zero `native_decide`) to certify `checkNegLog2x100 (abelExactSum ...) m = true`
     for the FULL untruncated `t = 4096`-term sum!
  (Scope note: these are exact arithmetic certificates for the Abel sum formula `B_{U, 2^-42}`;
   the probabilistic reduction from the FORS occupancy experiment to `B_{U, 2^-42}` is proved in the papers.) -/

structure QPos where
  num : Nat
  den : Nat
  deriving DecidableEq

def qRed (x : QPos) : QPos :=
  let g := Nat.gcd x.num x.den
  if g == 0 then x else ⟨x.num / g, x.den / g⟩

def qAdd (a b : QPos) : QPos := qRed ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def qSub (a b : QPos) : QPos := qRed ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def qMul (a b : QPos) : QPos := qRed ⟨a.num * b.num, a.den * b.den⟩
def qMin1 (a : QPos) : QPos := if a.num < a.den then a else ⟨1, 1⟩

def qLe (a b : QPos) : Prop := a.num * b.den ≤ b.num * a.den
def qEq (a b : QPos) : Prop := a.num * b.den = b.num * a.den

theorem qRed_pos (x : QPos) (hx : 0 < x.den) : 0 < (qRed x).den := by
  unfold qRed; dsimp only
  have hg : 0 < Nat.gcd x.num x.den := Nat.gcd_pos_of_pos_right x.num hx
  have hne : (Nat.gcd x.num x.den == 0) = false := beq_false_of_ne (Nat.ne_of_gt hg)
  rw [hne]; simp only [Bool.false_eq_true, ite_false]
  have hdvd : Nat.gcd x.num x.den ∣ x.den := Nat.gcd_dvd_right x.num x.den
  have hle : Nat.gcd x.num x.den ≤ x.den := Nat.le_of_dvd hx hdvd
  exact Nat.div_pos hle hg

theorem qRed_eq (x : QPos) (hx : 0 < x.den) : qEq (qRed x) x := by
  unfold qRed qEq; dsimp only
  have hg : 0 < Nat.gcd x.num x.den := Nat.gcd_pos_of_pos_right x.num hx
  have hne : (Nat.gcd x.num x.den == 0) = false := beq_false_of_ne (Nat.ne_of_gt hg)
  rw [hne]; simp only [Bool.false_eq_true, ite_false]
  have h1 : x.num / Nat.gcd x.num x.den * Nat.gcd x.num x.den = x.num :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left x.num x.den)
  have h2 : x.den / Nat.gcd x.num x.den * Nat.gcd x.num x.den = x.den :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right x.num x.den)
  have hmul : (x.num / Nat.gcd x.num x.den * x.den) * Nat.gcd x.num x.den =
      (x.num * (x.den / Nat.gcd x.num x.den)) * Nat.gcd x.num x.den := by
    calc (x.num / Nat.gcd x.num x.den * x.den) * Nat.gcd x.num x.den
        = (x.num / Nat.gcd x.num x.den * Nat.gcd x.num x.den) * x.den := by
            rw [Nat.mul_right_comm]
      _ = x.num * x.den := by rw [h1]
      _ = x.num * (x.den / Nat.gcd x.num x.den * Nat.gcd x.num x.den) := by rw [h2]
      _ = (x.num * (x.den / Nat.gcd x.num x.den)) * Nat.gcd x.num x.den := by rw [Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right hg hmul

theorem qAdd_pos {a b : QPos} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (qAdd a b).den :=
  qRed_pos _ (Nat.mul_pos ha hb)

theorem qSub_pos {a b : QPos} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (qSub a b).den :=
  qRed_pos _ (Nat.mul_pos ha hb)

theorem qMul_pos {a b : QPos} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (qMul a b).den :=
  qRed_pos _ (Nat.mul_pos ha hb)

theorem qMin1_pos {a : QPos} (ha : 0 < a.den) : 0 < (qMin1 a).den := by
  unfold qMin1; split
  · exact ha
  · decide

theorem qLe_refl (a : QPos) : qLe a a := Nat.le_refl _

theorem qLe_trans {a b c : QPos} (hb : 0 < b.den) (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den hbc
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := Nat.mul_right_comm _ _ _
  have h3 : a.num * b.den * c.den ≤ c.num * b.den * a.den := Nat.le_trans h1 (by rw [hmid]; exact h2)
  rw [Nat.mul_right_comm a.num b.den c.den, Nat.mul_right_comm c.num b.den a.den] at h3
  exact Nat.le_of_mul_le_mul_right h3 hb

theorem qEq_symm {a b : QPos} (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans {a b c : QPos} (hb : 0 < b.den) (hab : qEq a b) (hbc : qEq b c) : qEq a c :=
  Nat.le_antisymm (qLe_trans hb (Nat.le_of_eq hab) (Nat.le_of_eq hbc))
                  (qLe_trans hb (Nat.le_of_eq hbc.symm) (Nat.le_of_eq hab.symm))

theorem qLe_of_qEq {a b : QPos} (h : qEq a b) : qLe a b := Nat.le_of_eq h

theorem qLe_add_right (a b : QPos) (ha : 0 < a.den) (hb : 0 < b.den) : qLe a (qAdd a b) := by
  have hraw : qLe a ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩ := by
    show a.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * a.den
    rw [Nat.add_mul, Nat.mul_right_comm a.num b.den a.den, ← Nat.mul_assoc a.num a.den b.den]
    exact Nat.le_add_right _ _
  exact qLe_trans (Nat.mul_pos ha hb) hraw (qLe_of_qEq (qEq_symm (qRed_eq _ (Nat.mul_pos ha hb))))

theorem qAdd_le_add {a b c d : QPos} (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den) (hd : 0 < d.den)
    (h1 : qLe a b) (h2 : qLe c d) : qLe (qAdd a c) (qAdd b d) := by
  have hraw : qLe ⟨a.num * c.den + c.num * a.den, a.den * c.den⟩
                  ⟨b.num * d.den + d.num * b.den, b.den * d.den⟩ := by
    show (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
         (b.num * d.den + d.num * b.den) * (a.den * c.den)
    have ha' := Nat.mul_le_mul_right (c.den * d.den) h1
    have hc' := Nat.mul_le_mul_right (a.den * b.den) h2
    have hL : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
        (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by
      rw [Nat.add_mul]
      have l1 : (a.num * c.den) * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
        simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm c.den b.den d.den]
      have l2 : (c.num * a.den) * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
        rw [Nat.mul_comm b.den d.den]; simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm a.den d.den b.den]
      rw [l1, l2]
    have hR : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
        (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) := by
      rw [Nat.add_mul]
      have r1 : (b.num * d.den) * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
        simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm d.den a.den c.den, Nat.mul_comm d.den c.den]
      have r2 : (d.num * b.den) * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
        rw [Nat.mul_comm a.den c.den]; simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm b.den c.den a.den, Nat.mul_comm b.den a.den]
      rw [r1, r2]
    rw [hL, hR]; exact Nat.add_le_add ha' hc'
  exact qLe_trans (Nat.mul_pos ha hc) (qLe_of_qEq (qRed_eq _ (Nat.mul_pos ha hc)))
    (qLe_trans (Nat.mul_pos hb hd) hraw (qLe_of_qEq (qEq_symm (qRed_eq _ (Nat.mul_pos hb hd)))))

theorem qMul_le_mul {a b c d : QPos} (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den) (hd : 0 < d.den)
    (h1 : qLe a b) (h2 : qLe c d) : qLe (qMul a c) (qMul b d) := by
  have hraw : qLe ⟨a.num * c.num, a.den * c.den⟩ ⟨b.num * d.num, b.den * d.den⟩ := by
    show (a.num * c.num) * (b.den * d.den) ≤ (b.num * d.num) * (a.den * c.den)
    have hmul := Nat.mul_le_mul h1 h2
    have hL : (a.num * b.den) * (c.num * d.den) = (a.num * c.num) * (b.den * d.den) := by
      simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm b.den c.num d.den]
    have hR : (b.num * a.den) * (d.num * c.den) = (b.num * d.num) * (a.den * c.den) := by
      simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm a.den d.num c.den]
    rw [← hL, ← hR]; exact hmul
  exact qLe_trans (Nat.mul_pos ha hc) (qLe_of_qEq (qRed_eq _ (Nat.mul_pos ha hc)))
    (qLe_trans (Nat.mul_pos hb hd) hraw (qLe_of_qEq (qEq_symm (qRed_eq _ (Nat.mul_pos hb hd)))))

theorem qAdd_congr {a b c d : QPos} (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den) (hd : 0 < d.den)
    (h1 : qEq a b) (h2 : qEq c d) : qEq (qAdd a c) (qAdd b d) :=
  Nat.le_antisymm (qAdd_le_add ha hb hc hd (qLe_of_qEq h1) (qLe_of_qEq h2))
                  (qAdd_le_add hb ha hd hc (qLe_of_qEq h1.symm) (qLe_of_qEq h2.symm))

theorem qMul_congr {a b c d : QPos} (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den) (hd : 0 < d.den)
    (h1 : qEq a b) (h2 : qEq c d) : qEq (qMul a c) (qMul b d) :=
  Nat.le_antisymm (qMul_le_mul ha hb hc hd (qLe_of_qEq h1) (qLe_of_qEq h2))
                  (qMul_le_mul hb ha hd hc (qLe_of_qEq h1.symm) (qLe_of_qEq h2.symm))

theorem qMin1_le_self (a : QPos) : qLe (qMin1 a) a := by
  unfold qMin1 qLe; split
  · exact Nat.le_refl _
  · rename_i hge; simp only [Nat.one_mul, Nat.mul_one]; omega

theorem qMin1_congr {a b : QPos} (ha : 0 < a.den) (hb : 0 < b.den) (h : qEq a b) :
    qEq (qMin1 a) (qMin1 b) := by
  unfold qMin1
  by_cases ha1 : a.num < a.den
  · have hb1 : b.num < b.den := by
      have hm : b.num * a.den < b.den * a.den := by
        rw [← h, Nat.mul_comm b.den a.den]; exact Nat.mul_lt_mul_of_pos_right ha1 hb
      exact Nat.lt_of_mul_lt_mul_right hm
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn ha1)),
        ite_eq_left_iff.mpr (fun hn => False.elim (hn hb1))]
    exact h
  · have hb1 : ¬ (b.num < b.den) := by
      intro hlt
      have hm : a.num * b.den < a.den * b.den := by
        rw [h, Nat.mul_comm a.den b.den]; exact Nat.mul_lt_mul_of_pos_right hlt ha
      exact ha1 (Nat.lt_of_mul_lt_mul_right hm)
    rw [ite_eq_right_iff.mpr (fun h0 => False.elim (ha1 h0)),
        ite_eq_right_iff.mpr (fun h0 => False.elim (hb1 h0))]
    rfl

theorem qAdd_assoc_eq (a b c : QPos) (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den) :
    qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  have hab := qRed_eq ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩ (Nat.mul_pos ha hb)
  have hbc := qRed_eq ⟨b.num * c.den + c.num * b.den, b.den * c.den⟩ (Nat.mul_pos hb hc)
  have hL := qAdd_congr (qAdd_pos ha hb) (Nat.mul_pos ha hb) hc hc hab rfl
  have hR := qAdd_congr ha ha (qAdd_pos hb hc) (Nat.mul_pos hb hc) rfl hbc
  have hrawL : qEq (qAdd ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩ c)
                   ⟨(a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den),
                    (a.den * b.den) * c.den⟩ :=
    qRed_eq _ (Nat.mul_pos (Nat.mul_pos ha hb) hc)
  have hrawR : qEq (qAdd a ⟨b.num * c.den + c.num * b.den, b.den * c.den⟩)
                   ⟨a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den,
                    a.den * (b.den * c.den)⟩ :=
    qRed_eq _ (Nat.mul_pos ha (Nat.mul_pos hb hc))
  have hmid : qEq ⟨(a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den), (a.den * b.den) * c.den⟩
                  ⟨a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den, a.den * (b.den * c.den)⟩ := by
    show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
    have hnum : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
        a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
      simp only [Nat.add_mul, Nat.mul_assoc]
      rw [Nat.mul_comm a.den c.den, Nat.mul_comm a.den b.den, Nat.add_assoc]
    rw [hnum, Nat.mul_assoc a.den b.den c.den]
  exact qEq_trans (qAdd_pos (Nat.mul_pos ha hb) hc) hL
    (qEq_trans (Nat.mul_pos (Nat.mul_pos ha hb) hc) hrawL
      (qEq_trans (Nat.mul_pos ha (Nat.mul_pos hb hc)) hmid
        (qEq_trans (qAdd_pos ha (Nat.mul_pos hb hc)) (qEq_symm hrawR) (qEq_symm hR))))

theorem qAdd_qSub_eq (a b c : QPos) (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den)
    (hcb : qLe c b) (hba : qLe b a) :
    qEq (qAdd (qSub b c) (qSub a b)) (qSub a c) := by
  have hbc := qRed_eq ⟨b.num * c.den - c.num * b.den, b.den * c.den⟩ (Nat.mul_pos hb hc)
  have hab := qRed_eq ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩ (Nat.mul_pos ha hb)
  have hL := qAdd_congr (qSub_pos hb hc) (Nat.mul_pos hb hc) (qSub_pos ha hb) (Nat.mul_pos ha hb) hbc hab
  have hrawL := qRed_eq ⟨(b.num * c.den - c.num * b.den) * (a.den * b.den) +
                         (a.num * b.den - b.num * a.den) * (b.den * c.den),
                         (b.den * c.den) * (a.den * b.den)⟩
                         (Nat.mul_pos (Nat.mul_pos hb hc) (Nat.mul_pos ha hb))
  have hrawR := qRed_eq ⟨a.num * c.den - c.num * a.den, a.den * c.den⟩ (Nat.mul_pos ha hc)
  have hmid : qEq ⟨(b.num * c.den - c.num * b.den) * (a.den * b.den) +
                   (a.num * b.den - b.num * a.den) * (b.den * c.den),
                   (b.den * c.den) * (a.den * b.den)⟩
                  ⟨a.num * c.den - c.num * a.den, a.den * c.den⟩ := by
    show ((b.num * c.den - c.num * b.den) * (a.den * b.den) +
          (a.num * b.den - b.num * a.den) * (b.den * c.den)) * (a.den * c.den) =
         (a.num * c.den - c.num * a.den) * ((b.den * c.den) * (a.den * b.den))
    have h1 : (b.num * c.den - c.num * b.den) * (a.den * b.den) =
        b.num * c.den * a.den * b.den - c.num * b.den * a.den * b.den := by
      rw [Nat.sub_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have h2 : (a.num * b.den - b.num * a.den) * (b.den * c.den) =
        a.num * b.den * b.den * c.den - b.num * a.den * b.den * c.den := by
      rw [Nat.sub_mul, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hle1 : c.num * b.den * a.den * b.den ≤ b.num * c.den * a.den * b.den :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcb)
    have hle2 : b.num * a.den * b.den * c.den ≤ a.num * b.den * b.den * c.den :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hba)
    have hsame : b.num * c.den * a.den * b.den = b.num * a.den * b.den * c.den := by
      simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm c.den a.den b.den, Nat.mul_comm c.den b.den]
    have hnum_eq : (b.num * c.den - c.num * b.den) * (a.den * b.den) +
        (a.num * b.den - b.num * a.den) * (b.den * c.den) =
        (a.num * c.den - c.num * a.den) * (b.den * b.den) := by
      rw [h1, h2, hsame]
      have htel : (b.num * a.den * b.den * c.den - c.num * b.den * a.den * b.den) +
          (a.num * b.den * b.den * c.den - b.num * a.den * b.den * c.den) =
          a.num * b.den * b.den * c.den - c.num * b.den * a.den * b.den := by
        rw [hsame] at hle1; omega
      rw [htel, Nat.sub_mul]
      have ha' : a.num * b.den * b.den * c.den = a.num * c.den * (b.den * b.den) := by
        simp only [Nat.mul_assoc]
        rw [Nat.mul_left_comm b.den b.den c.den, Nat.mul_comm b.den c.den, Nat.mul_left_comm b.den c.den b.den]
      have hc' : c.num * b.den * a.den * b.den = c.num * a.den * (b.den * b.den) := by
        simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm b.den a.den b.den]
      rw [ha', hc']
    rw [hnum_eq]
    have hden_eq : (b.den * c.den) * (a.den * b.den) = (b.den * b.den) * (a.den * c.den) := by
      simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm c.den a.den b.den, Nat.mul_comm c.den b.den,
        Nat.mul_left_comm b.den a.den c.den]
    rw [hden_eq, Nat.mul_assoc]
  exact qEq_trans (qAdd_pos (Nat.mul_pos hb hc) (Nat.mul_pos ha hb)) hL
    (qEq_trans (Nat.mul_pos (Nat.mul_pos hb hc) (Nat.mul_pos ha hb)) hrawL
      (qEq_trans (Nat.mul_pos ha hc) hmid (qEq_symm hrawR)))

theorem qAdd_mul_right_eq (a b c : QPos) (ha : 0 < a.den) (hb : 0 < b.den) (hc : 0 < c.den) :
    qEq (qAdd (qMul a c) (qMul b c)) (qMul (qAdd a b) c) := by
  have hac := qRed_eq ⟨a.num * c.num, a.den * c.den⟩ (Nat.mul_pos ha hc)
  have hbc := qRed_eq ⟨b.num * c.num, b.den * c.den⟩ (Nat.mul_pos hb hc)
  have hab := qRed_eq ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩ (Nat.mul_pos ha hb)
  have hL := qAdd_congr (qMul_pos ha hc) (Nat.mul_pos ha hc) (qMul_pos hb hc) (Nat.mul_pos hb hc) hac hbc
  have hR := qMul_congr (qAdd_pos ha hb) (Nat.mul_pos ha hb) hc hc hab rfl
  have hrawL : qEq (qAdd ⟨a.num * c.num, a.den * c.den⟩ ⟨b.num * c.num, b.den * c.den⟩)
                   ⟨(a.num * c.num) * (b.den * c.den) + (b.num * c.num) * (a.den * c.den),
                    (a.den * c.den) * (b.den * c.den)⟩ :=
    qRed_eq _ (Nat.mul_pos (Nat.mul_pos ha hc) (Nat.mul_pos hb hc))
  have hrawR : qEq (qMul ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩ c)
                   ⟨(a.num * b.den + b.num * a.den) * c.num, (a.den * b.den) * c.den⟩ :=
    qRed_eq _ (Nat.mul_pos (Nat.mul_pos ha hb) hc)
  have hmid : qEq ⟨(a.num * c.num) * (b.den * c.den) + (b.num * c.num) * (a.den * c.den),
                   (a.den * c.den) * (b.den * c.den)⟩
                  ⟨(a.num * b.den + b.num * a.den) * c.num, (a.den * b.den) * c.den⟩ := by
    show ((a.num * c.num) * (b.den * c.den) + (b.num * c.num) * (a.den * c.den)) * ((a.den * b.den) * c.den) =
         ((a.num * b.den + b.num * a.den) * c.num) * ((a.den * c.den) * (b.den * c.den))
    have hnum : (a.num * c.num) * (b.den * c.den) + (b.num * c.num) * (a.den * c.den) =
        ((a.num * b.den + b.num * a.den) * c.num) * c.den := by
      rw [Nat.add_mul, Nat.add_mul]
      have t1 : (a.num * c.num) * (b.den * c.den) = a.num * b.den * c.num * c.den := by
        simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm c.num b.den c.den]
      have t2 : (b.num * c.num) * (a.den * c.den) = b.num * a.den * c.num * c.den := by
        simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm c.num a.den c.den]
      rw [t1, t2]
    have hden : (a.den * c.den) * (b.den * c.den) = c.den * ((a.den * b.den) * c.den) := by
      simp only [Nat.mul_assoc]
      rw [Nat.mul_left_comm a.den c.den (b.den * c.den)]
    rw [hnum, hden, Nat.mul_assoc]
  exact qEq_trans (qAdd_pos (Nat.mul_pos ha hc) (Nat.mul_pos hb hc)) hL
    (qEq_trans (Nat.mul_pos (Nat.mul_pos ha hc) (Nat.mul_pos hb hc)) hrawL
      (qEq_trans (Nat.mul_pos (Nat.mul_pos ha hb) hc) hmid
        (qEq_trans (qMul_pos (Nat.mul_pos ha hb) hc) (qEq_symm hrawR) (qEq_symm hR))))

def abelLoop (addTail : Bool) (k t nVal hBits cutoff : Nat) : Nat → QPos → QPos → QPos → QPos
  | 0, ar, pPrev, tot => if addTail then qAdd tot (qMul (qSub ⟨1, 1⟩ pPrev) ar) else tot
  | fuel + 1, ar, pPrev, tot =>
      let r := cutoff - fuel
      let ar' := qMul ar ⟨nVal - r + 1, r * (2 ^ hBits)⟩
      let pr := qRed ⟨r ^ k, t ^ k⟩
      let dp := qSub pr pPrev
      let tot' := qAdd tot (qMul dp (qMin1 ar'))
      abelLoop addTail k t nVal hBits cutoff fuel ar' pr tot'

/-- Upper tail-majorized rational Abel evaluator (`+ (1 - P_C) A_C`). -/
def abelBound (uExp hBits t k nExp cutoff : Nat) : QPos :=
  abelLoop true k t (2 ^ nExp) hBits cutoff cutoff ⟨2 ^ (uExp + hBits), 1⟩ ⟨0, 1⟩ ⟨0, 1⟩

/-- Non-strict lower partial-sum rational Abel evaluator (`r = 1..cutoff`, no tail). -/
def abelBoundLower (uExp hBits t k nExp cutoff : Nat) : QPos :=
  abelLoop false k t (2 ^ nExp) hBits cutoff cutoff ⟨2 ^ (uExp + hBits), 1⟩ ⟨0, 1⟩ ⟨0, 1⟩

/-- Exact recurrence for `A_r = (U · 2^hBits) ∏_{j=1}^r (N - j + 1) / (j · 2^hBits)` (with `0` for `r > N`). -/
def abelAr (uExp hBits nVal : Nat) : Nat → QPos
  | 0 => ⟨2 ^ (uExp + hBits), 1⟩
  | r + 1 => qMul (abelAr uExp hBits nVal r) ⟨if r < nVal then nVal - r else 0, (r + 1) * (2 ^ hBits)⟩

def abelPr (k t r : Nat) : QPos := qRed ⟨r ^ k, t ^ k⟩

/-- Exact partial Abel sum `∑_{r=1}^{m} (P_r - P_{r-1}) min(1, A_r)`. -/
def abelPartial (uExp hBits t k nVal : Nat) : Nat → QPos
  | 0 => ⟨0, 1⟩
  | r + 1 =>
      qAdd (abelPartial uExp hBits t k nVal r)
           (qMul (qSub (abelPr k t (r + 1)) (abelPr k t r)) (qMin1 (abelAr uExp hBits nVal (r + 1))))

/-- **Exact untruncated `t`-term rational Abel sum `B_{U, 2^-hBits}` (`r = 1..t`, `t = 4096`)!** -/
def abelExactSum (uExp hBits t k nExp : Nat) : QPos :=
  abelPartial uExp hBits t k (2 ^ nExp) t

theorem abelAr_pos (uExp hBits nVal : Nat) : ∀ r, 0 < (abelAr uExp hBits nVal r).den
  | 0 => Nat.zero_lt_one
  | r + 1 => qMul_pos (abelAr_pos uExp hBits nVal r) (Nat.mul_pos (Nat.succ_pos r) (Nat.two_pow_pos hBits))

theorem abelPr_pos (k t : Nat) (ht : 0 < t) (r : Nat) : 0 < (abelPr k t r).den :=
  qRed_pos _ (Nat.pow_pos ht)

theorem abelPartial_pos (uExp hBits t k nVal : Nat) (ht : 0 < t) :
    ∀ m, 0 < (abelPartial uExp hBits t k nVal m).den
  | 0 => Nat.zero_lt_one
  | r + 1 => qAdd_pos (abelPartial_pos uExp hBits t k nVal ht r)
      (qMul_pos (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r))
        (qMin1_pos (abelAr_pos uExp hBits nVal (r + 1))))

theorem abelLoop_pos (addTail : Bool) (k t nVal hBits cutoff : Nat) (ht : 0 < t) :
    ∀ fuel ar pPrev tot, fuel ≤ cutoff → 0 < ar.den → 0 < pPrev.den → 0 < tot.den →
      0 < (abelLoop addTail k t nVal hBits cutoff fuel ar pPrev tot).den
  | 0, ar, pPrev, tot, _, har, hp, htot => by
      simp only [abelLoop]
      cases addTail
      · exact htot
      · exact qAdd_pos htot (qMul_pos (qSub_pos Nat.zero_lt_one hp) har)
  | fuel + 1, ar, pPrev, tot, hle, har, hp, htot => by
      simp only [abelLoop]
      have hr : 0 < cutoff - fuel := by omega
      have har' : 0 < (qMul ar ⟨nVal - (cutoff - fuel) + 1, (cutoff - fuel) * 2 ^ hBits⟩).den :=
        qMul_pos har (Nat.mul_pos hr (Nat.two_pow_pos hBits))
      have hpr : 0 < (qRed ⟨(cutoff - fuel) ^ k, t ^ k⟩).den := qRed_pos _ (Nat.pow_pos ht)
      have htot' : 0 < (qAdd tot (qMul (qSub (qRed ⟨(cutoff - fuel) ^ k, t ^ k⟩) pPrev)
          (qMin1 (qMul ar ⟨nVal - (cutoff - fuel) + 1, (cutoff - fuel) * 2 ^ hBits⟩)))).den :=
        qAdd_pos htot (qMul_pos (qSub_pos hpr hp) (qMin1_pos har'))
      exact abelLoop_pos addTail k t nVal hBits cutoff ht fuel _ _ _ (by omega) har' hpr htot'

theorem abelPr_mono (k t : Nat) (ht : 0 < t) {r1 r2 : Nat} (h : r1 ≤ r2) :
    qLe (abelPr k t r1) (abelPr k t r2) := by
  have h1 := qRed_eq ⟨r1 ^ k, t ^ k⟩ (Nat.pow_pos ht)
  have h2 := qRed_eq ⟨r2 ^ k, t ^ k⟩ (Nat.pow_pos ht)
  have hpow : r1 ^ k ≤ r2 ^ k := Nat.pow_le_pow_left h k
  have hraw : qLe ⟨r1 ^ k, t ^ k⟩ ⟨r2 ^ k, t ^ k⟩ := Nat.mul_le_mul_right (t ^ k) hpow
  exact qLe_trans (Nat.pow_pos ht) (qLe_of_qEq h1)
    (qLe_trans (Nat.pow_pos ht) hraw (qLe_of_qEq (qEq_symm h2)))

theorem abelPr_t_eq_one (k t : Nat) (ht : 0 < t) : qEq (abelPr k t t) ⟨1, 1⟩ := by
  have h1 := qRed_eq ⟨t ^ k, t ^ k⟩ (Nat.pow_pos ht)
  have hraw : qEq ⟨t ^ k, t ^ k⟩ ⟨1, 1⟩ := by simp [qEq]
  exact qEq_trans (Nat.pow_pos ht) h1 hraw

/-- `abelLoop` evaluates identically in exact rational value to `abelPartial` (when `addTail = false`)
    and `abelPartial + (1 - P_C) A_C` (when `addTail = true`) whenever `cutoff ≤ nVal`. -/
theorem abelLoop_eq_exact (addTail : Bool) (uExp hBits t k nVal cutoff : Nat)
    (ht : 0 < t) (hcn : cutoff ≤ nVal) :
    ∀ fuel, fuel ≤ cutoff →
      let m := cutoff - fuel
      qEq (abelLoop addTail k t nVal hBits cutoff fuel
            (abelAr uExp hBits nVal m) (abelPr k t m) (abelPartial uExp hBits t k nVal m))
          (if addTail then
             qAdd (abelPartial uExp hBits t k nVal cutoff)
                  (qMul (qSub ⟨1, 1⟩ (abelPr k t cutoff)) (abelAr uExp hBits nVal cutoff))
           else abelPartial uExp hBits t k nVal cutoff)
  | 0, _ => by
      simp only [abelLoop, Nat.sub_zero]
      cases addTail <;> rfl
  | fuel + 1, hle => by
      simp only [abelLoop]
      have hm_succ : cutoff - fuel = (cutoff - (fuel + 1)) + 1 := by omega
      have hlt : cutoff - (fuel + 1) < nVal := by omega
      have hsub_eq : nVal - (cutoff - fuel) + 1 = nVal - (cutoff - (fuel + 1)) := by omega
      have har_eq : qMul (abelAr uExp hBits nVal (cutoff - (fuel + 1)))
          ⟨nVal - (cutoff - fuel) + 1, (cutoff - fuel) * 2 ^ hBits⟩ =
          abelAr uExp hBits nVal (cutoff - fuel) := by
        rw [hm_succ]
        simp only [abelAr]
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hlt))]
        rw [← hm_succ, hsub_eq, hm_succ]
      have htot_eq : qAdd (abelPartial uExp hBits t k nVal (cutoff - (fuel + 1)))
          (qMul (qSub (qRed ⟨(cutoff - fuel) ^ k, t ^ k⟩) (abelPr k t (cutoff - (fuel + 1))))
                (qMin1 (abelAr uExp hBits nVal (cutoff - fuel)))) =
          abelPartial uExp hBits t k nVal (cutoff - fuel) := by
        rw [hm_succ]; rfl
      rw [har_eq, htot_eq]
      exact abelLoop_eq_exact addTail uExp hBits t k nVal cutoff ht hcn fuel (by omega)

theorem abelAr_antitone (uExp hBits nVal cutoff : Nat)
    (hdec : nVal ≤ (cutoff + 1) * 2 ^ hBits + cutoff) :
    ∀ m, cutoff ≤ m → qLe (abelAr uExp hBits nVal m) (abelAr uExp hBits nVal cutoff) := by
  intro m hm
  induction m with
  | zero =>
      have : cutoff = 0 := by omega
      subst this; exact qLe_refl _
  | succ r ih =>
      by_cases hcr : cutoff = r + 1
      · subst hcr; exact qLe_refl _
      · have hle : cutoff ≤ r := by omega
        have hstep : qLe (abelAr uExp hBits nVal (r + 1)) (abelAr uExp hBits nVal r) := by
          simp only [abelAr]
          have hfac : qLe ⟨if r < nVal then nVal - r else 0, (r + 1) * 2 ^ hBits⟩ ⟨1, 1⟩ := by
            show (if r < nVal then nVal - r else 0) * 1 ≤ 1 * ((r + 1) * 2 ^ hBits)
            simp only [Nat.mul_one, Nat.one_mul]
            split
            · have hmul_le : (cutoff + 1) * 2 ^ hBits ≤ (r + 1) * 2 ^ hBits :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            · exact Nat.zero_le _
          have hmul := qMul_le_mul (abelAr_pos uExp hBits nVal r) (abelAr_pos uExp hBits nVal r)
            (Nat.mul_pos (Nat.succ_pos r) (Nat.two_pow_pos hBits)) (by decide)
            (qLe_refl _) hfac
          have hone : qEq (qMul (abelAr uExp hBits nVal r) ⟨1, 1⟩) (abelAr uExp hBits nVal r) := by
            have hr := qRed_eq ⟨(abelAr uExp hBits nVal r).num * 1, (abelAr uExp hBits nVal r).den * 1⟩
              (Nat.mul_pos (abelAr_pos uExp hBits nVal r) (by decide))
            simpa [qMul, qEq] using hr
          exact qLe_trans (qMul_pos (abelAr_pos uExp hBits nVal r) (by decide)) hmul (qLe_of_qEq hone)
        exact qLe_trans (abelAr_pos uExp hBits nVal r) hstep (ih hle)

theorem abelPartial_mono (uExp hBits t k nVal : Nat) (ht : 0 < t) :
    ∀ m1 m2, m1 ≤ m2 →
      qLe (abelPartial uExp hBits t k nVal m1) (abelPartial uExp hBits t k nVal m2) := by
  intro m1 m2 hle
  induction m2 with
  | zero =>
      have : m1 = 0 := by omega
      subst this; exact qLe_refl _
  | succ r ih =>
      by_cases heq : m1 = r + 1
      · subst heq; exact qLe_refl _
      · have hstep := qLe_add_right (abelPartial uExp hBits t k nVal r)
          (qMul (qSub (abelPr k t (r + 1)) (abelPr k t r)) (qMin1 (abelAr uExp hBits nVal (r + 1))))
          (abelPartial_pos uExp hBits t k nVal ht r)
          (qMul_pos (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r))
            (qMin1_pos (abelAr_pos uExp hBits nVal (r + 1))))
        exact qLe_trans (abelPartial_pos uExp hBits t k nVal ht r) (ih (by omega)) hstep

/-- **Exact tail-majorant inequality:** For every `m ≥ cutoff` past the decay threshold,
    `abelPartial m ≤ abelPartial cutoff + (P_m - P_cutoff) · A_cutoff`! -/
theorem abelPartial_le_tail_majorant (uExp hBits t k nVal cutoff : Nat)
    (ht : 0 < t) (hdec : nVal ≤ (cutoff + 1) * 2 ^ hBits + cutoff) :
    ∀ m, cutoff ≤ m →
      qLe (abelPartial uExp hBits t k nVal m)
          (qAdd (abelPartial uExp hBits t k nVal cutoff)
                (qMul (qSub (abelPr k t m) (abelPr k t cutoff)) (abelAr uExp hBits nVal cutoff))) := by
  intro m hm
  induction m with
  | zero =>
      have : cutoff = 0 := by omega
      subst this
      exact qLe_add_right _ _ (abelPartial_pos uExp hBits t k nVal ht 0)
        (qMul_pos (qSub_pos (abelPr_pos k t ht 0) (abelPr_pos k t ht 0)) (abelAr_pos uExp hBits nVal 0))
  | succ r ih =>
      by_cases hcr : cutoff = r + 1
      · subst hcr
        exact qLe_add_right _ _ (abelPartial_pos uExp hBits t k nVal ht (r + 1))
          (qMul_pos (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht (r + 1)))
            (abelAr_pos uExp hBits nVal (r + 1)))
      · have hle : cutoff ≤ r := by omega
        have hbase := ih hle
        have har_le : qLe (qMin1 (abelAr uExp hBits nVal (r + 1))) (abelAr uExp hBits nVal cutoff) :=
          qLe_trans (abelAr_pos uExp hBits nVal (r + 1))
            (qMin1_le_self _)
            (abelAr_antitone uExp hBits nVal cutoff hdec (r + 1) (by omega))
        have hterm_le :
            qLe (qMul (qSub (abelPr k t (r + 1)) (abelPr k t r)) (qMin1 (abelAr uExp hBits nVal (r + 1))))
                (qMul (qSub (abelPr k t (r + 1)) (abelPr k t r)) (abelAr uExp hBits nVal cutoff)) :=
          qMul_le_mul (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r))
            (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r))
            (qMin1_pos (abelAr_pos uExp hBits nVal (r + 1)))
            (abelAr_pos uExp hBits nVal cutoff)
            (qLe_refl _) har_le
        have hadd1 := qAdd_le_add (abelPartial_pos uExp hBits t k nVal ht r)
          (qAdd_pos (abelPartial_pos uExp hBits t k nVal ht cutoff)
            (qMul_pos (qSub_pos (abelPr_pos k t ht r) (abelPr_pos k t ht cutoff)) (abelAr_pos uExp hBits nVal cutoff)))
          (qMul_pos (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r))
            (qMin1_pos (abelAr_pos uExp hBits nVal (r + 1))))
          (qMul_pos (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r)) (abelAr_pos uExp hBits nVal cutoff))
          hbase hterm_le
        have hassoc := qAdd_assoc_eq (abelPartial uExp hBits t k nVal cutoff)
          (qMul (qSub (abelPr k t r) (abelPr k t cutoff)) (abelAr uExp hBits nVal cutoff))
          (qMul (qSub (abelPr k t (r + 1)) (abelPr k t r)) (abelAr uExp hBits nVal cutoff))
          (abelPartial_pos uExp hBits t k nVal ht cutoff)
          (qMul_pos (qSub_pos (abelPr_pos k t ht r) (abelPr_pos k t ht cutoff)) (abelAr_pos uExp hBits nVal cutoff))
          (qMul_pos (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r)) (abelAr_pos uExp hBits nVal cutoff))
        have hdist := qAdd_mul_right_eq
          (qSub (abelPr k t r) (abelPr k t cutoff))
          (qSub (abelPr k t (r + 1)) (abelPr k t r))
          (abelAr uExp hBits nVal cutoff)
          (qSub_pos (abelPr_pos k t ht r) (abelPr_pos k t ht cutoff))
          (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r))
          (abelAr_pos uExp hBits nVal cutoff)
        have htel := qAdd_qSub_eq (abelPr k t (r + 1)) (abelPr k t r) (abelPr k t cutoff)
          (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r) (abelPr_pos k t ht cutoff)
          (abelPr_mono k t ht hle) (abelPr_mono k t ht (Nat.le_succ r))
        have hmul_eq := qMul_congr
          (qAdd_pos (qSub_pos (abelPr_pos k t ht r) (abelPr_pos k t ht cutoff))
            (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r)))
          (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht cutoff))
          (abelAr_pos uExp hBits nVal cutoff) (abelAr_pos uExp hBits nVal cutoff)
          htel rfl
        have htail_eq := qEq_trans
          (qMul_pos (qAdd_pos (qSub_pos (abelPr_pos k t ht r) (abelPr_pos k t ht cutoff))
            (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r))) (abelAr_pos uExp hBits nVal cutoff))
          hdist hmul_eq
        have hrhs_eq := qAdd_congr (abelPartial_pos uExp hBits t k nVal ht cutoff)
          (abelPartial_pos uExp hBits t k nVal ht cutoff)
          (qAdd_pos (qMul_pos (qSub_pos (abelPr_pos k t ht r) (abelPr_pos k t ht cutoff)) (abelAr_pos uExp hBits nVal cutoff))
            (qMul_pos (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r)) (abelAr_pos uExp hBits nVal cutoff)))
          (qMul_pos (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht cutoff)) (abelAr_pos uExp hBits nVal cutoff))
          rfl htail_eq
        exact qLe_trans
          (qAdd_pos (qAdd_pos (abelPartial_pos uExp hBits t k nVal ht cutoff)
              (qMul_pos (qSub_pos (abelPr_pos k t ht r) (abelPr_pos k t ht cutoff)) (abelAr_pos uExp hBits nVal cutoff)))
            (qMul_pos (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r)) (abelAr_pos uExp hBits nVal cutoff)))
          hadd1
          (qLe_trans
            (qAdd_pos (abelPartial_pos uExp hBits t k nVal ht cutoff)
              (qAdd_pos (qMul_pos (qSub_pos (abelPr_pos k t ht r) (abelPr_pos k t ht cutoff)) (abelAr_pos uExp hBits nVal cutoff))
                (qMul_pos (qSub_pos (abelPr_pos k t ht (r + 1)) (abelPr_pos k t ht r)) (abelAr_pos uExp hBits nVal cutoff))))
            (qLe_of_qEq hassoc) (qLe_of_qEq hrhs_eq))

def checkNegLog2x100 (b : QPos) (m : Nat) : Bool :=
  let k := m / 100
  let rem := m % 100
  let n1 := b.num * (2 ^ k)
  let d1 := b.den
  decide (n1 ^ 100 * (2 ^ rem) ≤ d1 ^ 100) && decide (d1 ^ 100 < n1 ^ 100 * (2 ^ (rem + 1)))

def checkAbelSandwich (uExp hBits t k nExp cutoff m : Nat) : Bool :=
  checkNegLog2x100 (abelBoundLower uExp hBits t k nExp cutoff) m &&
  checkNegLog2x100 (abelBound      uExp hBits t k nExp cutoff) m

theorem qLe_sandwich_centibit {lo x hi : QPos} {m : Nat}
    (hx : 0 < x.den) (hhi : 0 < hi.den)
    (hle1 : qLe lo x) (hle2 : qLe x hi)
    (h1 : checkNegLog2x100 lo m = true) (h2 : checkNegLog2x100 hi m = true) :
    checkNegLog2x100 x m = true := by
  unfold checkNegLog2x100 at h1 h2 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  let k := m / 100
  let rem := m % 100
  constructor
  · have hmul : (x.num * 2 ^ k) * hi.den ≤ (hi.num * 2 ^ k) * x.den := by
      rw [Nat.mul_right_comm x.num (2 ^ k) hi.den, Nat.mul_right_comm hi.num (2 ^ k) x.den]
      exact Nat.mul_le_mul_right (2 ^ k) hle2
    have hpow := Nat.pow_le_pow_left hmul 100
    rw [Nat.mul_pow (x.num * 2 ^ k) hi.den 100, Nat.mul_pow (hi.num * 2 ^ k) x.den 100] at hpow
    have hmul2 := Nat.mul_le_mul_right (2 ^ rem) hpow
    have hupper := Nat.mul_le_mul_right (x.den ^ 100) h2.1
    rw [Nat.mul_right_comm ((hi.num * 2 ^ k) ^ 100) (x.den ^ 100) (2 ^ rem)] at hmul2
    have htr := Nat.le_trans hmul2 hupper
    rw [Nat.mul_right_comm ((x.num * 2 ^ k) ^ 100) (hi.den ^ 100) (2 ^ rem),
        Nat.mul_comm (hi.den ^ 100) (x.den ^ 100)] at htr
    exact Nat.le_of_mul_le_mul_right htr (Nat.pow_pos hhi)
  · have hmul : (lo.num * 2 ^ k) * x.den ≤ (x.num * 2 ^ k) * lo.den := by
      rw [Nat.mul_right_comm lo.num (2 ^ k) x.den, Nat.mul_right_comm x.num (2 ^ k) lo.den]
      exact Nat.mul_le_mul_right (2 ^ k) hle1
    have hpow := Nat.pow_le_pow_left hmul 100
    rw [Nat.mul_pow (lo.num * 2 ^ k) x.den 100, Nat.mul_pow (x.num * 2 ^ k) lo.den 100] at hpow
    have hmul2 := Nat.mul_le_mul_right (2 ^ (rem + 1)) hpow
    have hlower : lo.den ^ 100 * x.den ^ 100 < (lo.num * 2 ^ k) ^ 100 * 2 ^ (rem + 1) * x.den ^ 100 :=
      Nat.mul_lt_mul_of_pos_right h1.2 (Nat.pow_pos hx)
    rw [Nat.mul_right_comm ((lo.num * 2 ^ k) ^ 100) (x.den ^ 100) (2 ^ (rem + 1))] at hmul2
    have htr := Nat.lt_of_lt_of_le hlower hmul2
    rw [Nat.mul_right_comm ((x.num * 2 ^ k) ^ 100) (lo.den ^ 100) (2 ^ (rem + 1)),
        Nat.mul_comm (lo.den ^ 100) (x.den ^ 100)] at htr
    exact Nat.lt_of_mul_lt_mul_right htr

/-- **Exact untruncated `t`-term Abel sandwich theorem (`B = abelExactSum`):**
    If `0 < t`, `0 < k`, `cutoff ≤ t ≤ 2^nExp`, `2^nExp ≤ (cutoff + 1) · 2^hBits + cutoff`,
    and BOTH `abelBoundLower` and `abelBound` pass `checkNegLog2x100 ... m = true`, then
    the **EXACT UNTRUNCATED `t`-TERM RATIONAL SUM** `abelExactSum uExp hBits t k nExp`
    literally satisfies `checkNegLog2x100 (abelExactSum uExp hBits t k nExp) m = true`! -/
theorem abel_exactSum_centibit (uExp hBits t k nExp cutoff m : Nat)
    (ht : 0 < t) (hk : 0 < k) (hct : cutoff ≤ t) (htn : t ≤ 2 ^ nExp)
    (hdec : 2 ^ nExp ≤ (cutoff + 1) * 2 ^ hBits + cutoff)
    (hsand : checkAbelSandwich uExp hBits t k nExp cutoff m = true) :
    checkNegLog2x100 (abelExactSum uExp hBits t k nExp) m = true := by
  unfold checkAbelSandwich at hsand
  simp only [Bool.and_eq_true] at hsand
  have hcn : cutoff ≤ 2 ^ nExp := Nat.le_trans hct htn
  have hp0 : abelPr k t 0 = ⟨0, 1⟩ := by
    unfold abelPr qRed; dsimp only
    have h0 : 0 ^ k = 0 := Nat.zero_pow hk
    rw [h0, Nat.gcd_zero_left]
    have htp : 0 < t ^ k := Nat.pow_pos ht
    have hne : (t ^ k == 0) = false := beq_false_of_ne (Nat.ne_of_gt htp)
    rw [hne]; simp only [Bool.false_eq_true, ite_false, Nat.zero_div, Nat.div_self htp]
  have hLoEq : qEq (abelBoundLower uExp hBits t k nExp cutoff)
      (abelPartial uExp hBits t k (2 ^ nExp) cutoff) := by
    have h := abelLoop_eq_exact false uExp hBits t k (2 ^ nExp) cutoff ht hcn cutoff (Nat.le_refl _)
    simpa [abelBoundLower, abelAr, abelPartial, hp0] using h
  have hHiEq : qEq (abelBound uExp hBits t k nExp cutoff)
      (qAdd (abelPartial uExp hBits t k (2 ^ nExp) cutoff)
            (qMul (qSub ⟨1, 1⟩ (abelPr k t cutoff)) (abelAr uExp hBits (2 ^ nExp) cutoff))) := by
    have h := abelLoop_eq_exact true uExp hBits t k (2 ^ nExp) cutoff ht hcn cutoff (Nat.le_refl _)
    simpa [abelBound, abelAr, abelPartial, hp0] using h
  have hHiPos : 0 < (abelBound uExp hBits t k nExp cutoff).den :=
    abelLoop_pos true k t (2 ^ nExp) hBits cutoff ht cutoff _ _ _ (Nat.le_refl _)
      Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one
  have hLeLo : qLe (abelBoundLower uExp hBits t k nExp cutoff) (abelExactSum uExp hBits t k nExp) :=
    qLe_trans (abelPartial_pos uExp hBits t k (2 ^ nExp) ht cutoff)
      (qLe_of_qEq hLoEq)
      (abelPartial_mono uExp hBits t k (2 ^ nExp) ht cutoff t hct)
  have hLeHiMid : qLe (abelExactSum uExp hBits t k nExp)
      (qAdd (abelPartial uExp hBits t k (2 ^ nExp) cutoff)
            (qMul (qSub (abelPr k t t) (abelPr k t cutoff)) (abelAr uExp hBits (2 ^ nExp) cutoff))) :=
    abelPartial_le_tail_majorant uExp hBits t k (2 ^ nExp) cutoff ht hdec t hct
  have hSubOne : qEq (qSub (abelPr k t t) (abelPr k t cutoff)) (qSub ⟨1, 1⟩ (abelPr k t cutoff)) := by
    have h1 := abelPr_t_eq_one k t ht
    have hraw1 := qRed_eq ⟨(abelPr k t t).num * (abelPr k t cutoff).den -
                           (abelPr k t cutoff).num * (abelPr k t t).den,
                           (abelPr k t t).den * (abelPr k t cutoff).den⟩
                           (Nat.mul_pos (abelPr_pos k t ht t) (abelPr_pos k t ht cutoff))
    have hraw2 := qRed_eq ⟨1 * (abelPr k t cutoff).den - (abelPr k t cutoff).num * 1,
                           1 * (abelPr k t cutoff).den⟩
                           (Nat.mul_pos (by decide) (abelPr_pos k t ht cutoff))
    have hmid : qEq ⟨(abelPr k t t).num * (abelPr k t cutoff).den -
                     (abelPr k t cutoff).num * (abelPr k t t).den,
                     (abelPr k t t).den * (abelPr k t cutoff).den⟩
                    ⟨1 * (abelPr k t cutoff).den - (abelPr k t cutoff).num * 1,
                     1 * (abelPr k t cutoff).den⟩ := by
      show ((abelPr k t t).num * (abelPr k t cutoff).den -
            (abelPr k t cutoff).num * (abelPr k t t).den) * (1 * (abelPr k t cutoff).den) =
           (1 * (abelPr k t cutoff).den - (abelPr k t cutoff).num * 1) *
            ((abelPr k t t).den * (abelPr k t cutoff).den)
      have ht_eq : (abelPr k t t).num = (abelPr k t t).den := by simpa [qEq] using h1
      rw [ht_eq]; simp only [Nat.one_mul, Nat.mul_one, Nat.sub_mul]
      have a1 : (abelPr k t t).den * (abelPr k t cutoff).den * (abelPr k t cutoff).den =
          (abelPr k t cutoff).den * ((abelPr k t t).den * (abelPr k t cutoff).den) := by
        rw [Nat.mul_comm (abelPr k t t).den (abelPr k t cutoff).den, Nat.mul_assoc,
            Nat.mul_comm (abelPr k t cutoff).den (abelPr k t t).den]
      have a2 : (abelPr k t cutoff).num * (abelPr k t t).den * (abelPr k t cutoff).den =
          (abelPr k t cutoff).num * ((abelPr k t t).den * (abelPr k t cutoff).den) := Nat.mul_assoc _ _ _
      rw [a1, a2]
    exact qEq_trans (Nat.mul_pos (abelPr_pos k t ht t) (abelPr_pos k t ht cutoff)) hraw1
      (qEq_trans (Nat.mul_pos (by decide) (abelPr_pos k t ht cutoff)) hmid (qEq_symm hraw2))
  have hHiMidEq : qEq
      (qAdd (abelPartial uExp hBits t k (2 ^ nExp) cutoff)
            (qMul (qSub (abelPr k t t) (abelPr k t cutoff)) (abelAr uExp hBits (2 ^ nExp) cutoff)))
      (abelBound uExp hBits t k nExp cutoff) := by
    have hmul := qMul_congr (qSub_pos (abelPr_pos k t ht t) (abelPr_pos k t ht cutoff))
      (qSub_pos (by decide) (abelPr_pos k t ht cutoff))
      (abelAr_pos uExp hBits (2 ^ nExp) cutoff) (abelAr_pos uExp hBits (2 ^ nExp) cutoff) hSubOne rfl
    have hadd := qAdd_congr (abelPartial_pos uExp hBits t k (2 ^ nExp) ht cutoff)
      (abelPartial_pos uExp hBits t k (2 ^ nExp) ht cutoff)
      (qMul_pos (qSub_pos (abelPr_pos k t ht t) (abelPr_pos k t ht cutoff)) (abelAr_pos uExp hBits (2 ^ nExp) cutoff))
      (qMul_pos (qSub_pos (by decide) (abelPr_pos k t ht cutoff)) (abelAr_pos uExp hBits (2 ^ nExp) cutoff))
      rfl hmul
    exact qEq_trans
      (qAdd_pos (abelPartial_pos uExp hBits t k (2 ^ nExp) ht cutoff)
        (qMul_pos (qSub_pos (by decide) (abelPr_pos k t ht cutoff)) (abelAr_pos uExp hBits (2 ^ nExp) cutoff)))
      hadd (qEq_symm hHiEq)
  have hLeHi : qLe (abelExactSum uExp hBits t k nExp) (abelBound uExp hBits t k nExp cutoff) :=
    qLe_trans (qAdd_pos (abelPartial_pos uExp hBits t k (2 ^ nExp) ht cutoff)
        (qMul_pos (qSub_pos (abelPr_pos k t ht t) (abelPr_pos k t ht cutoff)) (abelAr_pos uExp hBits (2 ^ nExp) cutoff)))
      hLeHiMid (qLe_of_qEq hHiMidEq)
  exact qLe_sandwich_centibit (abelPartial_pos uExp hBits t k (2 ^ nExp) ht t) hHiPos
    hLeLo hLeHi hsand.1 hsand.2

/-- **Kernel-checked EXACT UNTRUNCATED `t = 4096`-term Abel FORS floors:**
    Every theorem below certifies `checkNegLog2x100 (abelExactSum ...) m = true` for the FULL
    untruncated 4,096-term rational sum `B_{U, 2^-42}` (not merely truncated endpoints!):
    - BLINCS (`0x58`, `k = 15, t = 4096`): `130.04` (`U = 1`), `118.85` (`U = 2^40`),
      and `2×/4×/16×` overrun floors (`125.93 / 120.91 / 107.71`).
    - BLINCS-144 (`0x59`, `k = 17, t = 4096`): `147.36` (`U = 1`), `134.69` (`U = 2^40`),
      and `2×/4×/16×` overrun floors (`142.69 / 137.00 / 122.07`). -/
theorem abel58_u1_exact :
    checkNegLog2x100 (abelExactSum 0  42 4096 15 40) 13004 = true :=
  abel_exactSum_centibit 0  42 4096 15 40 43  13004 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem abel58_u240_exact :
    checkNegLog2x100 (abelExactSum 40 42 4096 15 40) 11885 = true :=
  abel_exactSum_centibit 40 42 4096 15 40 50  11885 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem abel58_over2x_exact :
    checkNegLog2x100 (abelExactSum 0  42 4096 15 41) 12593 = true :=
  abel_exactSum_centibit 0  42 4096 15 41 55  12593 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem abel58_over4x_exact :
    checkNegLog2x100 (abelExactSum 0  42 4096 15 42) 12091 = true :=
  abel_exactSum_centibit 0  42 4096 15 42 70  12091 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem abel58_over16x_exact :
    checkNegLog2x100 (abelExactSum 0  42 4096 15 44) 10771 = true :=
  abel_exactSum_centibit 0  42 4096 15 44 100 10771 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem abel59_u1_exact :
    checkNegLog2x100 (abelExactSum 0  42 4096 17 40) 14736 = true :=
  abel_exactSum_centibit 0  42 4096 17 40 43  14736 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem abel59_u240_exact :
    checkNegLog2x100 (abelExactSum 40 42 4096 17 40) 13469 = true :=
  abel_exactSum_centibit 40 42 4096 17 40 50  13469 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem abel59_over2x_exact :
    checkNegLog2x100 (abelExactSum 0  42 4096 17 41) 14269 = true :=
  abel_exactSum_centibit 0  42 4096 17 41 55  14269 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem abel59_over4x_exact :
    checkNegLog2x100 (abelExactSum 0  42 4096 17 42) 13700 = true :=
  abel_exactSum_centibit 0  42 4096 17 42 70  13700 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem abel59_over16x_exact :
    checkNegLog2x100 (abelExactSum 0  42 4096 17 44) 12207 = true :=
  abel_exactSum_centibit 0  42 4096 17 44 100 12207 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Section 2: Unified Structural Proofs for Both `PID = 0x58` (`16 B`) and `PID = 0x59` (`20 B`)

Parameterizes node values as `Node nb := Fin (2 ^ (8 * nb))` (with `nb = 16` for BLINCS `0x58`
and `nb = 20` for BLINCS-144 `0x59`) and replaces checksum WOTS with `HC16` constant-sum
unranking `csUnrank P.wotsLen P.w P.wotsSum y.val`. Proves:
  - `foldTree_merge` & `climbMerkle_merge` (= **Proposition 2(2a)** local non-propagation);
  - `wots_layer_complete`, `wots_event_of_equal_leaf`, `wots_unused_key_event` (non-vacuous
    signature-derived tip-preimage / merge extraction);
  - `verifyHypertree_event`, `honest_hypertree_complete`, `htEvent_split_used_unused`
    (= **Corollary 1** visited-only address split);
  - `honestSig_verifies` (completeness);
  - `blincs_forgery_classification` (**SUF-CMA** Lemma A.1) and
    `blincs_fresh_message_classification` (**EUF-CMA** Lemma 1 & **Proposition 2(2b)**);
  - `climbMerkle_distinct_idx_lca` & `blincs_mbs_case_split` (BUFF `MBS` case split with
    FORS/`H_COMMIT_NODE` collision extraction) and `ctx_separation_fresh`;
  - concrete non-empty-transcript non-vacuity theorems for BOTH `paramsBlincs58` and `paramsBlincs59`. -/

abbrev Node (nb : Nat) := Fin (2 ^ (8 * nb))
abbrev Hash32 := Nat
abbrev Salt32 := Nat
abbrev Ctx32  := Nat
abbrev Msg    := List Nat

structure CtxMsg where
  ctx : Ctx32
  msg : Msg
  deriving DecidableEq

/-- Suite parameters for any constant-sum Hypercube BLINCS parameterization. -/
structure Params where
  nodeBytes : Nat
  w         : Nat
  wotsLen   : Nat
  wotsSum   : Nat
  hW        : 2 ≤ w
  hSumPos   : 0 < wotsSum
  hCap      : 2 ^ (8 * nodeBytes) ≤ csWays wotsLen w wotsSum
  d         : Nat
  b         : Nat
  hL        : Nat → Nat
  hSum_d    : (List.range d).foldl (fun acc l => acc + hL l) 0 = b
  k         : Nat
  a         : Nat

def htHeights : Nat → Nat
  | 0 => 7
  | 1 => 7
  | 2 => 7
  | 3 => 7
  | 4 => 14
  | _ => 0

/-- Active 128-bit BLINCS (`PID = 0x58`): `16 B` nodes, `HC16 (36, 16, 169)`, `15 × 2^12`, `[7,7,7,7,14]`. -/
def paramsBlincs58 : Params where
  nodeBytes := 16
  w         := 16
  wotsLen   := 36
  wotsSum   := 169
  hW        := by omega
  hSumPos   := by omega
  hCap      := hc16_58_capacity
  d         := 5
  b         := 42
  hL        := htHeights
  hSum_d    := by decide
  k         := 15
  a         := 12

/-- Active ≥144-bit BLINCS-144 (`PID = 0x59`): `20 B` nodes, `HC16 (44, 16, 219)`, `17 × 2^12`, `[7,7,7,7,14]`. -/
def paramsBlincs59 : Params where
  nodeBytes := 20
  w         := 16
  wotsLen   := 44
  wotsSum   := 219
  hW        := by omega
  hSumPos   := by omega
  hCap      := hc16_59_capacity
  d         := 5
  b         := 42
  hL        := htHeights
  hSum_d    := by decide
  k         := 17
  a         := 12

/-- Zero node helper (inhabits `Node nb` for every `nb`). -/
def zeroNode (nb : Nat) : Node nb := ⟨0, Nat.two_pow_pos (8 * nb)⟩

/-- Deterministic `HC16` constant-sum encoder for any `Params`. -/
def hcEncode (P : Params) (y : Node P.nodeBytes) : List Nat :=
  csUnrank P.wotsLen P.w P.wotsSum y.val

theorem hcEncode_props (P : Params) (y : Node P.nodeBytes) :
    (hcEncode P y).length = P.wotsLen ∧
    listSum (hcEncode P y) = P.wotsSum ∧
    (∀ i (h : i < (hcEncode P y).length), (hcEncode P y)[i]'h ≤ P.w - 1) := by
  have hy : y.val < csWays P.wotsLen P.w P.wotsSum := Nat.lt_of_lt_of_le y.isLt P.hCap
  have hp := csUnrank_props P.wotsLen P.w P.wotsSum y.val hy
  exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

theorem hcEncode_inj (P : Params) (y1 y2 : Node P.nodeBytes)
    (heq : hcEncode P y1 = hcEncode P y2) : y1 = y2 := by
  have h1 : y1.val < csWays P.wotsLen P.w P.wotsSum := Nat.lt_of_lt_of_le y1.isLt P.hCap
  have h2 : y2.val < csWays P.wotsLen P.w P.wotsSum := Nat.lt_of_lt_of_le y2.isLt P.hCap
  exact Fin.ext (csUnrank_inj P.wotsLen P.w P.wotsSum y1.val y2.val h1 h2 heq)

theorem hcEncode_no_forward_forge (P : Params) (xH xS : Node P.nodeBytes) (hne : xS ≠ xH) :
    ∃ (c : Nat) (hH : c < (hcEncode P xH).length) (hS : c < (hcEncode P xS).length),
      (P.w - 1) - (hcEncode P xS)[c]'hS < (P.w - 1) - (hcEncode P xH)[c]'hH := by
  have pH := hcEncode_props P xH
  have pS := hcEncode_props P xS
  have hvne : hcEncode P xH ≠ hcEncode P xS := fun h => hne (hcEncode_inj P xH xS h).symm
  exact hc_no_forward_forge P.w (hcEncode P xH) (hcEncode P xS)
    (by rw [pH.1, pS.1]) (by rw [pH.2.1, pS.2.1]) hvne pH.2.2 pS.2.2

theorem hcEncode_has_nonzero (P : Params) (y : Node P.nodeBytes) :
    ∃ (c : Nat) (h : c < (hcEncode P y).length), 0 < (hcEncode P y)[c]'h := by
  have hp := hcEncode_props P y
  exact hc_has_nonzero_digit (hcEncode P y) (by rw [hp.2.1]; exact P.hSumPos)

/-- Utility lemma: if `xs[i]? = some v` then `i < xs.length`. -/
theorem lt_length_of_getElem?_eq_some {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), xs[i]? = some v → i < xs.length
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: rest, i + 1, v, h =>
      Nat.succ_lt_succ (lt_length_of_getElem?_eq_some rest i v (by simpa using h))

/-! ### Generic Binary Tree Fold (`WOTS_OTK_NODE` & `H_COMMIT_NODE` — Proposition 2(2a)) -/

def foldStep {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb)
    (height idx : Nat) : List (Node nb) → List (Node nb)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => f height idx a b :: foldStep f height (idx + 1) rest

theorem foldStep_length {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) (height : Nat) :
    ∀ (idx : Nat) (xs : List (Node nb)),
      (foldStep f height idx xs).length = (xs.length + 1) / 2
  | _, [] => by simp [foldStep]
  | _, [_] => by simp [foldStep]
  | idx, _ :: _ :: rest => by
      simp only [foldStep, List.length_cons, foldStep_length f height (idx + 1) rest]
      omega

def FoldStepMerge {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) (height idx : Nat) :
    List (Node nb) → List (Node nb) → Prop
  | a1 :: b1 :: r1, a2 :: b2 :: r2 =>
      ((a1 ≠ a2 ∨ b1 ≠ b2) ∧ f height idx a1 b1 = f height idx a2 b2) ∨
      FoldStepMerge f height (idx + 1) r1 r2
  | _, _ => False

theorem foldStep_merge {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) (height : Nat) :
    ∀ (idx : Nat) (xs ys : List (Node nb)),
      xs.length = ys.length → xs ≠ ys →
      foldStep f height idx xs = foldStep f height idx ys →
      FoldStepMerge f height idx xs ys
  | _, [], [], _, hne, _ => absurd rfl hne
  | _, [a1], [a2], _, hne, heq => by
      simp only [foldStep, List.cons.injEq, and_true] at heq
      exact absurd (congrArg (fun x => [x]) heq) hne
  | idx, a1 :: b1 :: r1, a2 :: b2 :: r2, hlen, hne, heq => by
      simp only [foldStep, List.cons.injEq] at heq
      rcases heq with ⟨hhead, htail⟩
      unfold FoldStepMerge
      by_cases hab : a1 = a2 ∧ b1 = b2
      · right
        rcases hab with ⟨ha, hb⟩
        have hrne : r1 ≠ r2 := fun hr => hne (by rw [ha, hb, hr])
        have hrlen : r1.length = r2.length := by simp at hlen; omega
        exact foldStep_merge f height (idx + 1) r1 r2 hrlen hrne htail
      · left
        have hor : a1 ≠ a2 ∨ b1 ≠ b2 := by
          apply Classical.byContradiction
          intro hno; apply hab
          exact ⟨Classical.byContradiction (fun h => hno (Or.inl h)),
                 Classical.byContradiction (fun h => hno (Or.inr h))⟩
        exact ⟨hor, hhead⟩
  | _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _, [], hlen, _, _ => by simp at hlen
  | _, [_], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _, _ :: _ :: _, [_], hlen, _, _ => by simp at hlen

theorem foldStepMerge_irrefl {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) (height : Nat) :
    ∀ (idx : Nat) (xs : List (Node nb)), ¬ FoldStepMerge f height idx xs xs
  | _, [] => fun h => h
  | _, [_] => fun h => h
  | idx, _ :: _ :: rest => fun h => by
      unfold FoldStepMerge at h
      rcases h with ⟨hneq, _⟩ | hrest
      · rcases hneq with h1 | h2
        · exact h1 rfl
        · exact h2 rfl
      · exact foldStepMerge_irrefl f height (idx + 1) rest hrest

def foldTreeAux {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) :
    Nat → Nat → List (Node nb) → Node nb
  | 0, _, xs => xs.headD (zeroNode nb)
  | fuel + 1, height, xs =>
      if xs.length ≤ 1 then xs.headD (zeroNode nb)
      else foldTreeAux f fuel (height + 1) (foldStep f height 0 xs)

def foldTree {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) (xs : List (Node nb)) : Node nb :=
  foldTreeAux f xs.length 0 xs

def FoldTreeMerge {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) :
    Nat → Nat → List (Node nb) → List (Node nb) → Prop
  | 0, _, _, _ => False
  | fuel + 1, height, xs, ys =>
      if xs.length ≤ 1 then False
      else FoldStepMerge f height 0 xs ys ∨
           FoldTreeMerge f fuel (height + 1) (foldStep f height 0 xs) (foldStep f height 0 ys)

theorem foldTreeAux_merge {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) :
    ∀ (fuel height : Nat) (xs ys : List (Node nb)),
      xs.length ≤ fuel → xs.length = ys.length → xs ≠ ys →
      foldTreeAux f fuel height xs = foldTreeAux f fuel height ys →
      FoldTreeMerge f fuel height xs ys
  | 0, _, xs, ys, hfuel, hlen, hne, _ => by
      have h0 : xs.length = 0 := by omega
      have h1 : ys.length = 0 := by omega
      cases xs <;> cases ys <;> simp at h0 h1 hne
  | fuel + 1, height, xs, ys, hfuel, hlen, hne, heq => by
      by_cases h1 : xs.length ≤ 1
      · have hy1 : ys.length ≤ 1 := by omega
        simp only [foldTreeAux, ite_eq_left_iff.mpr (fun h => absurd h1 h),
          ite_eq_left_iff.mpr (fun h => absurd hy1 h)] at heq
        cases xs with
        | nil =>
            cases ys with
            | nil => exact absurd rfl hne
            | cons _ _ => simp at hlen
        | cons a tx =>
            cases tx with
            | nil =>
                cases ys with
                | nil => simp at hlen
                | cons b ty =>
                    cases ty with
                    | nil =>
                        simp only [List.headD_cons] at heq
                        exact absurd (congrArg (fun z => [z]) heq) hne
                    | cons _ _ => simp at hlen
            | cons _ _ => simp at h1
      · have hy1 : ¬ ys.length ≤ 1 := by omega
        simp only [foldTreeAux, ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_right_iff.mpr (fun h => absurd h hy1)] at heq
        unfold FoldTreeMerge
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1)]
        by_cases hstep : foldStep f height 0 xs = foldStep f height 0 ys
        · left
          exact foldStep_merge f height 0 xs ys hlen hne hstep
        · right
          have hslen := foldStep_length f height 0 xs
          have hslenY := foldStep_length f height 0 ys
          exact foldTreeAux_merge f fuel (height + 1) (foldStep f height 0 xs) (foldStep f height 0 ys)
            (by omega) (by omega) hstep heq

/-- **Proposition 2(2a) (Local binary-fold non-propagation):** Any two distinct equal-length leaf
    vectors yielding the same binary-fold root MUST exhibit a definite single-compression differing-input
    collision at one concrete `(height, pair_idx)` call (`WOTS_OTK_NODE` or `H_COMMIT_NODE`). -/
theorem foldTree_merge {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb)
    (xs ys : List (Node nb))
    (hlen : xs.length = ys.length) (hne : xs ≠ ys)
    (heq : foldTree f xs = foldTree f ys) :
    FoldTreeMerge f xs.length 0 xs ys := by
  unfold foldTree at heq
  rw [← hlen] at heq
  exact foldTreeAux_merge f xs.length 0 xs ys (Nat.le_refl _) hlen hne heq

theorem foldTreeMerge_irrefl {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) :
    ∀ (fuel height : Nat) (xs : List (Node nb)), ¬ FoldTreeMerge f fuel height xs xs
  | 0, _, _ => fun h => h
  | fuel + 1, height, xs => fun h => by
      unfold FoldTreeMerge at h
      by_cases h1 : xs.length ≤ 1
      · rw [ite_eq_left_iff.mpr (fun hn => absurd h1 hn)] at h; exact h
      · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h1)] at h
        rcases h with hstep | hrec
        · exact foldStepMerge_irrefl f height 0 xs hstep
        · exact foldTreeMerge_irrefl f fuel (height + 1) (foldStep f height 0 xs) hrec

/-! ### Abstract Oracles, Chains, Merkle Climbs, and WOTS/Hypertree/FORS Events -/

structure Oracles (nb : Nat) where
  hMsg        : Hash32 → Salt32 → CtxMsg → Hash32
  hSubset     : Hash32 → Nat → Node nb → Hash32 → List Nat
  forsLeaf    : Hash32 → Nat → Nat → Node nb → Node nb
  chainStep   : Hash32 → Nat → Nat → Nat → Nat → Nat → Node nb → Node nb
  wotsOtkNode : Hash32 → Nat → Nat → Nat → Nat → Nat → Node nb → Node nb → Node nb
  merkleNode  : Hash32 → Nat → Nat → Nat → Nat → Node nb → Node nb → Node nb
  hCommitNode : Hash32 → Nat → Nat → Nat → Node nb → Node nb → Node nb

def walkChain {nb : Nat} (O : Oracles nb) (pkKey : Hash32)
    (layer chain tree leaf : Nat) : Nat → Nat → Node nb → Node nb
  | _, 0, x => x
  | pos, steps + 1, x =>
      walkChain O pkKey layer chain tree leaf (pos + 1) steps
        (O.chainStep pkKey layer chain tree leaf pos x)

theorem walkChain_add {nb : Nat} (O : Oracles nb) (pkKey : Hash32)
    (layer chain tree leaf : Nat) :
    ∀ (s1 s2 pos : Nat) (x : Node nb),
      walkChain O pkKey layer chain tree leaf (pos + s1) s2
        (walkChain O pkKey layer chain tree leaf pos s1 x) =
      walkChain O pkKey layer chain tree leaf pos (s1 + s2) x
  | 0, s2, pos, x => by simp [walkChain]
  | s1 + 1, s2, pos, x => by
      have h1 : pos + (s1 + 1) = (pos + 1) + s1 := by omega
      have h2 : (s1 + 1) + s2 = (s1 + s2) + 1 := by omega
      rw [h1, h2]
      simpa [walkChain] using
        walkChain_add O pkKey layer chain tree leaf s1 s2 (pos + 1)
          (O.chainStep pkKey layer chain tree leaf pos x)

def ChainMerge {nb : Nat} (O : Oracles nb) (pkKey : Hash32)
    (layer chain tree leaf : Nat) : Nat → Nat → Node nb → Node nb → Prop
  | _, 0, _, _ => False
  | pos, steps + 1, x, y =>
      (x ≠ y ∧ O.chainStep pkKey layer chain tree leaf pos x =
               O.chainStep pkKey layer chain tree leaf pos y) ∨
      ChainMerge O pkKey layer chain tree leaf (pos + 1) steps
        (O.chainStep pkKey layer chain tree leaf pos x)
        (O.chainStep pkKey layer chain tree leaf pos y)

theorem walkChain_merge {nb : Nat} (O : Oracles nb) (pkKey : Hash32)
    (layer chain tree leaf : Nat) :
    ∀ (pos steps : Nat) (x y : Node nb),
      x ≠ y →
      walkChain O pkKey layer chain tree leaf pos steps x =
      walkChain O pkKey layer chain tree leaf pos steps y →
      ChainMerge O pkKey layer chain tree leaf pos steps x y
  | _, 0, _, _, hne, heq => absurd heq hne
  | pos, steps + 1, x, y, hne, heq => by
      simp only [walkChain] at heq
      unfold ChainMerge
      by_cases hs : O.chainStep pkKey layer chain tree leaf pos x =
                    O.chainStep pkKey layer chain tree leaf pos y
      · exact Or.inl ⟨hne, hs⟩
      · exact Or.inr (walkChain_merge O pkKey layer chain tree leaf (pos + 1) steps _ _ hs heq)

theorem chainMerge_irrefl {nb : Nat} (O : Oracles nb) (pkKey : Hash32)
    (layer chain tree leaf : Nat) :
    ∀ (pos steps : Nat) (x : Node nb), ¬ ChainMerge O pkKey layer chain tree leaf pos steps x x
  | _, 0, _ => fun h => h
  | pos, steps + 1, x => fun h => by
      unfold ChainMerge at h
      rcases h with ⟨hne, _⟩ | hrest
      · exact hne rfl
      · exact chainMerge_irrefl O pkKey layer chain tree leaf (pos + 1) steps _ hrest

def merkleStep {nb : Nat} (O : Oracles nb) (pkKey : Hash32)
    (layer tree height idx : Nat) (cur sib : Node nb) : Node nb :=
  if idx % 2 = 0 then O.merkleNode pkKey layer height tree (idx / 2) cur sib
  else O.merkleNode pkKey layer height tree (idx / 2) sib cur

def climbMerkle {nb : Nat} (O : Oracles nb) (pkKey : Hash32) (layer tree : Nat) :
    Nat → Nat → Node nb → List (Node nb) → Node nb
  | _, _, cur, [] => cur
  | height, idx, cur, sib :: rest =>
      climbMerkle O pkKey layer tree (height + 1) (idx / 2)
        (merkleStep O pkKey layer tree height idx cur sib) rest

def ClimbMerge {nb : Nat} (O : Oracles nb) (pkKey : Hash32) (layer tree : Nat) :
    Nat → Nat → Node nb → List (Node nb) → Node nb → List (Node nb) → Prop
  | _, _, _, [], _, [] => False
  | height, idx, cur1, s1 :: r1, cur2, s2 :: r2 =>
      ((cur1 ≠ cur2 ∨ s1 ≠ s2) ∧
        merkleStep O pkKey layer tree height idx cur1 s1 =
        merkleStep O pkKey layer tree height idx cur2 s2) ∨
      ClimbMerge O pkKey layer tree (height + 1) (idx / 2)
        (merkleStep O pkKey layer tree height idx cur1 s1) r1
        (merkleStep O pkKey layer tree height idx cur2 s2) r2
  | _, _, _, _, _, _ => False

/-- **Proposition 2(2a) (Merkle climb non-propagation on `09 NODE`):** Any two distinct
    `(leaf, authPath)` pairs producing the same Merkle root collide at one concrete `09 NODE` step. -/
theorem climbMerkle_merge {nb : Nat} (O : Oracles nb) (pkKey : Hash32) (layer tree : Nat) :
    ∀ (height idx : Nat) (c1 c2 : Node nb) (p1 p2 : List (Node nb)),
      p1.length = p2.length → (c1 ≠ c2 ∨ p1 ≠ p2) →
      climbMerkle O pkKey layer tree height idx c1 p1 =
      climbMerkle O pkKey layer tree height idx c2 p2 →
      ClimbMerge O pkKey layer tree height idx c1 p1 c2 p2
  | _, _, _, _, [], [], _, hdiff, heq => by
      simp only [climbMerkle] at heq
      rcases hdiff with h1 | h2
      · exact absurd heq h1
      · exact absurd rfl h2
  | height, idx, c1, c2, s1 :: r1, s2 :: r2, hlen, hdiff, heq => by
      simp only [climbMerkle] at heq
      unfold ClimbMerge
      by_cases hcs : c1 = c2 ∧ s1 = s2
      · rcases hcs with ⟨hc, hs⟩
        have hrne : r1 ≠ r2 := by
          rcases hdiff with h1 | h2
          · exact absurd hc h1
          · intro hr; apply h2; rw [hs, hr]
        right
        exact climbMerkle_merge O pkKey layer tree (height + 1) (idx / 2)
          (merkleStep O pkKey layer tree height idx c1 s1)
          (merkleStep O pkKey layer tree height idx c2 s2)
          r1 r2 (by simp at hlen; exact hlen) (Or.inr hrne) heq
      · have hne_cs : c1 ≠ c2 ∨ s1 ≠ s2 := by
          apply Classical.byContradiction
          intro hno; apply hcs
          exact ⟨Classical.byContradiction (fun h => hno (Or.inl h)),
                 Classical.byContradiction (fun h => hno (Or.inr h))⟩
        by_cases hstep : merkleStep O pkKey layer tree height idx c1 s1 =
                         merkleStep O pkKey layer tree height idx c2 s2
        · exact Or.inl ⟨hne_cs, hstep⟩
        · right
          exact climbMerkle_merge O pkKey layer tree (height + 1) (idx / 2)
            (merkleStep O pkKey layer tree height idx c1 s1)
            (merkleStep O pkKey layer tree height idx c2 s2)
            r1 r2 (by simp at hlen; exact hlen) (Or.inl hstep) heq
  | _, _, _, _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _, _, _, _ :: _, [], hlen, _, _ => by simp at hlen

theorem climbMerge_irrefl {nb : Nat} (O : Oracles nb) (pkKey : Hash32) (layer tree : Nat) :
    ∀ (height idx : Nat) (c : Node nb) (p : List (Node nb)),
      ¬ ClimbMerge O pkKey layer tree height idx c p c p
  | _, _, _, [] => fun h => h
  | height, idx, c, s :: rest => fun h => by
      unfold ClimbMerge at h
      rcases h with ⟨hneq, _⟩ | hrest
      · rcases hneq with h1 | h2
        · exact h1 rfl
        · exact h2 rfl
      · exact climbMerge_irrefl O pkKey layer tree (height + 1) (idx / 2) _ rest hrest

/-! ### Constant-Sum Hypercube WOTS Layer -/

def wotsSignElems (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (layer tree leaf : Nat) (v : List Nat) (sks : List (Node P.nodeBytes)) : List (Node P.nodeBytes) :=
  (List.range v.length).map (fun c =>
    let d := v[c]?.getD 0
    walkChain O pkKey layer c tree leaf 0 ((P.w - 1) - d) (sks[c]?.getD (zeroNode P.nodeBytes)))

def wotsVerifyTops (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (layer tree leaf : Nat) (v : List Nat) (sig : List (Node P.nodeBytes)) : List (Node P.nodeBytes) :=
  (List.range v.length).map (fun c =>
    let d := v[c]?.getD 0
    walkChain O pkKey layer c tree leaf ((P.w - 1) - d) d (sig[c]?.getD (zeroNode P.nodeBytes)))

def wotsHonestTops (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (layer tree leaf : Nat) (sks : List (Node P.nodeBytes)) : List (Node P.nodeBytes) :=
  (List.range sks.length).map (fun c =>
    walkChain O pkKey layer c tree leaf 0 (P.w - 1) (sks[c]?.getD (zeroNode P.nodeBytes)))

def wotsOtk (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (layer tree leaf : Nat) (tops : List (Node P.nodeBytes)) : Node P.nodeBytes :=
  foldTree (fun h idx l r => O.wotsOtkNode pkKey layer h tree leaf idx l r) tops

theorem wots_layer_complete (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (layer tree leaf : Nat) (x : Node P.nodeBytes) (sks : List (Node P.nodeBytes))
    (hlen : sks.length = P.wotsLen) :
    wotsVerifyTops P O pkKey layer tree leaf (hcEncode P x)
      (wotsSignElems P O pkKey layer tree leaf (hcEncode P x) sks) =
    wotsHonestTops P O pkKey layer tree leaf sks := by
  have hp := hcEncode_props P x
  unfold wotsVerifyTops wotsSignElems wotsHonestTops
  have hl : (hcEncode P x).length = sks.length := by rw [hp.1, hlen]
  rw [hl]
  apply List.ext_getElem (by simp)
  intro c hc1 hc2
  simp only [List.length_map, List.length_range] at hc1
  have hcv : c < (hcEncode P x).length := by omega
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getElem?_map, List.getElem?_range hc1]
  simp only [Option.map_some, Option.getD_some]
  have hbd : (hcEncode P x)[c]?.getD 0 ≤ P.w - 1 := by
    rw [List.getElem?_eq_getElem hcv, Option.getD_some]
    exact hp.2.2 c hcv
  have hadd := walkChain_add O pkKey layer c tree leaf
    ((P.w - 1) - (hcEncode P x)[c]?.getD 0) ((hcEncode P x)[c]?.getD 0) 0
    (sks[c]?.getD (zeroNode P.nodeBytes))
  have h0 : 0 + ((P.w - 1) - (hcEncode P x)[c]?.getD 0) = (P.w - 1) - (hcEncode P x)[c]?.getD 0 :=
    Nat.zero_add _
  have htop : ((P.w - 1) - (hcEncode P x)[c]?.getD 0) + (hcEncode P x)[c]?.getD 0 = P.w - 1 :=
    Nat.sub_add_cancel hbd
  rw [h0, htop] at hadd
  exact hadd

def EarlierHonestState (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32) (layer tr lf : Nat)
    (sks : List (Node P.nodeBytes)) (xH xS : Node P.nodeBytes) (sig : List (Node P.nodeBytes)) : Prop :=
  xS ≠ xH ∧ ∃ (c : Nat) (e : Node P.nodeBytes) (ds dh : Nat) (skc : Node P.nodeBytes),
    sig[c]? = some e ∧
    (hcEncode P xS)[c]? = some ds ∧
    (hcEncode P xH)[c]? = some dh ∧
    sks[c]? = some skc ∧
    (P.w - 1) - ds < (P.w - 1) - dh ∧
    e = walkChain O pkKey layer c tr lf 0 ((P.w - 1) - ds) skc

/-- Events at one Hypercube WOTS address:
    (a) single-compression `FoldTreeMerge` in `08 WOTS_OTK_NODE`,
    (b) single-compression `ChainMerge` in `07 CHAIN_STEP`, or
    (c) `EarlierHonestState` (exact hidden cut-prefix recovery). -/
def WotsEvent (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32) (layer tr lf : Nat)
    (sks : List (Node P.nodeBytes)) (xH xS : Node P.nodeBytes) (sig : List (Node P.nodeBytes)) : Prop :=
  FoldTreeMerge (fun h idx l r => O.wotsOtkNode pkKey layer h tr lf idx l r) P.wotsLen 0
      (wotsVerifyTops P O pkKey layer tr lf (hcEncode P xS) sig)
      (wotsHonestTops P O pkKey layer tr lf sks)
  ∨ (∃ (c : Nat) (e : Node P.nodeBytes) (ds : Nat) (skc : Node P.nodeBytes),
        sig[c]? = some e ∧
        (hcEncode P xS)[c]? = some ds ∧
        sks[c]? = some skc ∧
        ChainMerge O pkKey layer c tr lf ((P.w - 1) - ds) ds e
          (walkChain O pkKey layer c tr lf 0 ((P.w - 1) - ds) skc))
  ∨ EarlierHonestState P O pkKey layer tr lf sks xH xS sig

theorem wots_event_of_equal_leaf (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (layer tr lf : Nat) (sks : List (Node P.nodeBytes)) (xH xS : Node P.nodeBytes)
    (sig : List (Node P.nodeBytes))
    (hlen_sk : sks.length = P.wotsLen) (hlen_sig : sig.length = P.wotsLen)
    (hdiff : xS ≠ xH ∨ sig ≠ wotsSignElems P O pkKey layer tr lf (hcEncode P xH) sks)
    (hotk : wotsOtk P O pkKey layer tr lf (wotsVerifyTops P O pkKey layer tr lf (hcEncode P xS) sig) =
            wotsOtk P O pkKey layer tr lf (wotsHonestTops P O pkKey layer tr lf sks)) :
    WotsEvent P O pkKey layer tr lf sks xH xS sig := by
  have hpS := hcEncode_props P xS
  have hpH := hcEncode_props P xH
  by_cases htops : wotsVerifyTops P O pkKey layer tr lf (hcEncode P xS) sig =
                   wotsHonestTops P O pkKey layer tr lf sks
  · by_cases hx : xS = xH
    · right; left
      have hne : sig ≠ wotsSignElems P O pkKey layer tr lf (hcEncode P xH) sks := by
        rcases hdiff with h1 | h2
        · exact False.elim (h1 hx)
        · exact h2
      rw [hx] at htops
      have hlen_hon : (wotsSignElems P O pkKey layer tr lf (hcEncode P xH) sks).length = P.wotsLen := by
        simp [wotsSignElems, hpH.1]
      have hex : ∃ (c : Nat) (_ : c < P.wotsLen),
          sig[c]?.getD (zeroNode P.nodeBytes) ≠
          (wotsSignElems P O pkKey layer tr lf (hcEncode P xH) sks)[c]?.getD (zeroNode P.nodeBytes) := by
        apply Classical.byContradiction
        intro hno; apply hne
        apply List.ext_getElem (by omega)
        intro i hi1 hi2
        apply Classical.byContradiction
        intro hne_i
        apply hno
        refine ⟨i, by omega, ?_⟩
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some]
        exact hne_i
      rcases hex with ⟨c, hc, hdiff_c⟩
      have hcv : c < (hcEncode P xH).length := by omega
      have hcs : c < sks.length := by omega
      have hcg : c < sig.length := by omega
      have hidx := congrArg (fun l => l[c]?.getD (zeroNode P.nodeBytes)) htops
      unfold wotsVerifyTops wotsHonestTops at hidx
      rw [List.getElem?_map, List.getElem?_range hcv, List.getElem?_map, List.getElem?_range hcs] at hidx
      simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hcv] at hidx
      have hhon_c : (wotsSignElems P O pkKey layer tr lf (hcEncode P xH) sks)[c]?.getD (zeroNode P.nodeBytes) =
          walkChain O pkKey layer c tr lf 0 ((P.w - 1) - (hcEncode P xH)[c]'hcv)
            (sks[c]?.getD (zeroNode P.nodeBytes)) := by
        unfold wotsSignElems
        rw [List.getElem?_map, List.getElem?_range hcv]
        simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hcv]
      rw [hhon_c] at hdiff_c
      have hbd : (hcEncode P xH)[c]'hcv ≤ P.w - 1 := hpH.2.2 c hcv
      have hsplit := walkChain_add O pkKey layer c tr lf
        ((P.w - 1) - (hcEncode P xH)[c]'hcv) ((hcEncode P xH)[c]'hcv) 0
        (sks[c]?.getD (zeroNode P.nodeBytes))
      rw [Nat.zero_add, Nat.sub_add_cancel hbd] at hsplit
      have hcm := walkChain_merge O pkKey layer c tr lf
        ((P.w - 1) - (hcEncode P xH)[c]'hcv) ((hcEncode P xH)[c]'hcv)
        (sig[c]?.getD (zeroNode P.nodeBytes))
        (walkChain O pkKey layer c tr lf 0 ((P.w - 1) - (hcEncode P xH)[c]'hcv)
          (sks[c]?.getD (zeroNode P.nodeBytes)))
        hdiff_c (hidx.trans hsplit.symm)
      rw [hx]
      refine ⟨c, sig[c]?.getD (zeroNode P.nodeBytes), (hcEncode P xH)[c]'hcv,
        sks[c]?.getD (zeroNode P.nodeBytes), ?_, List.getElem?_eq_getElem hcv, ?_, hcm⟩
      · rw [List.getElem?_eq_getElem hcg]; rfl
      · rw [List.getElem?_eq_getElem hcs]; rfl
    · rcases hcEncode_no_forward_forge P xH xS hx with ⟨c, hH, hS, hlt⟩
      have hcs : c < sks.length := by omega
      have hcg : c < sig.length := by omega
      have hidx := congrArg (fun l => l[c]?.getD (zeroNode P.nodeBytes)) htops
      unfold wotsVerifyTops wotsHonestTops at hidx
      rw [List.getElem?_map, List.getElem?_range hS, List.getElem?_map, List.getElem?_range hcs] at hidx
      simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hS] at hidx
      by_cases he : sig[c]?.getD (zeroNode P.nodeBytes) =
          walkChain O pkKey layer c tr lf 0 ((P.w - 1) - (hcEncode P xS)[c]'hS)
            (sks[c]?.getD (zeroNode P.nodeBytes))
      · right; right
        refine ⟨hx, c, sig[c]?.getD (zeroNode P.nodeBytes), (hcEncode P xS)[c]'hS,
          (hcEncode P xH)[c]'hH, sks[c]?.getD (zeroNode P.nodeBytes),
          ?_, List.getElem?_eq_getElem hS, List.getElem?_eq_getElem hH, ?_, hlt, he⟩
        · rw [List.getElem?_eq_getElem hcg]; rfl
        · rw [List.getElem?_eq_getElem hcs]; rfl
      · right; left
        have hbd : (hcEncode P xS)[c]'hS ≤ P.w - 1 := hpS.2.2 c hS
        have hsplit := walkChain_add O pkKey layer c tr lf
          ((P.w - 1) - (hcEncode P xS)[c]'hS) ((hcEncode P xS)[c]'hS) 0
          (sks[c]?.getD (zeroNode P.nodeBytes))
        rw [Nat.zero_add, Nat.sub_add_cancel hbd] at hsplit
        have hcm := walkChain_merge O pkKey layer c tr lf
          ((P.w - 1) - (hcEncode P xS)[c]'hS) ((hcEncode P xS)[c]'hS)
          (sig[c]?.getD (zeroNode P.nodeBytes))
          (walkChain O pkKey layer c tr lf 0 ((P.w - 1) - (hcEncode P xS)[c]'hS)
            (sks[c]?.getD (zeroNode P.nodeBytes)))
          he (hidx.trans hsplit.symm)
        refine ⟨c, sig[c]?.getD (zeroNode P.nodeBytes), (hcEncode P xS)[c]'hS,
          sks[c]?.getD (zeroNode P.nodeBytes), ?_, List.getElem?_eq_getElem hS, ?_, hcm⟩
        · rw [List.getElem?_eq_getElem hcg]; rfl
        · rw [List.getElem?_eq_getElem hcs]; rfl
  · left
    have hl1 : (wotsVerifyTops P O pkKey layer tr lf (hcEncode P xS) sig).length = P.wotsLen := by
      simp [wotsVerifyTops, hpS.1]
    have hl2 : (wotsHonestTops P O pkKey layer tr lf sks).length = P.wotsLen := by
      simp [wotsHonestTops, hlen_sk]
    have hm := foldTree_merge (fun h idx l r => O.wotsOtkNode pkKey layer h tr lf idx l r)
      (wotsVerifyTops P O pkKey layer tr lf (hcEncode P xS) sig)
      (wotsHonestTops P O pkKey layer tr lf sks)
      (by rw [hl1, hl2]) htops hotk
    rw [hl1] at hm
    exact hm

/-- **Non-vacuous unused-key `HC16` extraction (Lemma 1 Case 3 / Theorem 1 Claim 6):**
    Because every `HC16` target has positive constant sum (`Σ = 169` for `0x58`, `Σ = 219` for `0x59`),
    forging under an unused WOTS key (`xS` arbitrary!) yields one of THREE explicit signature-derived
    witnesses (never vacuously satisfied by honest `skc` alone!):
      1. a single-compression `FoldTreeMerge` in `08 WOTS_OTK_NODE`,
      2. a single-compression `07 CHAIN_STEP` collision at position `w - 2` between the signature-walked
         preimage `pre(sig[c])` and the honest penultimate state `z_{w-2}`, OR
      3. exact equality `pre(sig[c]) = z_{w-2}` showing the adversary's signature element `sig[c]`
         directly reconstructs the hidden honest penultimate chain node `z_{w-2}`! -/
def UnusedWotsEvent (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (layer tr lf : Nat) (sks : List (Node P.nodeBytes)) (xS : Node P.nodeBytes)
    (sig : List (Node P.nodeBytes)) : Prop :=
  FoldTreeMerge (fun h idx l r => O.wotsOtkNode pkKey layer h tr lf idx l r) P.wotsLen 0
      (wotsVerifyTops P O pkKey layer tr lf (hcEncode P xS) sig)
      (wotsHonestTops P O pkKey layer tr lf sks)
  ∨ (∃ (c : Nat) (d : Nat) (e skc : Node P.nodeBytes),
        sig[c]? = some e ∧
        (hcEncode P xS)[c]? = some d ∧
        sks[c]? = some skc ∧
        0 < d ∧
        let preSig := walkChain O pkKey layer c tr lf ((P.w - 1) - d) (d - 1) e
        let preHon := walkChain O pkKey layer c tr lf 0 (P.w - 2) skc
        (preSig ≠ preHon ∧
          O.chainStep pkKey layer c tr lf (P.w - 2) preSig =
          O.chainStep pkKey layer c tr lf (P.w - 2) preHon) ∨
        (preSig = preHon ∧
          O.chainStep pkKey layer c tr lf (P.w - 2) preSig =
          walkChain O pkKey layer c tr lf 0 (P.w - 1) skc))

theorem wots_unused_key_event (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (layer tr lf : Nat) (sks : List (Node P.nodeBytes)) (xS : Node P.nodeBytes)
    (sig : List (Node P.nodeBytes))
    (hlen_sk : sks.length = P.wotsLen) (hlen_sig : sig.length = P.wotsLen)
    (hotk : wotsOtk P O pkKey layer tr lf (wotsVerifyTops P O pkKey layer tr lf (hcEncode P xS) sig) =
            wotsOtk P O pkKey layer tr lf (wotsHonestTops P O pkKey layer tr lf sks)) :
    UnusedWotsEvent P O pkKey layer tr lf sks xS sig := by
  have hpS := hcEncode_props P xS
  by_cases htops : wotsVerifyTops P O pkKey layer tr lf (hcEncode P xS) sig =
                   wotsHonestTops P O pkKey layer tr lf sks
  · right
    rcases hcEncode_has_nonzero P xS with ⟨c, hS, hpos⟩
    have hcs : c < sks.length := by omega
    have hcg : c < sig.length := by omega
    have hbd : (hcEncode P xS)[c]'hS ≤ P.w - 1 := hpS.2.2 c hS
    have hidx := congrArg (fun l => l[c]?.getD (zeroNode P.nodeBytes)) htops
    unfold wotsVerifyTops wotsHonestTops at hidx
    rw [List.getElem?_map, List.getElem?_range hS, List.getElem?_map, List.getElem?_range hcs] at hidx
    simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hS] at hidx
    let d   := (hcEncode P xS)[c]'hS
    let e   := sig[c]'hcg
    let skc := sks[c]'hcs
    have he_some : sig[c]? = some e := List.getElem?_eq_getElem hcg
    have hd_some : (hcEncode P xS)[c]? = some d := List.getElem?_eq_getElem hS
    have hsk_some : sks[c]? = some skc := List.getElem?_eq_getElem hcs
    rw [he_some, hsk_some] at hidx
    simp only [Option.getD_some] at hidx
    have hsplit_sig := walkChain_add O pkKey layer c tr lf (d - 1) 1 ((P.w - 1) - d) e
    have hpos_eq : (P.w - 1) - d + (d - 1) = P.w - 2 := by have := P.hW; omega
    have hsteps_eq : (d - 1) + 1 = d := by omega
    rw [hpos_eq, hsteps_eq] at hsplit_sig
    simp only [walkChain] at hsplit_sig
    have htip_sig : O.chainStep pkKey layer c tr lf (P.w - 2)
        (walkChain O pkKey layer c tr lf ((P.w - 1) - d) (d - 1) e) =
        walkChain O pkKey layer c tr lf 0 (P.w - 1) skc := hsplit_sig.trans hidx
    have hsplit_hon := walkChain_add O pkKey layer c tr lf (P.w - 2) 1 0 skc
    have hpos_hon : 0 + (P.w - 2) = P.w - 2 := Nat.zero_add _
    have hsteps_hon : (P.w - 2) + 1 = P.w - 1 := by have := P.hW; omega
    rw [hpos_hon, hsteps_hon] at hsplit_hon
    simp only [walkChain] at hsplit_hon
    refine ⟨c, d, e, skc, he_some, hd_some, hsk_some, hpos, ?_⟩
    by_cases hpre : walkChain O pkKey layer c tr lf ((P.w - 1) - d) (d - 1) e =
                    walkChain O pkKey layer c tr lf 0 (P.w - 2) skc
    · exact Or.inr ⟨hpre, htip_sig⟩
    · exact Or.inl ⟨hpre, htip_sig.trans hsplit_hon.symm⟩
  · left
    have hl1 : (wotsVerifyTops P O pkKey layer tr lf (hcEncode P xS) sig).length = P.wotsLen := by
      simp [wotsVerifyTops, hpS.1]
    have hl2 : (wotsHonestTops P O pkKey layer tr lf sks).length = P.wotsLen := by
      simp [wotsHonestTops, hlen_sk]
    have hm := foldTree_merge (fun h idx l r => O.wotsOtkNode pkKey layer h tr lf idx l r)
      (wotsVerifyTops P O pkKey layer tr lf (hcEncode P xS) sig)
      (wotsHonestTops P O pkKey layer tr lf sks)
      (by rw [hl1, hl2]) htops hotk
    rw [hl1] at hm
    exact hm

/-! ### Hypertree, FORS, Completeness, Lemma 1 (EUF-CMA), Lemma A.1 (SUF-CMA), Corollary 1, and BUFF MBS -/

def verifyHypertree (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (leafJ : Nat) (curRoot : Node P.nodeBytes)
    (htWots htAuth : List (List (Node P.nodeBytes))) : Nat → Nat → Node P.nodeBytes
  | 0, _ => curRoot
  | rem + 1, layer =>
      let hl := P.hL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let v  := hcEncode P curRoot
      let tops := wotsVerifyTops P O pkKey layer tr lf v (htWots[layer]?.getD [])
      let leafNode := wotsOtk P O pkKey layer tr lf tops
      let nextRoot := climbMerkle O pkKey layer tr 0 lf leafNode (htAuth[layer]?.getD [])
      verifyHypertree P O pkKey tr nextRoot htWots htAuth rem (layer + 1)

structure HonestHt (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32) where
  wotsSk   : Nat → Nat → Nat → List (Node P.nodeBytes)
  authPath : Nat → Nat → Nat → List (Node P.nodeBytes)
  treeRoot : Nat → Nat → Node P.nodeBytes
  sk_len   : ∀ l tr lf, (wotsSk l tr lf).length = P.wotsLen
  auth_len : ∀ l tr lf, (authPath l tr lf).length = P.hL l
  climb_ok : ∀ l tr lf, lf < 2 ^ P.hL l →
    climbMerkle O pkKey l tr 0 lf
      (wotsOtk P O pkKey l tr lf (wotsHonestTops P O pkKey l tr lf (wotsSk l tr lf)))
      (authPath l tr lf) = treeRoot l tr

def HtEvent (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32) (H : HonestHt P O pkKey)
    (htWots htAuth : List (List (Node P.nodeBytes))) :
    Nat → Nat → Nat → Node P.nodeBytes → Node P.nodeBytes → Prop
  | 0, _, _, _, _ => False
  | rem + 1, layer, leafJ, honCur, curRoot =>
      let hl := P.hL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let wL := htWots[layer]?.getD []
      let aL := htAuth[layer]?.getD []
      let leafS := wotsOtk P O pkKey layer tr lf
        (wotsVerifyTops P O pkKey layer tr lf (hcEncode P curRoot) wL)
      let leafH := wotsOtk P O pkKey layer tr lf
        (wotsHonestTops P O pkKey layer tr lf (H.wotsSk layer tr lf))
      let nextRoot := climbMerkle O pkKey layer tr 0 lf leafS aL
      (leafS = leafH ∧ WotsEvent P O pkKey layer tr lf (H.wotsSk layer tr lf) honCur curRoot wL) ∨
      ClimbMerge O pkKey layer tr 0 lf leafS aL leafH (H.authPath layer tr lf) ∨
      HtEvent P O pkKey H htWots htAuth rem (layer + 1) tr (H.treeRoot layer tr) nextRoot

theorem verifyHypertree_event (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (H : HonestHt P O pkKey) (htWots htAuth : List (List (Node P.nodeBytes))) :
    ∀ (rem layer leafJ : Nat) (honCur curRoot : Node P.nodeBytes),
      (∀ l, layer ≤ l → l < layer + rem → (htWots[l]?.getD []).length = P.wotsLen) →
      (∀ l, layer ≤ l → l < layer + rem → (htAuth[l]?.getD []).length = P.hL l) →
      verifyHypertree P O pkKey leafJ curRoot htWots htAuth rem layer =
        (if rem = 0 then honCur
         else H.treeRoot (layer + rem - 1)
                (leafJ / (2 ^ ((List.range rem).foldl (fun acc j => acc + P.hL (layer + j)) 0)))) →
      (curRoot ≠ honCur ∨
        ∃ l, layer ≤ l ∧ l < layer + rem ∧
          let idxL := leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0))
          let trL  := idxL / (2 ^ P.hL l)
          let lfL  := idxL % (2 ^ P.hL l)
          (htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
           (l = layer ∧ htWots[l]?.getD [] ≠
             wotsSignElems P O pkKey l trL lfL (hcEncode P honCur) (H.wotsSk l trL lfL)) ∨
           (layer < l ∧ htWots[l]?.getD [] ≠
             wotsSignElems P O pkKey l trL lfL (hcEncode P (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL)))) →
      HtEvent P O pkKey H htWots htAuth rem layer leafJ honCur curRoot
  | 0, layer, _, honCur, curRoot, _, _, heq, hdiff => by
      simp only [verifyHypertree, ite_true] at heq
      rcases hdiff with h1 | ⟨l, hge, hlt, _⟩
      · exact absurd heq h1
      · omega
  | rem + 1, layer, leafJ, honCur, curRoot, hWlen, hAlen, heq, hdiff => by
      simp only [verifyHypertree] at heq
      have hne0 : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne0)] at heq
      unfold HtEvent
      let hl := P.hL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let wL := htWots[layer]?.getD []
      let aL := htAuth[layer]?.getD []
      let leafS := wotsOtk P O pkKey layer tr lf
        (wotsVerifyTops P O pkKey layer tr lf (hcEncode P curRoot) wL)
      let leafH := wotsOtk P O pkKey layer tr lf
        (wotsHonestTops P O pkKey layer tr lf (H.wotsSk layer tr lf))
      let nextRoot := climbMerkle O pkKey layer tr 0 lf leafS aL
      have hW0 : wL.length = P.wotsLen := hWlen layer (Nat.le_refl _) (by omega)
      have hA0 : aL.length = hl := hAlen layer (Nat.le_refl _) (by omega)
      have hClimbH : climbMerkle O pkKey layer tr 0 lf leafH (H.authPath layer tr lf) = H.treeRoot layer tr :=
        H.climb_ok layer tr lf (Nat.mod_lt leafJ (Nat.two_pow_pos hl))
      have hEq' : verifyHypertree P O pkKey tr nextRoot htWots htAuth rem (layer + 1) =
          (if rem = 0 then H.treeRoot layer tr
           else H.treeRoot ((layer + 1) + rem - 1)
                  (tr / (2 ^ ((List.range rem).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)))) := by
        cases rem with
        | zero =>
            simp only [ite_true]
            simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
              List.foldl_nil, Nat.zero_add, Nat.add_zero, Nat.add_sub_cancel] at heq
            exact heq
        | succ r' =>
            have hne1 : r' + 1 ≠ 0 := Nat.succ_ne_zero r'
            rw [ite_eq_right_iff.mpr (fun h => absurd h hne1)]
            have hidx_eq : layer + (r' + 1 + 1) - 1 = layer + 1 + (r' + 1) - 1 := by omega
            have hfold : (List.range (r' + 1 + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                P.hL layer + (List.range (r' + 1)).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
              have hstep : ∀ m, (List.range (m + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                  P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
                intro m
                induction m with
                | zero => simp
                | succ m ih =>
                    rw [List.range_succ, List.foldl_append, ih, List.range_succ, List.foldl_append]
                    simp only [List.foldl_cons, List.foldl_nil]
                    have ha : layer + (m + 1) = layer + 1 + m := by omega
                    rw [ha]; omega
              exact hstep (r' + 1)
            rw [hidx_eq, hfold, Nat.pow_add, ← Nat.div_div_eq_div_mul] at heq
            exact heq
      have hWlen' : ∀ l, layer + 1 ≤ l → l < (layer + 1) + rem → (htWots[l]?.getD []).length = P.wotsLen :=
        fun l h1 h2 => hWlen l (by omega) (by omega)
      have hAlen' : ∀ l, layer + 1 ≤ l → l < (layer + 1) + rem → (htAuth[l]?.getD []).length = P.hL l :=
        fun l h1 h2 => hAlen l (by omega) (by omega)
      by_cases hNext : nextRoot = H.treeRoot layer tr
      · by_cases hHere : curRoot ≠ honCur ∨
            wL ≠ wotsSignElems P O pkKey layer tr lf (hcEncode P honCur) (H.wotsSk layer tr lf) ∨
            aL ≠ H.authPath layer tr lf
        · by_cases hLeafEq : leafS = leafH
          · by_cases hWdiff : curRoot ≠ honCur ∨
                wL ≠ wotsSignElems P O pkKey layer tr lf (hcEncode P honCur) (H.wotsSk layer tr lf)
            · left
              exact ⟨hLeafEq, wots_event_of_equal_leaf P O pkKey layer tr lf (H.wotsSk layer tr lf)
                honCur curRoot wL (H.sk_len layer tr lf) hW0 hWdiff hLeafEq⟩
            · right; left
              have hAdiff : aL ≠ H.authPath layer tr lf := by
                rcases hHere with h1 | h2 | h3
                · exact False.elim (hWdiff (Or.inl h1))
                · exact False.elim (hWdiff (Or.inr h2))
                · exact h3
              exact climbMerkle_merge O pkKey layer tr 0 lf leafS leafH aL (H.authPath layer tr lf)
                (by rw [hA0, H.auth_len]) (Or.inr hAdiff) (hNext.trans hClimbH.symm)
          · right; left
            exact climbMerkle_merge O pkKey layer tr 0 lf leafS leafH aL (H.authPath layer tr lf)
              (by rw [hA0, H.auth_len]) (Or.inl hLeafEq) (hNext.trans hClimbH.symm)
        · right; right
          have hUpper : ∃ l, layer + 1 ≤ l ∧ l < (layer + 1) + rem ∧
              let idxL := tr / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0))
              let trL  := idxL / (2 ^ P.hL l)
              let lfL  := idxL % (2 ^ P.hL l)
              (htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
               (l = layer + 1 ∧ htWots[l]?.getD [] ≠
                 wotsSignElems P O pkKey l trL lfL (hcEncode P (H.treeRoot layer tr)) (H.wotsSk l trL lfL)) ∨
               (layer + 1 < l ∧ htWots[l]?.getD [] ≠
                 wotsSignElems P O pkKey l trL lfL (hcEncode P (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) := by
            rcases hdiff with hcur | ⟨l, hge, hlt, hbd⟩
            · exact False.elim (hHere (Or.inl hcur))
            · by_cases hleq : l = layer
              · subst hleq
                simp only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at hbd
                rcases hbd with h1 | ⟨_, h2⟩ | ⟨h3, _⟩
                · exact False.elim (hHere (Or.inr (Or.inr h1)))
                · exact False.elim (hHere (Or.inr (Or.inl h2)))
                · omega
              · have hl1 : layer + 1 ≤ l := by omega
                have hsub : l - layer = (l - (layer + 1)) + 1 := by omega
                have hfold_l :
                    (List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                    P.hL layer + (List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
                  rw [hsub]
                  have hstep : ∀ m, (List.range (m + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                      P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
                    intro m
                    induction m with
                    | zero => simp
                    | succ m ih =>
                        rw [List.range_succ, List.foldl_append, ih, List.range_succ, List.foldl_append]
                        simp only [List.foldl_cons, List.foldl_nil]
                        have ha : layer + (m + 1) = layer + 1 + m := by omega
                        rw [ha]; omega
                  exact hstep (l - (layer + 1))
                have hidx_eq :
                    leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
                    tr / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)) := by
                  rw [hfold_l, Nat.pow_add, ← Nat.div_div_eq_div_mul]
                refine ⟨l, hl1, by omega, ?_⟩
                dsimp only at hbd ⊢
                rw [hidx_eq] at hbd
                rcases hbd with h1 | ⟨h2, _⟩ | ⟨_, h3⟩
                · exact Or.inl h1
                · omega
                · by_cases hl1eq : l = layer + 1
                  · right; left
                    refine ⟨hl1eq, ?_⟩
                    have hlm1 : l - 1 = layer := by omega
                    have hzero : l - (layer + 1) = 0 := by omega
                    rw [hlm1, hzero] at h3
                    simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at h3
                    rw [hzero]
                    simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one]
                    exact h3
                  · right; right
                    exact ⟨by omega, h3⟩
          exact verifyHypertree_event P O pkKey H htWots htAuth rem (layer + 1) tr
            (H.treeRoot layer tr) nextRoot hWlen' hAlen' hEq' (Or.inr hUpper)
      · right; right
        exact verifyHypertree_event P O pkKey H htWots htAuth rem (layer + 1) tr
          (H.treeRoot layer tr) nextRoot hWlen' hAlen' hEq' (Or.inl hNext)

theorem honest_hypertree_complete (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (H : HonestHt P O pkKey) (htWots htAuth : List (List (Node P.nodeBytes))) :
    ∀ (rem layer leafJ : Nat) (honCur : Node P.nodeBytes),
      (∀ l, layer ≤ l → l < layer + rem →
        let idxL := leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0))
        let trL  := idxL / (2 ^ P.hL l)
        let lfL  := idxL % (2 ^ P.hL l)
        htAuth[l]?.getD [] = H.authPath l trL lfL ∧
        (l = layer → htWots[l]?.getD [] =
          wotsSignElems P O pkKey l trL lfL (hcEncode P honCur) (H.wotsSk l trL lfL)) ∧
        (layer < l → htWots[l]?.getD [] =
          wotsSignElems P O pkKey l trL lfL (hcEncode P (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) →
      verifyHypertree P O pkKey leafJ honCur htWots htAuth rem layer =
        (if rem = 0 then honCur
         else H.treeRoot (layer + rem - 1)
                (leafJ / (2 ^ ((List.range rem).foldl (fun acc j => acc + P.hL (layer + j)) 0))))
  | 0, _, _, _, _ => by simp [verifyHypertree]
  | rem + 1, layer, leafJ, honCur, hHon => by
      simp only [verifyHypertree]
      have h0 := hHon layer (Nat.le_refl _) (by omega)
      simp only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at h0
      rcases h0 with ⟨hA0, hW0, _⟩
      rw [hW0 trivial, hA0]
      rw [wots_layer_complete P O pkKey layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer))
        honCur (H.wotsSk layer _ _) (H.sk_len layer _ _)]
      rw [H.climb_ok layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer))
        (Nat.mod_lt leafJ (Nat.two_pow_pos (P.hL layer)))]
      have hNext : ∀ l, layer + 1 ≤ l → l < (layer + 1) + rem →
          let idxL := (leafJ / (2 ^ P.hL layer)) / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0))
          let trL  := idxL / (2 ^ P.hL l)
          let lfL  := idxL % (2 ^ P.hL l)
          htAuth[l]?.getD [] = H.authPath l trL lfL ∧
          (l = layer + 1 → htWots[l]?.getD [] =
            wotsSignElems P O pkKey l trL lfL (hcEncode P (H.treeRoot layer (leafJ / (2 ^ P.hL layer)))) (H.wotsSk l trL lfL)) ∧
          (layer + 1 < l → htWots[l]?.getD [] =
            wotsSignElems P O pkKey l trL lfL (hcEncode P (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL)) := by
        intro l hge hlt
        have hstep_l :
            (List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
            P.hL layer + (List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
          have hsub : l - layer = (l - (layer + 1)) + 1 := by omega
          rw [hsub]
          have hst : ∀ m, (List.range (m + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
              P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
                rw [List.range_succ, List.foldl_append, ih, List.range_succ, List.foldl_append]
                simp only [List.foldl_cons, List.foldl_nil]
                have ha : layer + (m + 1) = layer + 1 + m := by omega
                rw [ha]; omega
          exact hst (l - (layer + 1))
        have hidx_eq :
            leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
            (leafJ / (2 ^ P.hL layer)) / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)) := by
          rw [hstep_l, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        have hl := hHon l (by omega) (by omega)
        dsimp only at hl ⊢
        rw [hidx_eq] at hl
        rcases hl with ⟨hAl, _, hWpos⟩
        refine ⟨hAl, ?_, ?_⟩
        · intro heq1
          have h := hWpos (by omega)
          have hlm1 : l - 1 = layer := by omega
          have hzero : l - (layer + 1) = 0 := by omega
          rw [hlm1, hzero] at h
          simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at h
          rw [hzero]
          simp only [List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one]
          exact h
        · intro hgt1
          exact hWpos (by omega)
      have ih := honest_hypertree_complete P O pkKey H htWots htAuth rem (layer + 1)
        (leafJ / (2 ^ P.hL layer)) (H.treeRoot layer (leafJ / (2 ^ P.hL layer))) hNext
      rw [ih]
      have hne0 : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne0)]
      cases rem with
      | zero =>
          simp only [ite_true, List.range_succ, List.range_zero, List.nil_append, List.foldl_cons,
            List.foldl_nil, Nat.zero_add, Nat.add_zero, Nat.add_sub_cancel]
      | succ r' =>
          have hne1 : r' + 1 ≠ 0 := Nat.succ_ne_zero r'
          rw [ite_eq_right_iff.mpr (fun h => absurd h hne1)]
          have hidx_eq : layer + 1 + (r' + 1) - 1 = layer + (r' + 1 + 1) - 1 := by omega
          have hfold : (List.range (r' + 1 + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
              P.hL layer + (List.range (r' + 1)).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
            have hst : ∀ m, (List.range (m + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL (layer + 1 + j)) 0 := by
              intro m
              induction m with
              | zero => simp
              | succ m ih =>
                  rw [List.range_succ, List.foldl_append, ih, List.range_succ, List.foldl_append]
                  simp only [List.foldl_cons, List.foldl_nil]
                  have ha : layer + (m + 1) = layer + 1 + m := by omega
                  rw [ha]; omega
            exact hst (r' + 1)
          rw [hidx_eq, hfold, Nat.pow_add, ← Nat.div_div_eq_div_mul]

/-! ### FORS Forest, Signatures, Verification, Completeness, Lemma 1, Corollary 1, and BUFF MBS -/

def forsLayerTag : Nat := 0xFF

def hCommit {nb : Nat} (O : Oracles nb) (pkKey : Hash32) (leafJ : Nat)
    (keyKJ : Node nb) (roots : List (Node nb)) : Node nb :=
  foldTree (fun h idx l r => O.hCommitNode pkKey h leafJ idx l r) (keyKJ :: roots)

def forsRoots (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32) (leafJ : Nat)
    (subset : List Nat) (forsSk : List (Node P.nodeBytes)) (forsAuth : List (List (Node P.nodeBytes))) :
    List (Node P.nodeBytes) :=
  (List.range P.k).map (fun t =>
    let x := subset[t]?.getD 0
    let g := t * (2 ^ P.a) + x
    let leafH := O.forsLeaf pkKey leafJ g (forsSk[t]?.getD (zeroNode P.nodeBytes))
    climbMerkle O pkKey forsLayerTag leafJ 0 g leafH (forsAuth[t]?.getD []))

structure HonestFors (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32) where
  sk       : Nat → Nat → Node P.nodeBytes
  auth     : Nat → Nat → List (Node P.nodeBytes)
  root     : Nat → Nat → Node P.nodeBytes
  auth_len : ∀ J g, (auth J g).length = P.a
  climb_ok : ∀ J t x, t < P.k → x < 2 ^ P.a →
    climbMerkle O pkKey forsLayerTag J 0 (t * (2 ^ P.a) + x)
      (O.forsLeaf pkKey J (t * (2 ^ P.a) + x) (sk J (t * (2 ^ P.a) + x)))
      (auth J (t * (2 ^ P.a) + x)) = root J t

def honForsRoots (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (HF : HonestFors P O pkKey) (J : Nat) : List (Node P.nodeBytes) :=
  (List.range P.k).map (fun t => HF.root J t)

structure Signature (nb : Nat) where
  saltR    : Salt32
  keyKJ    : Node nb
  forsSk   : List (Node nb)
  forsAuth : List (List (Node nb))
  htWots   : List (List (Node nb))
  htAuth   : List (List (Node nb))

def layerIdx (P : Params) (leafJ l : Nat) : Nat :=
  leafJ / (2 ^ ((List.range l).foldl (fun acc j => acc + P.hL j) 0))

abbrev sigMu (P : Params) (O : Oracles P.nodeBytes) (vk : Hash32) (msg : CtxMsg)
    (sig : Signature P.nodeBytes) : Hash32 :=
  O.hMsg vk sig.saltR msg

abbrev sigLeafJ (P : Params) (O : Oracles P.nodeBytes) (vk : Hash32) (msg : CtxMsg)
    (sig : Signature P.nodeBytes) : Nat :=
  sigMu P O vk msg sig % (2 ^ P.b)

abbrev sigSubset (P : Params) (O : Oracles P.nodeBytes) (vk : Hash32) (msg : CtxMsg)
    (sig : Signature P.nodeBytes) : List Nat :=
  O.hSubset vk (sigLeafJ P O vk msg sig) sig.keyKJ (sigMu P O vk msg sig)

abbrev sigForsRoots (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32) (msg : CtxMsg)
    (sig : Signature P.nodeBytes) : List (Node P.nodeBytes) :=
  forsRoots P O pkKey (sigLeafJ P O vk msg sig) (sigSubset P O vk msg sig) sig.forsSk sig.forsAuth

abbrev sigCommit (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32) (msg : CtxMsg)
    (sig : Signature P.nodeBytes) : Node P.nodeBytes :=
  hCommit O pkKey (sigLeafJ P O vk msg sig) sig.keyKJ (sigForsRoots P O pkKey vk msg sig)

abbrev honCommit (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes) (J : Nat) : Node P.nodeBytes :=
  hCommit O pkKey J (honKeyKJ J) (honForsRoots P O pkKey HF J)

structure VerifySpec (P : Params) (O : Oracles P.nodeBytes)
    (pkKey vk : Hash32) (root : Node P.nodeBytes) (msg : CtxMsg) (sig : Signature P.nodeBytes) : Prop where
  fors_sk_len   : sig.forsSk.length = P.k
  fors_au_len   : sig.forsAuth.length = P.k
  fors_path_len : ∀ t, t < P.k → (sig.forsAuth[t]?.getD []).length = P.a
  ht_wots_len   : sig.htWots.length = P.d
  ht_auth_len   : sig.htAuth.length = P.d
  layer_w_len   : ∀ l, l < P.d → (sig.htWots[l]?.getD []).length = P.wotsLen
  layer_a_len   : ∀ l, l < P.d → (sig.htAuth[l]?.getD []).length = P.hL l
  subset_len    : (sigSubset P O vk msg sig).length = P.k
  subset_rng    : ∀ (t x : Nat), (sigSubset P O vk msg sig)[t]? = some x → x < 2 ^ P.a
  root_ok       :
    verifyHypertree P O pkKey (sigLeafJ P O vk msg sig) (sigCommit P O pkKey vk msg sig)
      sig.htWots sig.htAuth P.d 0 = root

structure SignRecord (nb : Nat) where
  msg    : CtxMsg
  saltR  : Salt32
  mu     : Hash32
  leafJ  : Nat
  subset : List Nat
  sig    : Signature nb

def htAddrUsed (P : Params) (transcript : List (SignRecord P.nodeBytes)) (l tr lf : Nat) : Prop :=
  ∃ rec ∈ transcript,
    layerIdx P rec.leafJ l / (2 ^ P.hL l) = tr ∧
    layerIdx P rec.leafJ l % (2 ^ P.hL l) = lf

/-- **Corollary 1 (Visited-only split on hypertree events):** Tags the exact layer where the event
    occurs as either previously visited in `transcript` or completely unused; at an unused address,
    also invokes `wots_unused_key_event` when `leafS = leafH` to extract the signature-derived
    tip preimage / penultimate collision without referencing any honest signed message! -/
def HtEventSplit (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32) (H : HonestHt P O pkKey)
    (transcript : List (SignRecord P.nodeBytes)) (htWots htAuth : List (List (Node P.nodeBytes))) :
    Nat → Nat → Nat → Node P.nodeBytes → Node P.nodeBytes → Prop
  | 0, _, _, _, _ => False
  | rem + 1, layer, leafJ, honCur, curRoot =>
      let hl := P.hL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let wL := htWots[layer]?.getD []
      let aL := htAuth[layer]?.getD []
      let leafS := wotsOtk P O pkKey layer tr lf
        (wotsVerifyTops P O pkKey layer tr lf (hcEncode P curRoot) wL)
      let leafH := wotsOtk P O pkKey layer tr lf
        (wotsHonestTops P O pkKey layer tr lf (H.wotsSk layer tr lf))
      let nextRoot := climbMerkle O pkKey layer tr 0 lf leafS aL
      let evUsed :=
        WotsEvent P O pkKey layer tr lf (H.wotsSk layer tr lf) honCur curRoot wL ∨
        ClimbMerge O pkKey layer tr 0 lf leafS aL leafH (H.authPath layer tr lf)
      let evUnused :=
        UnusedWotsEvent P O pkKey layer tr lf (H.wotsSk layer tr lf) curRoot wL ∨
        ClimbMerge O pkKey layer tr 0 lf leafS aL leafH (H.authPath layer tr lf)
      (htAddrUsed P transcript layer tr lf ∧ evUsed) ∨
      (¬ htAddrUsed P transcript layer tr lf ∧ evUnused) ∨
      HtEventSplit P O pkKey H transcript htWots htAuth rem (layer + 1) tr (H.treeRoot layer tr) nextRoot

theorem htEvent_split_used_unused (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (H : HonestHt P O pkKey) (transcript : List (SignRecord P.nodeBytes))
    (htWots htAuth : List (List (Node P.nodeBytes))) :
    ∀ (rem layer leafJ : Nat) (honCur curRoot : Node P.nodeBytes),
      (∀ l, layer ≤ l → l < layer + rem → (htWots[l]?.getD []).length = P.wotsLen) →
      HtEvent P O pkKey H htWots htAuth rem layer leafJ honCur curRoot →
      HtEventSplit P O pkKey H transcript htWots htAuth rem layer leafJ honCur curRoot
  | 0, _, _, _, _, _, h => False.elim h
  | rem + 1, layer, leafJ, honCur, curRoot, hWlen, h => by
      unfold HtEvent at h
      unfold HtEventSplit
      let tr := leafJ / 2 ^ P.hL layer
      let lf := leafJ % 2 ^ P.hL layer
      rcases h with ⟨hLeafEq, hW⟩ | hM | hRec
      · by_cases hu : htAddrUsed P transcript layer tr lf
        · exact Or.inl ⟨hu, Or.inl hW⟩
        · have hW0 : (htWots[layer]?.getD []).length = P.wotsLen :=
            hWlen layer (Nat.le_refl _) (by omega)
          exact Or.inr (Or.inl ⟨hu, Or.inl (wots_unused_key_event P O pkKey layer tr lf
            (H.wotsSk layer tr lf) curRoot (htWots[layer]?.getD [])
            (H.sk_len layer tr lf) hW0 hLeafEq)⟩)
      · by_cases hu : htAddrUsed P transcript layer tr lf
        · exact Or.inl ⟨hu, Or.inr hM⟩
        · exact Or.inr (Or.inl ⟨hu, Or.inr hM⟩)
      · exact Or.inr (Or.inr (htEvent_split_used_unused P O pkKey H transcript htWots htAuth
          rem (layer + 1) tr (H.treeRoot layer tr) _
          (fun l h1 h2 => hWlen l (by omega) (by omega)) hRec))

def ValidRecord (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes)
    (rec : SignRecord P.nodeBytes) : Prop :=
    rec.sig.saltR = rec.saltR ∧
    rec.mu = O.hMsg vk rec.saltR rec.msg ∧
    rec.leafJ = rec.mu % (2 ^ P.b) ∧
    rec.sig.keyKJ = honKeyKJ rec.leafJ ∧
    rec.subset = O.hSubset vk rec.leafJ (honKeyKJ rec.leafJ) rec.mu ∧
    rec.subset.length = P.k ∧
    (∀ (t x : Nat), rec.subset[t]? = some x → x < 2 ^ P.a) ∧
    rec.sig.forsSk.length = P.k ∧
    rec.sig.forsAuth.length = P.k ∧
    (∀ (t x : Nat), rec.subset[t]? = some x →
      rec.sig.forsSk[t]? = some (HF.sk rec.leafJ (t * 2 ^ P.a + x)) ∧
      rec.sig.forsAuth[t]? = some (HF.auth rec.leafJ (t * 2 ^ P.a + x))) ∧
    rec.sig.htWots.length = P.d ∧
    rec.sig.htAuth.length = P.d ∧
    (∀ l, l < P.d →
      let idxL := layerIdx P rec.leafJ l
      let trL  := idxL / (2 ^ P.hL l)
      let lfL  := idxL % (2 ^ P.hL l)
      rec.sig.htAuth[l]?.getD [] = H.authPath l trL lfL ∧
      (l = 0 → rec.sig.htWots[l]?.getD [] =
        wotsSignElems P O pkKey l trL lfL
          (hcEncode P (honCommit P O pkKey HF honKeyKJ rec.leafJ))
          (H.wotsSk l trL lfL)) ∧
      (0 < l → rec.sig.htWots[l]?.getD [] =
        wotsSignElems P O pkKey l trL lfL
          (hcEncode P (H.treeRoot (l - 1) idxL))
          (H.wotsSk l trL lfL)))

def ValidTranscript (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes)
    (transcript : List (SignRecord P.nodeBytes)) : Prop :=
  ∀ rec ∈ transcript, ValidRecord P O pkKey vk H HF honKeyKJ rec

def ForsLeafOpened (P : Params) (transcript : List (SignRecord P.nodeBytes)) (J t x : Nat) : Prop :=
  ∃ rec ∈ transcript, rec.leafJ = J ∧ rec.subset[t]? = some x

def ForsSubsetCovered (P : Params) (transcript : List (SignRecord P.nodeBytes))
    (J : Nat) (subset : List Nat) : Prop :=
  ∀ (t x : Nat), subset[t]? = some x → ForsLeafOpened P transcript J t x

def ForsLeafEvent (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (HF : HonestFors P O pkKey) (transcript : List (SignRecord P.nodeBytes))
    (J : Nat) (subset : List Nat) (forsSk : List (Node P.nodeBytes))
    (forsAuth : List (List (Node P.nodeBytes))) : Prop :=
  ∃ (t x : Nat) (s : Node P.nodeBytes) (ap : List (Node P.nodeBytes)),
    subset[t]? = some x ∧ forsSk[t]? = some s ∧ forsAuth[t]? = some ap ∧
    let g := t * (2 ^ P.a) + x
    let honSk := HF.sk J g
    let honLeaf := O.forsLeaf pkKey J g honSk
    let sigLeaf := O.forsLeaf pkKey J g s
    ((s ≠ honSk ∧ sigLeaf = honLeaf) ∨
     ClimbMerge O pkKey forsLayerTag J 0 g sigLeaf ap honLeaf (HF.auth J g) ∨
     (¬ ForsLeafOpened P transcript J t x ∧ s = honSk))

theorem fors_tree_event_or_honest (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (HF : HonestFors P O pkKey) (transcript : List (SignRecord P.nodeBytes))
    (J : Nat) (subset : List Nat) (forsSk : List (Node P.nodeBytes))
    (forsAuth : List (List (Node P.nodeBytes)))
    (hsub_len : subset.length = P.k)
    (hsub_rng : ∀ (t x : Nat), subset[t]? = some x → x < 2 ^ P.a)
    (hsk_len : forsSk.length = P.k) (hau_len : forsAuth.length = P.k)
    (hpath_len : ∀ t, t < P.k → (forsAuth[t]?.getD []).length = P.a)
    (hroots : forsRoots P O pkKey J subset forsSk forsAuth = honForsRoots P O pkKey HF J) :
    ForsLeafEvent P O pkKey HF transcript J subset forsSk forsAuth ∨
    (ForsSubsetCovered P transcript J subset ∧
      ∀ (t x : Nat), subset[t]? = some x →
        forsSk[t]? = some (HF.sk J (t * 2 ^ P.a + x)) ∧
        forsAuth[t]? = some (HF.auth J (t * 2 ^ P.a + x))) := by
  by_cases hAll : ∀ (t x : Nat), subset[t]? = some x →
      ForsLeafOpened P transcript J t x ∧
      forsSk[t]? = some (HF.sk J (t * 2 ^ P.a + x)) ∧
      forsAuth[t]? = some (HF.auth J (t * 2 ^ P.a + x))
  · right
    exact ⟨fun t x hx => (hAll t x hx).1, fun t x hx => (hAll t x hx).2⟩
  · left
    have hex : ∃ (t x : Nat), subset[t]? = some x ∧
        ¬ (ForsLeafOpened P transcript J t x ∧
           forsSk[t]? = some (HF.sk J (t * 2 ^ P.a + x)) ∧
           forsAuth[t]? = some (HF.auth J (t * 2 ^ P.a + x))) := by
      apply Classical.byContradiction
      intro hno; apply hAll
      intro t x hx
      apply Classical.byContradiction
      intro hbad; exact hno ⟨t, x, hx, hbad⟩
    rcases hex with ⟨t, x, hx, hbad⟩
    have ht : t < P.k := by
      have := lt_length_of_getElem?_eq_some subset t x hx; omega
    have hxr : x < 2 ^ P.a := hsub_rng t x hx
    have hsk_t : t < forsSk.length := by omega
    have hau_t : t < forsAuth.length := by omega
    let s  := forsSk[t]'hsk_t
    let ap := forsAuth[t]'hau_t
    let g  := t * (2 ^ P.a) + x
    have hsk_some : forsSk[t]? = some s := List.getElem?_eq_getElem hsk_t
    have hau_some : forsAuth[t]? = some ap := List.getElem?_eq_getElem hau_t
    have hroot_t := congrArg (fun l => l[t]?.getD (zeroNode P.nodeBytes)) hroots
    unfold forsRoots honForsRoots at hroot_t
    rw [List.getElem?_map, List.getElem?_range ht, List.getElem?_map, List.getElem?_range ht] at hroot_t
    simp only [Option.map_some, Option.getD_some, hx, hsk_some, hau_some] at hroot_t
    have hhon_climb := HF.climb_ok J t x ht hxr
    have hap_len : ap.length = P.a := by
      have h := hpath_len t ht; rw [hau_some] at h; simpa using h
    refine ⟨t, x, s, ap, hx, hsk_some, hau_some, ?_⟩
    by_cases hs_eq : s = HF.sk J g
    · by_cases hap_eq : ap = HF.auth J g
      · right; right
        have hnotopen : ¬ ForsLeafOpened P transcript J t x := by
          intro hopen; apply hbad
          exact ⟨hopen, by rw [hsk_some, hs_eq], by rw [hau_some, hap_eq]⟩
        exact ⟨hnotopen, hs_eq⟩
      · right; left
        exact climbMerkle_merge O pkKey forsLayerTag J 0 g
          (O.forsLeaf pkKey J g s) (O.forsLeaf pkKey J g (HF.sk J g))
          ap (HF.auth J g) (by rw [hap_len, HF.auth_len]) (Or.inr hap_eq)
          (hroot_t.trans hhon_climb.symm)
    · by_cases hleaf_eq : O.forsLeaf pkKey J g s = O.forsLeaf pkKey J g (HF.sk J g)
      · exact Or.inl ⟨hs_eq, hleaf_eq⟩
      · right; left
        exact climbMerkle_merge O pkKey forsLayerTag J 0 g
          (O.forsLeaf pkKey J g s) (O.forsLeaf pkKey J g (HF.sk J g))
          ap (HF.auth J g) (by rw [hap_len, HF.auth_len]) (Or.inl hleaf_eq)
          (hroot_t.trans hhon_climb.symm)

/-- Complete `SUF-CMA` forgery event disjunction (Lemma A.1, covering both `0x58` and `0x59`).
    Note: Branch 5 preserves `sig.keyKJ = honKeyKJ J` (already established before FORS coverage),
    matching the exact `u-tsr` reduction hypothesis. -/
def ForgeryEvent (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes)
    (transcript : List (SignRecord P.nodeBytes))
    (msg : CtxMsg) (sig : Signature P.nodeBytes) : Prop :=
  let mu := sigMu P O vk msg sig
  let J  := sigLeafJ P O vk msg sig
  let subset := sigSubset P O vk msg sig
  let honC := honCommit P O pkKey HF honKeyKJ J
  let sigC := sigCommit P O pkKey vk msg sig
  HtEventSplit P O pkKey H transcript sig.htWots sig.htAuth P.d 0 J honC sigC
  ∨ FoldTreeMerge (fun h idx l r => O.hCommitNode pkKey h J idx l r) (P.k + 1) 0
      (sig.keyKJ :: sigForsRoots P O pkKey vk msg sig)
      (honKeyKJ J :: honForsRoots P O pkKey HF J)
  ∨ ForsLeafEvent P O pkKey HF transcript J subset sig.forsSk sig.forsAuth
  ∨ (∃ rec ∈ transcript, rec.mu = mu ∧ (rec.saltR ≠ sig.saltR ∨ rec.msg ≠ msg))
  ∨ ((∀ rec ∈ transcript, rec.mu ≠ mu) ∧ ForsSubsetCovered P transcript J subset ∧
      sig.keyKJ = honKeyKJ J)

/-- **Completeness:** Every valid honest signing record satisfies `VerifySpec` identically. -/
theorem honestSig_verifies (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes)
    (hDpos : 0 < P.d)
    (rec : SignRecord P.nodeBytes) (hrec : ValidRecord P O pkKey vk H HF honKeyKJ rec) :
    VerifySpec P O pkKey vk (H.treeRoot (P.d - 1) 0) rec.msg rec.sig := by
  rcases hrec with ⟨hR, hMu, hJ, hKJ, hSub, hSubLen, hSubRng, hFskLen, hFauLen, hFvals, hWlen, hAlen, hHT⟩
  have hMuEq : sigMu P O vk rec.msg rec.sig = rec.mu := by simp only [sigMu, hR, hMu]
  have hJEq  : sigLeafJ P O vk rec.msg rec.sig = rec.leafJ := by simp only [sigLeafJ, hMuEq, hJ]
  have hSubEq : sigSubset P O vk rec.msg rec.sig = rec.subset := by
    simp only [sigSubset, hMuEq, hJEq, hKJ, hSub]
  have hRootsEq : sigForsRoots P O pkKey vk rec.msg rec.sig = honForsRoots P O pkKey HF rec.leafJ := by
    simp only [sigForsRoots, hJEq, hSubEq]
    unfold forsRoots honForsRoots
    apply List.ext_getElem (by simp)
    intro t ht1 _
    simp only [List.length_map, List.length_range] at ht1
    simp only [List.getElem_map, List.getElem_range]
    have hts : t < rec.subset.length := by omega
    have hxs : rec.subset[t]? = some (rec.subset[t]'hts) := List.getElem?_eq_getElem hts
    rcases hFvals t (rec.subset[t]'hts) hxs with ⟨hsk, hau⟩
    rw [hxs, hsk, hau]
    simp only [Option.getD_some]
    exact HF.climb_ok rec.leafJ t (rec.subset[t]'hts) ht1 (hSubRng t _ hxs)
  have hCommitEq : sigCommit P O pkKey vk rec.msg rec.sig = honCommit P O pkKey HF honKeyKJ rec.leafJ := by
    simp only [sigCommit, honCommit, hJEq, hKJ, hRootsEq]
  refine ⟨hFskLen, hFauLen, ?_, hWlen, hAlen, ?_, ?_, by rw [hSubEq]; exact hSubLen,
    by rw [hSubEq]; exact hSubRng, ?_⟩
  · intro t ht
    have hts : t < rec.subset.length := by omega
    have hxs : rec.subset[t]? = some (rec.subset[t]'hts) := List.getElem?_eq_getElem hts
    rcases hFvals t _ hxs with ⟨_, hau⟩
    rw [hau]; simp [HF.auth_len]
  · intro l hl
    rcases hHT l hl with ⟨_, hW0, hWpos⟩
    cases l with
    | zero =>
        rw [hW0 rfl]
        simp [wotsSignElems, (hcEncode_props P _).1]
    | succ l' =>
        rw [hWpos (Nat.zero_lt_succ l')]
        simp [wotsSignElems, (hcEncode_props P _).1]
  · intro l hl
    rw [(hHT l hl).1]; exact H.auth_len _ _ _
  · rw [hJEq, hCommitEq]
    have hComp := honest_hypertree_complete P O pkKey H rec.sig.htWots rec.sig.htAuth P.d 0 rec.leafJ
      (honCommit P O pkKey HF honKeyKJ rec.leafJ) (fun l _ hlt => by
        have hlt' : l < P.d := by omega
        have h := hHT l hlt'
        simpa [layerIdx] using h)
    rw [hComp]
    have hne : P.d ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
    have hfold0 : (List.range P.d).foldl (fun acc j => acc + P.hL (0 + j)) 0 = P.b := by
      have hfn : (fun acc j => acc + P.hL (0 + j)) = (fun acc j => acc + P.hL j) := by
        funext acc j; simp
      rw [hfn]; exact P.hSum_d
    rw [hfold0]
    have hJlt : rec.leafJ < 2 ^ P.b := by rw [hJ]; exact Nat.mod_lt _ (Nat.two_pow_pos P.b)
    rw [Nat.div_eq_of_lt hJlt]; simp

/-- **Lemma A.1 (Full SUF-CMA forgery-trace classification, unified for `0x58` and `0x59`):**
    Any accepting `(msg, sig)` not literally present in `transcript` MUST witness one of the five
    explicit `ForgeryEvent` branches (visited/unused hypertree event, `H_COMMIT_NODE` merge,
    FORS leaf/Merkle event, strong message-digest target hit, or fresh FORS subset coverage). -/
theorem blincs_forgery_classification (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes)
    (hDpos : 0 < P.d)
    (transcript : List (SignRecord P.nodeBytes))
    (hT : ValidTranscript P O pkKey vk H HF honKeyKJ transcript)
    (msg : CtxMsg) (sig : Signature P.nodeBytes)
    (hVer : VerifySpec P O pkKey vk (H.treeRoot (P.d - 1) 0) msg sig)
    (hFresh : ∀ rec ∈ transcript, rec.msg ≠ msg ∨ rec.sig ≠ sig) :
    ForgeryEvent P O pkKey vk H HF honKeyKJ transcript msg sig := by
  let mu := sigMu P O vk msg sig
  let J  := sigLeafJ P O vk msg sig
  let subset := sigSubset P O vk msg sig
  let honC := honCommit P O pkKey HF honKeyKJ J
  let sigC := sigCommit P O pkKey vk msg sig
  have hHtEq : verifyHypertree P O pkKey J sigC sig.htWots sig.htAuth P.d 0 =
      (if P.d = 0 then honC
       else H.treeRoot (0 + P.d - 1)
              (J / (2 ^ ((List.range P.d).foldl (fun acc j => acc + P.hL (0 + j)) 0)))) := by
    have hne : P.d ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
    have hfold0 : (List.range P.d).foldl (fun acc j => acc + P.hL (0 + j)) 0 = P.b := by
      have hfn : (fun acc j => acc + P.hL (0 + j)) = (fun acc j => acc + P.hL j) := by
        funext acc j; simp
      rw [hfn]; exact P.hSum_d
    rw [hfold0, Nat.zero_add]
    have hJlt : J < 2 ^ P.b := Nat.mod_lt _ (Nat.two_pow_pos P.b)
    rw [Nat.div_eq_of_lt hJlt]
    exact hVer.root_ok
  by_cases hHtDiff : sigC ≠ honC ∨
      ∃ l, 0 ≤ l ∧ l < 0 + P.d ∧
        let idxL := J / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))
        let trL  := idxL / (2 ^ P.hL l)
        let lfL  := idxL % (2 ^ P.hL l)
        (sig.htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
         (l = 0 ∧ sig.htWots[l]?.getD [] ≠
           wotsSignElems P O pkKey l trL lfL (hcEncode P honC) (H.wotsSk l trL lfL)) ∨
         (0 < l ∧ sig.htWots[l]?.getD [] ≠
           wotsSignElems P O pkKey l trL lfL (hcEncode P (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL)))
  · left
    exact htEvent_split_used_unused P O pkKey H transcript sig.htWots sig.htAuth P.d 0 J honC sigC
      (fun l _ hlt => hVer.layer_w_len l (by omega))
      (verifyHypertree_event P O pkKey H sig.htWots sig.htAuth P.d 0 J honC sigC
        (fun l _ hlt => hVer.layer_w_len l (by omega))
        (fun l _ hlt => hVer.layer_a_len l (by omega)) hHtEq hHtDiff)
  · have hCommitEq : sigC = honC :=
      Classical.byContradiction (fun h => hHtDiff (Or.inl h))
    have hHtHon : ∀ l, l < P.d →
        let idxL := layerIdx P J l
        let trL  := idxL / (2 ^ P.hL l)
        let lfL  := idxL % (2 ^ P.hL l)
        sig.htAuth[l]?.getD [] = H.authPath l trL lfL ∧
        (l = 0 → sig.htWots[l]?.getD [] =
          wotsSignElems P O pkKey l trL lfL (hcEncode P honC) (H.wotsSk l trL lfL)) ∧
        (0 < l → sig.htWots[l]?.getD [] =
          wotsSignElems P O pkKey l trL lfL (hcEncode P (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL)) := by
      intro l hl
      have hno : ¬ (let idxL := J / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))
          let trL  := idxL / (2 ^ P.hL l)
          let lfL  := idxL % (2 ^ P.hL l)
          sig.htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
          (l = 0 ∧ sig.htWots[l]?.getD [] ≠
            wotsSignElems P O pkKey l trL lfL (hcEncode P honC) (H.wotsSk l trL lfL)) ∨
          (0 < l ∧ sig.htWots[l]?.getD [] ≠
            wotsSignElems P O pkKey l trL lfL (hcEncode P (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) :=
        fun h => hHtDiff (Or.inr ⟨l, Nat.zero_le _, by omega, h⟩)
      have hidx_eq : J / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0)) =
                     layerIdx P J l := by
        unfold layerIdx; simp
      rw [hidx_eq] at hno
      refine ⟨Classical.byContradiction (fun h => hno (Or.inl h)),
              fun h0 => Classical.byContradiction (fun h => hno (Or.inr (Or.inl ⟨h0, h⟩))),
              fun hp => Classical.byContradiction (fun h => hno (Or.inr (Or.inr ⟨hp, h⟩)))⟩
    by_cases hFoldIn : sig.keyKJ :: sigForsRoots P O pkKey vk msg sig =
                       honKeyKJ J :: honForsRoots P O pkKey HF J
    · have hKJ_eq : sig.keyKJ = honKeyKJ J := (List.cons.inj hFoldIn).1
      have hFR_eq : sigForsRoots P O pkKey vk msg sig = honForsRoots P O pkKey HF J :=
        (List.cons.inj hFoldIn).2
      rcases fors_tree_event_or_honest P O pkKey HF transcript J subset sig.forsSk sig.forsAuth
          hVer.subset_len hVer.subset_rng hVer.fors_sk_len hVer.fors_au_len hVer.fors_path_len hFR_eq
        with hFEv | ⟨hCov, hFHon⟩
      · exact Or.inr (Or.inr (Or.inl hFEv))
      · by_cases hMuHit : ∃ rec ∈ transcript, rec.mu = mu
        · rcases hMuHit with ⟨rec, hrec_mem, hrec_mu⟩
          by_cases hSameRM : rec.saltR = sig.saltR ∧ rec.msg = msg
          · exfalso
            rcases hSameRM with ⟨hR_eq, hM_eq⟩
            have hvr := hT rec hrec_mem
            rcases hvr with ⟨hrR, hrMu, hrJ, hrKJ, hrSub, _, _, hrFskLen, hrFauLen, hrFvals, hrWlen, hrAlen, hrHT⟩
            have hJ_eq : rec.leafJ = J := by rw [hrJ, hrec_mu]
            have hSub_eq : rec.subset = subset := by
              rw [hrSub, hJ_eq, hrec_mu]; simp only [subset, sigSubset, hKJ_eq]; rfl
            have hFsk_eq : rec.sig.forsSk = sig.forsSk := by
              apply List.ext_getElem (by rw [hrFskLen, hVer.fors_sk_len])
              intro t ht1 ht2
              have hts : t < subset.length := by rw [hVer.subset_len]; omega
              have hxs : subset[t]? = some (subset[t]'hts) := List.getElem?_eq_getElem hts
              have hxrec : rec.subset[t]? = some (subset[t]'hts) := by rw [hSub_eq]; exact hxs
              have h1 := (hrFvals t _ hxrec).1
              have h2 := (hFHon t _ hxs).1
              rw [hJ_eq] at h1
              rw [List.getElem?_eq_getElem ht1] at h1
              rw [List.getElem?_eq_getElem ht2] at h2
              exact Option.some.inj (h1.trans h2.symm)
            have hFau_eq : rec.sig.forsAuth = sig.forsAuth := by
              apply List.ext_getElem (by rw [hrFauLen, hVer.fors_au_len])
              intro t ht1 ht2
              have hts : t < subset.length := by rw [hVer.subset_len]; omega
              have hxs : subset[t]? = some (subset[t]'hts) := List.getElem?_eq_getElem hts
              have hxrec : rec.subset[t]? = some (subset[t]'hts) := by rw [hSub_eq]; exact hxs
              have h1 := (hrFvals t _ hxrec).2
              have h2 := (hFHon t _ hxs).2
              rw [hJ_eq] at h1
              rw [List.getElem?_eq_getElem ht1] at h1
              rw [List.getElem?_eq_getElem ht2] at h2
              exact Option.some.inj (h1.trans h2.symm)
            have hHtW_eq : rec.sig.htWots = sig.htWots := by
              apply List.ext_getElem (by rw [hrWlen, hVer.ht_wots_len])
              intro l hl1 hl2
              have hl : l < P.d := by omega
              have h1 := hrHT l hl
              have h2 := hHtHon l hl
              rw [hJ_eq] at h1
              have heq_gd : rec.sig.htWots[l]?.getD [] = sig.htWots[l]?.getD [] := by
                cases l with
                | zero => exact (h1.2.1 rfl).trans (h2.2.1 rfl).symm
                | succ l' => exact (h1.2.2 (Nat.zero_lt_succ _)).trans (h2.2.2 (Nat.zero_lt_succ _)).symm
              rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at heq_gd
              exact heq_gd
            have hHtA_eq : rec.sig.htAuth = sig.htAuth := by
              apply List.ext_getElem (by rw [hrAlen, hVer.ht_auth_len])
              intro l hl1 hl2
              have hl : l < P.d := by omega
              have h1 := (hrHT l hl).1
              have h2 := (hHtHon l hl).1
              rw [hJ_eq] at h1
              have heq_gd : rec.sig.htAuth[l]?.getD [] = sig.htAuth[l]?.getD [] := h1.trans h2.symm
              rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at heq_gd
              exact heq_gd
            have hSig_eq : rec.sig = sig := by
              cases rsig : rec.sig
              cases ssig : sig
              simp only [rsig, ssig] at hrR hR_eq hrKJ hJ_eq hKJ_eq hFsk_eq hFau_eq hHtW_eq hHtA_eq
              congr
              · exact hrR.trans hR_eq
              · exact hrKJ.trans (by rw [hJ_eq, hKJ_eq])
            rcases hFresh rec hrec_mem with hnm | hns
            · exact hnm hM_eq
            · exact hns hSig_eq
          · right; right; right; left
            refine ⟨rec, hrec_mem, hrec_mu, ?_⟩
            apply Classical.byContradiction
            intro hno; apply hSameRM
            exact ⟨Classical.byContradiction (fun h => hno (Or.inl h)),
                   Classical.byContradiction (fun h => hno (Or.inr h))⟩
        · right; right; right; right
          exact ⟨fun rec hm heq => hMuHit ⟨rec, hm, heq⟩, hCov, hKJ_eq⟩
    · right; left
      have hl1 : (sig.keyKJ :: sigForsRoots P O pkKey vk msg sig).length = P.k + 1 := by
        simp [sigForsRoots, forsRoots]
      have hl2 : (honKeyKJ J :: honForsRoots P O pkKey HF J).length = P.k + 1 := by
        simp [honForsRoots]
      have hm := foldTree_merge (fun h idx l r => O.hCommitNode pkKey h J idx l r)
        (sig.keyKJ :: sigForsRoots P O pkKey vk msg sig)
        (honKeyKJ J :: honForsRoots P O pkKey HF J)
        (by rw [hl1, hl2]) hFoldIn hCommitEq
      rw [hl1] at hm
      exact hm

/-- **Lemma 1 & Proposition 2(2b) (EUF-CMA fresh-message trace classification, unified for `0x58` and `0x59`).** -/
def FreshMessageEvent (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes)
    (transcript : List (SignRecord P.nodeBytes))
    (msg : CtxMsg) (sig : Signature P.nodeBytes) : Prop :=
  let mu := sigMu P O vk msg sig
  let J  := sigLeafJ P O vk msg sig
  let subset := sigSubset P O vk msg sig
  let honC := honCommit P O pkKey HF honKeyKJ J
  let sigC := sigCommit P O pkKey vk msg sig
  HtEventSplit P O pkKey H transcript sig.htWots sig.htAuth P.d 0 J honC sigC
  ∨ FoldTreeMerge (fun h idx l r => O.hCommitNode pkKey h J idx l r) (P.k + 1) 0
      (sig.keyKJ :: sigForsRoots P O pkKey vk msg sig)
      (honKeyKJ J :: honForsRoots P O pkKey HF J)
  ∨ ForsLeafEvent P O pkKey HF transcript J subset sig.forsSk sig.forsAuth
  ∨ (∃ rec ∈ transcript, rec.mu = mu ∧ rec.msg ≠ msg)
  ∨ ((∀ rec ∈ transcript, rec.mu ≠ mu) ∧ ForsSubsetCovered P transcript J subset ∧
      sig.keyKJ = honKeyKJ J)

theorem blincs_fresh_message_classification (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes)
    (hDpos : 0 < P.d)
    (transcript : List (SignRecord P.nodeBytes))
    (hT : ValidTranscript P O pkKey vk H HF honKeyKJ transcript)
    (msg : CtxMsg) (sig : Signature P.nodeBytes)
    (hVer : VerifySpec P O pkKey vk (H.treeRoot (P.d - 1) 0) msg sig)
    (hFreshMsg : ∀ rec ∈ transcript, rec.msg ≠ msg) :
    FreshMessageEvent P O pkKey vk H HF honKeyKJ transcript msg sig := by
  have hSuf := blincs_forgery_classification P O pkKey vk H HF honKeyKJ hDpos
    transcript hT msg sig hVer (fun rec hm => Or.inl (hFreshMsg rec hm))
  rcases hSuf with h1 | h2 | h3 | ⟨rec, hm, hmu, _⟩ | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rec, hm, hmu, hFreshMsg rec hm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))

/-- **Same-tree distinct-leaf Merkle LCA collision extractor (trace-pinned, non-vacuous!):**
    If two distinct leaf indices `idx1 ≠ idx2` in the same tree (`idx1 / 2^p.length = idx2 / 2^p.length`)
    climb using the SAME authentication path `p` to an equal root, then at or above their lowest
    common ancestor height `h`, ONE of three trace-pinned witnesses holds:
      1. `idx1 ≠ idx2 ∧ c1 = c2`: distinct sibling addresses carry equal intermediate nodes
         (cross-tweak sibling equality);
      2. `idx1 % 2 ≠ idx2 % 2 ∧ c1 ≠ c2`: the TWO ACTUAL TRACE ORDERED PAIRS (`(c1, sib)` vs `(sib, c2)`
         when `idx1` is even, or `(sib, c1)` vs `(c2, sib)` when `idx1` is odd) are provably distinct
         ordered pairs yet collide under the exact same `O.merkleNode pkKey layer h tree (idx1 / 2)`!
      3. `ClimbMerge` strictly above height `h` from the two actual distinct parent outputs! -/
def SameTreeDistinctLeafEvent {nb : Nat} (O : Oracles nb) (pkKey : Hash32) (layer tree : Nat) :
    Nat → Nat → Nat → Node nb → Node nb → List (Node nb) → Prop
  | _, _, _, _, _, [] => False
  | h, idx1, idx2, c1, c2, sib :: rest =>
      if idx1 / 2 = idx2 / 2 then
        (idx1 ≠ idx2 ∧ c1 = c2) ∨
        (idx1 % 2 ≠ idx2 % 2 ∧ c1 ≠ c2 ∧
          merkleStep O pkKey layer tree h idx1 c1 sib =
          merkleStep O pkKey layer tree h idx2 c2 sib ∧
          ((idx1 % 2 = 0 ∧ (c1 ≠ sib ∨ sib ≠ c2)) ∨
           (idx1 % 2 ≠ 0 ∧ (sib ≠ c2 ∨ c1 ≠ sib)))) ∨
        ClimbMerge O pkKey layer tree (h + 1) (idx1 / 2)
          (merkleStep O pkKey layer tree h idx1 c1 sib) rest
          (merkleStep O pkKey layer tree h idx2 c2 sib) rest
      else
        SameTreeDistinctLeafEvent O pkKey layer tree (h + 1) (idx1 / 2) (idx2 / 2)
          (merkleStep O pkKey layer tree h idx1 c1 sib)
          (merkleStep O pkKey layer tree h idx2 c2 sib) rest

theorem climbMerkle_distinct_idx_lca {nb : Nat} (O : Oracles nb) (pkKey : Hash32) (layer tree : Nat) :
    ∀ (p : List (Node nb)) (h idx1 idx2 : Nat) (c1 c2 : Node nb),
      idx1 ≠ idx2 →
      idx1 / (2 ^ p.length) = idx2 / (2 ^ p.length) →
      climbMerkle O pkKey layer tree h idx1 c1 p =
      climbMerkle O pkKey layer tree h idx2 c2 p →
      SameTreeDistinctLeafEvent O pkKey layer tree h idx1 idx2 c1 c2 p
  | [], _, idx1, idx2, _, _, hne, hsame, _ => by
      simp at hsame; exact absurd hsame hne
  | sib :: rest, h, idx1, idx2, c1, c2, hne, hsame, hEq => by
      simp only [climbMerkle] at hEq
      unfold SameTreeDistinctLeafEvent
      by_cases hpar : idx1 / 2 = idx2 / 2
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hpar))]
        by_cases hc : c1 = c2
        · exact Or.inl ⟨hne, hc⟩
        · by_cases hstep : merkleStep O pkKey layer tree h idx1 c1 sib =
                           merkleStep O pkKey layer tree h idx2 c2 sib
          · right; left
            have hmod_ne : idx1 % 2 ≠ idx2 % 2 := by omega
            refine ⟨hmod_ne, hc, hstep, ?_⟩
            by_cases hm1 : idx1 % 2 = 0
            · left
              refine ⟨hm1, ?_⟩
              by_cases hcs : c1 = sib
              · exact Or.inr (by rw [← hcs]; exact hc)
              · exact Or.inl hcs
            · right
              refine ⟨hm1, ?_⟩
              by_cases hcs : sib = c2
              · exact Or.inr (by rw [hcs]; exact hc)
              · exact Or.inl hcs
          · right; right
            rw [← hpar] at hEq
            exact climbMerkle_merge O pkKey layer tree (h + 1) (idx1 / 2)
              (merkleStep O pkKey layer tree h idx1 c1 sib)
              (merkleStep O pkKey layer tree h idx2 c2 sib)
              rest rest rfl (Or.inl hstep) hEq
      · rw [ite_eq_right_iff.mpr (fun h0 => False.elim (hpar h0))]
        have hsame' : (idx1 / 2) / (2 ^ rest.length) = (idx2 / 2) / (2 ^ rest.length) := by
          simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2,
            ← Nat.div_div_eq_div_mul] at hsame
          exact hsame
        exact climbMerkle_distinct_idx_lca O pkKey layer tree rest (h + 1) (idx1 / 2) (idx2 / 2)
          (merkleStep O pkKey layer tree h idx1 c1 sib)
          (merkleStep O pkKey layer tree h idx2 c2 sib) hpar hsame' hEq

/-- **BUFF `MBS` structural case split (unified for `0x58` and `0x59`):**
    If one signature `sig` verifies two distinct messages `msg1 ≠ msg2` under one verifying key `vk`
    and root `root`, then ONE of four explicit structural cases holds:
      1. `H_MSG` collision (`mu1 = mu2 ∧ msg1 ≠ msg2`);
      2. `H_SUBSET` selector collision (`mu1 ≠ mu2 ∧ J1 = J2 ∧ sub1 = sub2`);
      3. `J1 = J2 ∧ sub1 ≠ sub2 ∧ sigCommit1 = sigCommit2`: extracts EITHER a concrete trace-pinned
         `0A H_COMMIT_NODE` `FoldTreeMerge` collision OR a concrete trace-pinned FORS tree LCA
         collision (`SameTreeDistinctLeafEvent`) on a FORS tree `t` with distinct leaves `x1 ≠ x2`;
      4. Distinct hypertree inputs `(J1, sigCommit1) ≠ (J2, sigCommit2)` reconciling via
         `verifyHypertree` to the same top root `root` (in Appendix B Theorem B.1, ideal-compression
         collision/cycle-freedom then bounds this case). -/
theorem blincs_mbs_case_split (P : Params) (O : Oracles P.nodeBytes)
    (pkKey vk : Hash32) (root : Node P.nodeBytes)
    (msg1 msg2 : CtxMsg) (sig : Signature P.nodeBytes)
    (hNe : msg1 ≠ msg2)
    (hV1 : VerifySpec P O pkKey vk root msg1 sig)
    (hV2 : VerifySpec P O pkKey vk root msg2 sig) :
    let mu1 := sigMu P O vk msg1 sig
    let mu2 := sigMu P O vk msg2 sig
    let J1  := sigLeafJ P O vk msg1 sig
    let J2  := sigLeafJ P O vk msg2 sig
    let sub1 := sigSubset P O vk msg1 sig
    let sub2 := sigSubset P O vk msg2 sig
    (mu1 = mu2 ∧ msg1 ≠ msg2)
    ∨ (mu1 ≠ mu2 ∧ J1 = J2 ∧ sub1 = sub2)
    ∨ (J1 = J2 ∧ sub1 ≠ sub2 ∧
        sigCommit P O pkKey vk msg1 sig = sigCommit P O pkKey vk msg2 sig ∧
        (FoldTreeMerge (fun h idx l r => O.hCommitNode pkKey h J1 idx l r) (P.k + 1) 0
            (sig.keyKJ :: sigForsRoots P O pkKey vk msg1 sig)
            (sig.keyKJ :: sigForsRoots P O pkKey vk msg2 sig)
         ∨ ∃ (t x1 x2 : Nat) (s : Node P.nodeBytes) (ap : List (Node P.nodeBytes)),
            sub1[t]? = some x1 ∧ sub2[t]? = some x2 ∧ x1 ≠ x2 ∧
            sig.forsSk[t]? = some s ∧ sig.forsAuth[t]? = some ap ∧
            SameTreeDistinctLeafEvent O pkKey forsLayerTag J1 0
              (t * 2 ^ P.a + x1) (t * 2 ^ P.a + x2)
              (O.forsLeaf pkKey J1 (t * 2 ^ P.a + x1) s)
              (O.forsLeaf pkKey J1 (t * 2 ^ P.a + x2) s) ap))
    ∨ ((J1 ≠ J2 ∨ sigCommit P O pkKey vk msg1 sig ≠ sigCommit P O pkKey vk msg2 sig) ∧
        verifyHypertree P O pkKey J1 (sigCommit P O pkKey vk msg1 sig) sig.htWots sig.htAuth P.d 0 =
        verifyHypertree P O pkKey J2 (sigCommit P O pkKey vk msg2 sig) sig.htWots sig.htAuth P.d 0) := by
  by_cases hmu : sigMu P O vk msg1 sig = sigMu P O vk msg2 sig
  · exact Or.inl ⟨hmu, hNe⟩
  · by_cases hJ : sigLeafJ P O vk msg1 sig = sigLeafJ P O vk msg2 sig
    · by_cases hSub : sigSubset P O vk msg1 sig = sigSubset P O vk msg2 sig
      · exact Or.inr (Or.inl ⟨hmu, hJ, hSub⟩)
      · by_cases hCom : sigCommit P O pkKey vk msg1 sig = sigCommit P O pkKey vk msg2 sig
        · right; right; left
          refine ⟨hJ, hSub, hCom, ?_⟩
          by_cases hFR : sigForsRoots P O pkKey vk msg1 sig = sigForsRoots P O pkKey vk msg2 sig
          · right
            have hex : ∃ (t : Nat) (_ : t < P.k),
                (sigSubset P O vk msg1 sig)[t]? ≠ (sigSubset P O vk msg2 sig)[t]? := by
              apply Classical.byContradiction
              intro hno; apply hSub
              apply List.ext_getElem (by rw [hV1.subset_len, hV2.subset_len])
              intro t ht1 ht2
              apply Classical.byContradiction
              intro hne_t
              apply hno
              refine ⟨t, by rw [← hV1.subset_len]; exact ht1, ?_⟩
              rw [List.getElem?_eq_getElem ht1, List.getElem?_eq_getElem ht2]
              exact fun h => hne_t (Option.some.inj h)
            rcases hex with ⟨t, ht, hne_opt⟩
            have ht1 : t < (sigSubset P O vk msg1 sig).length := by rw [hV1.subset_len]; exact ht
            have ht2 : t < (sigSubset P O vk msg2 sig).length := by rw [hV2.subset_len]; exact ht
            have hsk_t : t < sig.forsSk.length := by rw [hV1.fors_sk_len]; exact ht
            have hau_t : t < sig.forsAuth.length := by rw [hV1.fors_au_len]; exact ht
            let x1 := (sigSubset P O vk msg1 sig)[t]'ht1
            let x2 := (sigSubset P O vk msg2 sig)[t]'ht2
            let s  := sig.forsSk[t]'hsk_t
            let ap := sig.forsAuth[t]'hau_t
            have hx1 : (sigSubset P O vk msg1 sig)[t]? = some x1 := List.getElem?_eq_getElem ht1
            have hx2 : (sigSubset P O vk msg2 sig)[t]? = some x2 := List.getElem?_eq_getElem ht2
            have hxne : x1 ≠ x2 := fun h => hne_opt (by rw [hx1, hx2, h])
            have hs_some : sig.forsSk[t]? = some s := List.getElem?_eq_getElem hsk_t
            have ha_some : sig.forsAuth[t]? = some ap := List.getElem?_eq_getElem hau_t
            have hroot_t := congrArg (fun l => l[t]?.getD (zeroNode P.nodeBytes)) hFR
            unfold sigForsRoots forsRoots at hroot_t
            rw [List.getElem?_map, List.getElem?_range ht, List.getElem?_map, List.getElem?_range ht] at hroot_t
            simp only [Option.map_some, Option.getD_some, hx1, hx2, hs_some, ha_some, ← hJ] at hroot_t
            have hap_len : ap.length = P.a := by
              have h := hV1.fors_path_len t ht; rw [ha_some] at h; simpa using h
            have hx1_lt : x1 < 2 ^ P.a := hV1.subset_rng t x1 hx1
            have hx2_lt : x2 < 2 ^ P.a := hV2.subset_rng t x2 hx2
            have hsame_tree : (t * 2 ^ P.a + x1) / 2 ^ ap.length = (t * 2 ^ P.a + x2) / 2 ^ ap.length := by
              rw [hap_len]
              have hpos := Nat.two_pow_pos P.a
              rw [Nat.add_comm (t * 2 ^ P.a) x1, Nat.add_comm (t * 2 ^ P.a) x2,
                  Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
                  Nat.div_eq_of_lt hx1_lt, Nat.div_eq_of_lt hx2_lt]
            refine ⟨t, x1, x2, s, ap, hx1, hx2, hxne, hs_some, ha_some, ?_⟩
            exact climbMerkle_distinct_idx_lca O pkKey forsLayerTag (sigLeafJ P O vk msg1 sig)
              ap 0 (t * 2 ^ P.a + x1) (t * 2 ^ P.a + x2) _ _ (by omega) hsame_tree hroot_t
          · left
            have hFoldNe : sig.keyKJ :: sigForsRoots P O pkKey vk msg1 sig ≠
                           sig.keyKJ :: sigForsRoots P O pkKey vk msg2 sig :=
              fun h => hFR (List.cons.inj h).2
            have hl1 : (sig.keyKJ :: sigForsRoots P O pkKey vk msg1 sig).length = P.k + 1 := by
              simp [sigForsRoots, forsRoots]
            have hl2 : (sig.keyKJ :: sigForsRoots P O pkKey vk msg2 sig).length = P.k + 1 := by
              simp [sigForsRoots, forsRoots]
            unfold sigCommit hCommit at hCom
            rw [← hJ] at hCom
            have hm := foldTree_merge (fun h idx l r => O.hCommitNode pkKey h (sigLeafJ P O vk msg1 sig) idx l r)
              (sig.keyKJ :: sigForsRoots P O pkKey vk msg1 sig)
              (sig.keyKJ :: sigForsRoots P O pkKey vk msg2 sig)
              (by rw [hl1, hl2]) hFoldNe hCom
            rw [hl1] at hm
            exact hm
        · right; right; right
          exact ⟨Or.inr hCom, hV1.root_ok.trans hV2.root_ok.symm⟩
    · right; right; right
      exact ⟨Or.inl hJ, hV1.root_ok.trans hV2.root_ok.symm⟩

/-- Context-separation helper: distinct 32-byte contexts yield distinct `CtxMsg` pairs even for identical raw messages. -/
theorem ctx_separation_fresh (c1 c2 : Ctx32) (m : Msg) (h : c1 ≠ c2) :
    (⟨c1, m⟩ : CtxMsg) ≠ ⟨c2, m⟩ := fun heq => h (congrArg CtxMsg.ctx heq)

/-! ### Non-Vacuity Fixtures for Both `paramsBlincs58` (`0x58`) and `paramsBlincs59` (`0x59`) -/

def trivOracles (P : Params) : Oracles P.nodeBytes where
  hMsg        := fun _ _ _ => 0
  hSubset     := fun _ _ _ _ => List.replicate P.k 0
  forsLeaf    := fun _ _ _ _ => zeroNode P.nodeBytes
  chainStep   := fun _ _ _ _ _ _ _ => zeroNode P.nodeBytes
  wotsOtkNode := fun _ _ _ _ _ _ _ _ => zeroNode P.nodeBytes
  merkleNode  := fun _ _ _ _ _ _ _ => zeroNode P.nodeBytes
  hCommitNode := fun _ _ _ _ _ _ => zeroNode P.nodeBytes

theorem triv_climbMerkle_zero (P : Params) (pkKey l tr : Nat) :
    ∀ h idx p, climbMerkle (trivOracles P) pkKey l tr h idx (zeroNode P.nodeBytes) p =
      zeroNode P.nodeBytes
  | _, _, [] => rfl
  | h, idx, _ :: rest => by
      simp only [climbMerkle, merkleStep, trivOracles]
      split <;> exact triv_climbMerkle_zero P pkKey l tr (h + 1) (idx / 2) rest

/-- Clean strong-induction helper for `foldStep` preserving all-zero lists (used in non-vacuity). -/
theorem foldStep_all_zero {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb)
    (hf0 : ∀ h idx x y, f h idx x y = zeroNode nb) (h : Nat) :
    ∀ (n idx : Nat) (xs : List (Node nb)), xs.length ≤ n →
      (∀ i (hi : i < xs.length), xs[i]'hi = zeroNode nb) →
      ∀ i (hi : i < (foldStep f h idx xs).length), (foldStep f h idx xs)[i]'hi = zeroNode nb
  | 0, _, xs, hlen, _, i, hi => by
      cases xs with
      | nil => simp [foldStep] at hi
      | cons _ _ => simp at hlen
  | n + 1, idx, xs, hlen, hxs, i, hi => by
      cases xs with
      | nil => simp [foldStep] at hi
      | cons a rest =>
          cases rest with
          | nil =>
              simp [foldStep] at hi
              subst hi
              simpa [foldStep] using hxs 0 (Nat.zero_lt_succ _)
          | cons b rest' =>
              cases i with
              | zero => simpa [foldStep] using hf0 h idx a b
              | succ j =>
                  have hlt : rest'.length ≤ n := by simp at hlen; omega
                  have hrest : ∀ r (hr : r < rest'.length), rest'[r]'hr = zeroNode nb :=
                    fun r hr => hxs (r + 2) (Nat.succ_lt_succ (Nat.succ_lt_succ hr))
                  exact foldStep_all_zero f hf0 h n (idx + 1) rest' hlt hrest j
                    (by simpa [foldStep] using hi)

theorem foldTree_all_zero {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb)
    (hf0 : ∀ h idx x y, f h idx x y = zeroNode nb) :
    ∀ (fuel h : Nat) (xs : List (Node nb)),
      (∀ i (hi : i < xs.length), xs[i]'hi = zeroNode nb) →
      foldTreeAux f fuel h xs = zeroNode nb
  | 0, _, xs, hxs => by
      cases xs with
      | nil => rfl
      | cons a _ =>
          simp only [foldTreeAux, List.headD_cons]
          exact hxs 0 (Nat.zero_lt_succ _)
  | fuel + 1, h, xs, hxs => by
      simp only [foldTreeAux]
      split
      · cases xs with
        | nil => rfl
        | cons a _ =>
            simp only [List.headD_cons]
            exact hxs 0 (Nat.zero_lt_succ _)
      · exact foldTree_all_zero f hf0 fuel (h + 1) (foldStep f h 0 xs)
          (foldStep_all_zero f hf0 h xs.length 0 xs (Nat.le_refl _) hxs)

/-- Non-vacuity theorem: for ANY `Params` with `0 < P.d` (in particular BOTH `paramsBlincs58` and
    `paramsBlincs59`), all hypotheses of `blincs_fresh_message_classification` and `honestSig_verifies`
    are jointly satisfiable with a **non-empty** `ValidTranscript` (`transcript ≠ []`)! -/
theorem classification_hypotheses_satisfiable (P : Params) (hDpos : 0 < P.d) :
    ∃ (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
      (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes)
      (transcript : List (SignRecord P.nodeBytes)) (msg : CtxMsg) (sig : Signature P.nodeBytes),
      transcript ≠ [] ∧
      ValidTranscript P O pkKey vk H HF honKeyKJ transcript ∧
      VerifySpec P O pkKey vk (H.treeRoot (P.d - 1) 0) msg sig ∧
      (∀ rec ∈ transcript, rec.msg ≠ msg) := by
  let O := trivOracles P
  let H : HonestHt P O 0 := {
    wotsSk   := fun _ _ _ => List.replicate P.wotsLen (zeroNode P.nodeBytes)
    authPath := fun l _ _ => List.replicate (P.hL l) (zeroNode P.nodeBytes)
    treeRoot := fun _ _ => zeroNode P.nodeBytes
    sk_len   := fun _ _ _ => List.length_replicate
    auth_len := fun l _ _ => List.length_replicate
    climb_ok := fun l tr lf _ => by
      have hw : wotsOtk P O 0 l tr lf
          (wotsHonestTops P O 0 l tr lf (List.replicate P.wotsLen (zeroNode P.nodeBytes))) =
          zeroNode P.nodeBytes := by
        unfold wotsOtk foldTree
        apply foldTree_all_zero _ (fun _ _ _ _ => rfl)
        intro i hi
        simp only [wotsHonestTops, List.getElem_map, List.getElem_range]
        have hpos : 0 < P.w - 1 := by have := P.hW; omega
        cases hw1 : P.w - 1 with
        | zero => omega
        | succ m =>
            have hwalk : ∀ p s x, walkChain O 0 l i tr lf p (s + 1) x = zeroNode P.nodeBytes := by
              intro p s
              induction s generalizing p with
              | zero => intro x; rfl
              | succ s' ih => intro x; exact ih (p + 1) _
            exact hwalk 0 m _
      rw [hw]
      exact triv_climbMerkle_zero P 0 l tr 0 lf _
  }
  let HF : HonestFors P O 0 := {
    sk       := fun _ _ => zeroNode P.nodeBytes
    auth     := fun _ _ => List.replicate P.a (zeroNode P.nodeBytes)
    root     := fun _ _ => zeroNode P.nodeBytes
    auth_len := fun _ _ => List.length_replicate
    climb_ok := fun J t x _ _ => triv_climbMerkle_zero P 0 forsLayerTag J 0 _ _
  }
  let sig : Signature P.nodeBytes := {
    saltR    := 0
    keyKJ    := zeroNode P.nodeBytes
    forsSk   := List.replicate P.k (zeroNode P.nodeBytes)
    forsAuth := List.replicate P.k (List.replicate P.a (zeroNode P.nodeBytes))
    htWots   := List.replicate P.d (List.replicate P.wotsLen (zeroNode P.nodeBytes))
    htAuth   := (List.range P.d).map (fun l => List.replicate (P.hL l) (zeroNode P.nodeBytes))
  }
  let rec0 : SignRecord P.nodeBytes := {
    msg    := ⟨0, []⟩
    saltR  := 0
    mu     := 0
    leafJ  := 0
    subset := List.replicate P.k 0
    sig    := sig
  }
  have hRec0 : ValidRecord P O 0 0 H HF (fun _ => zeroNode P.nodeBytes) rec0 := by
    have hwk0 : ∀ l c tr lf p s, walkChain O 0 l c tr lf p s (zeroNode P.nodeBytes) = zeroNode P.nodeBytes := by
      intro l c tr lf p s; induction s generalizing p with
      | zero => rfl
      | succ s' ih => exact ih (p + 1)
    have hwSign : ∀ l tr lf (y : Node P.nodeBytes),
        wotsSignElems P O 0 l tr lf (hcEncode P y) (List.replicate P.wotsLen (zeroNode P.nodeBytes)) =
        List.replicate P.wotsLen (zeroNode P.nodeBytes) := by
      intro l tr lf y
      unfold wotsSignElems
      apply List.ext_getElem (by simp [(hcEncode_props P y).1])
      intro i hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      have hilt : i < (List.replicate P.wotsLen (zeroNode P.nodeBytes)).length := by
        rw [List.length_replicate]; rw [(hcEncode_props P y).1] at hi1; exact hi1
      rw [List.getElem?_eq_getElem hilt, Option.getD_some, List.getElem_replicate]
      exact hwk0 l i tr lf 0 _
    refine ⟨rfl, rfl, by simp [rec0], rfl, rfl, List.length_replicate, ?_,
      List.length_replicate, List.length_replicate, ?_, List.length_replicate, by simp [rec0, sig], ?_⟩
    · intro t x hx
      simp only [rec0] at hx
      by_cases ht : t < P.k
      · have hlt : t < (List.replicate P.k 0).length := by simp [ht]
        rw [List.getElem?_eq_getElem hlt] at hx
        simp at hx; subst hx; exact Nat.two_pow_pos P.a
      · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx
    · intro t x hx
      simp only [rec0] at hx
      have ht : t < P.k := by
        have := lt_length_of_getElem?_eq_some _ t x hx; simp at this; exact this
      have h1 : t < (List.replicate P.k (zeroNode P.nodeBytes)).length := by simp [ht]
      have h2 : t < (List.replicate P.k (List.replicate P.a (zeroNode P.nodeBytes))).length := by simp [ht]
      exact ⟨by simp [rec0, sig, HF, List.getElem?_eq_getElem h1],
             by simp [rec0, sig, HF, List.getElem?_eq_getElem h2]⟩
    · intro l hl
      have h1 : l < (List.replicate P.d (List.replicate P.wotsLen (zeroNode P.nodeBytes))).length := by
        simp [hl]
      refine ⟨by simp [rec0, sig, H, List.getElem?_map, List.getElem?_range hl], ?_, ?_⟩
      · intro _
        simp only [rec0, sig, H, List.getElem?_eq_getElem h1, List.getElem_replicate, Option.getD_some]
        exact (hwSign l _ _ _).symm
      · intro _
        simp only [rec0, sig, H, List.getElem?_eq_getElem h1, List.getElem_replicate, Option.getD_some]
        exact (hwSign l _ _ _).symm
  have hVer1 : VerifySpec P O 0 0 (H.treeRoot (P.d - 1) 0) ⟨1, []⟩ sig := by
    have hV0 := honestSig_verifies P O 0 0 H HF (fun _ => zeroNode P.nodeBytes) hDpos rec0 hRec0
    exact ⟨hV0.fors_sk_len, hV0.fors_au_len, hV0.fors_path_len, hV0.ht_wots_len, hV0.ht_auth_len,
      hV0.layer_w_len, hV0.layer_a_len, hV0.subset_len, hV0.subset_rng, hV0.root_ok⟩
  refine ⟨O, 0, 0, H, HF, (fun _ => zeroNode P.nodeBytes), [rec0], ⟨1, []⟩, sig,
    List.cons_ne_nil _ _, ?_, hVer1, ?_⟩
  · intro rec hm
    simp only [List.mem_singleton] at hm
    subst hm; exact hRec0
  · intro rec hm
    simp only [List.mem_singleton] at hm
    subst hm
    intro heq
    have hctx := congrArg CtxMsg.ctx heq
    simp [rec0] at hctx

theorem paramsBlincs58_classification_inhabited :
    ∃ (O : Oracles paramsBlincs58.nodeBytes) (pkKey vk : Hash32)
      (H : HonestHt paramsBlincs58 O pkKey) (HF : HonestFors paramsBlincs58 O pkKey)
      (honKeyKJ : Nat → Node paramsBlincs58.nodeBytes)
      (transcript : List (SignRecord paramsBlincs58.nodeBytes))
      (msg : CtxMsg) (sig : Signature paramsBlincs58.nodeBytes),
      transcript ≠ [] ∧
      ValidTranscript paramsBlincs58 O pkKey vk H HF honKeyKJ transcript ∧
      VerifySpec paramsBlincs58 O pkKey vk (H.treeRoot (paramsBlincs58.d - 1) 0) msg sig ∧
      (∀ rec ∈ transcript, rec.msg ≠ msg) :=
  classification_hypotheses_satisfiable paramsBlincs58 (by decide)

theorem paramsBlincs59_classification_inhabited :
    ∃ (O : Oracles paramsBlincs59.nodeBytes) (pkKey vk : Hash32)
      (H : HonestHt paramsBlincs59 O pkKey) (HF : HonestFors paramsBlincs59 O pkKey)
      (honKeyKJ : Nat → Node paramsBlincs59.nodeBytes)
      (transcript : List (SignRecord paramsBlincs59.nodeBytes))
      (msg : CtxMsg) (sig : Signature paramsBlincs59.nodeBytes),
      transcript ≠ [] ∧
      ValidTranscript paramsBlincs59 O pkKey vk H HF honKeyKJ transcript ∧
      VerifySpec paramsBlincs59 O pkKey vk (H.treeRoot (paramsBlincs59.d - 1) 0) msg sig ∧
      (∀ rec ∈ transcript, rec.msg ≠ msg) :=
  classification_hypotheses_satisfiable paramsBlincs59 (by decide)

/-! ## Section 3: Concrete Byte Packers, Semantic Lemma 0, and Proposition 2(1)&(3)

Proves directly on concrete byte lists (`List Nat`, with explicit `< 256` byte-range proofs!) for
BOTH `PID = 0x58` (`nb = 16`) and `PID = 0x59` (`nb = 20`):
  - `packLeBytes_lt_256`, `packLe32_inj`, `packLe64_inj`, `packHdr16_len`, `packHdr16_lt_256`,
    `packHdr16_inj`;
  - `encodeGlobalIdx` & `encodeGlobalIdx_inj`: bridges Section 2's 5-component `(layer, chain/height,
    tree, leaf, pos/idx)` addresses directly into `packHdr16`'s 4 fields `(a, b', i, u)` with zero
    wraparound;
  - Concrete semantic serializers (`InternalCall` + `serializeInternalCall`) for ALL 8 internal
    domains of `0x58` (`01 PRF_PAIR` FORS & WOTS, `02 PRF_KEY`, `05 H_SUBSET`, `06 FORS_LEAF`,
    `07 CHAIN_STEP`, `08 WOTS_OTK_NODE`, `09 NODE` FORS & HT, `0A H_COMMIT_NODE`) and ALL 9
    internal domains of `0x59` (adding `0B KDF_VK`):
      - **`lemma0_internalCall_bytes_lt_256`**: every emitted byte is `< 256`;
      - **`lemma0_58_tweak_injective`** and **`lemma0_59_tweak_injective`**: equal serialized byte
        strings across ALL internal domains force identical constructor and identical valid
        semantic addresses and payloads (including `01` FORS vs. WOTS, `02`, `05` vs. `06`--`0A`,
        `09` FORS vs. HT, and `0B` vs. `06`--`0A`, even when `v = P`);
      - **`lemma0_fors_leaf_idx_inj`** and **`lemma0_fors_parent_idx_tree_sep`**;
  - **Proposition 2(1) & 2(3)**:
      - **`prop2_58_all_internal_single_comp`** and **`prop2_59_all_internal_single_comp`**:
        derive `blake3Comps (serializeInternalCall ...).length = 1` **directly from the actual
        serializer output** for EVERY constructor of `InternalCall`!
      - Concrete serializers for fixed-length multi-block domains `03 KDF_SALT` (`128 B → 2 comps`)
        and `04 KDF_MSG` (`96 B → 2 comps`), plus `blake3Comps` for arbitrary-length `H_SALT` and
        `H_MSG` (all 4 multi-block-capable domains), and exact arithmetic wire/cache/compression
        identities (`exact_counts_58_and_59`). -/

def packLeBytes : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => (n % 256) :: packLeBytes k (n / 256)

theorem packLeBytes_length (k n : Nat) : (packLeBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [packLeBytes, ih]

theorem packLeBytes_lt_256 : ∀ (k n : Nat) (x : Nat), x ∈ packLeBytes k n → x < 256
  | 0, _, _, hx => by simp [packLeBytes] at hx
  | k + 1, n, x, hx => by
      simp only [packLeBytes, List.mem_cons] at hx
      rcases hx with rfl | htail
      · exact Nat.mod_lt n (by decide)
      · exact packLeBytes_lt_256 k (n / 256) x htail

theorem packLeBytes_inj : ∀ (k a b : Nat),
    a < 256 ^ k → b < 256 ^ k → packLeBytes k a = packLeBytes k b → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, heq => by
      simp only [packLeBytes, List.cons.injEq] at heq
      rcases heq with ⟨hmod, hdiv⟩
      have hpow : 256 ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
      have ha' : a / 256 < 256 ^ k := by rw [hpow] at ha; omega
      have hb' : b / 256 < 256 ^ k := by rw [hpow] at hb; omega
      have hq := packLeBytes_inj k (a / 256) (b / 256) ha' hb' hdiv
      omega

def packLe32 (u : Nat) : List Nat := packLeBytes 4 u
def packLe64 (i : Nat) : List Nat := packLeBytes 8 i

theorem packLe32_len (u : Nat) : (packLe32 u).length = 4 := packLeBytes_length 4 u
theorem packLe64_len (i : Nat) : (packLe64 i).length = 8 := packLeBytes_length 8 i

theorem packLe32_inj (u1 u2 : Nat) (h1 : u1 < 2 ^ 32) (h2 : u2 < 2 ^ 32)
    (heq : packLe32 u1 = packLe32 u2) : u1 = u2 :=
  packLeBytes_inj 4 u1 u2 (by omega) (by omega) heq

theorem packLe64_inj (i1 i2 : Nat) (h1 : i1 < 2 ^ 64) (h2 : i2 < 2 ^ 64)
    (heq : packLe64 i1 = packLe64 i2) : i1 = i2 :=
  packLeBytes_inj 8 i1 i2 (by omega) (by omega) heq

theorem list_append_inj_of_length_eq {α : Type} {l1 l2 r1 r2 : List α}
    (hlen : l1.length = l2.length) (heq : l1 ++ r1 = l2 ++ r2) :
    l1 = l2 ∧ r1 = r2 := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => exact ⟨rfl, heq⟩
      | cons _ _ => simp at hlen
  | cons a t1 ih =>
      cases l2 with
      | nil => simp at hlen
      | cons b t2 =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases ih (by simp at hlen; exact hlen) heq.2 with ⟨ht, hr⟩
          exact ⟨by rw [heq.1, ht], hr⟩

/-- Fixed-width 16-byte structured header: `PID || tag || a || b' || le64(i) || le32(u)`. -/
def packHdr16 (pid tag a b' i u : Nat) : List Nat :=
  [pid, tag, a, b'] ++ packLe64 i ++ packLe32 u

theorem packHdr16_len (pid tag a b' i u : Nat) :
    (packHdr16 pid tag a b' i u).length = 16 := by
  simp [packHdr16, packLe64_len, packLe32_len]

theorem packHdr16_lt_256 (pid tag a b' i u : Nat)
    (hp : pid < 256) (ht : tag < 256) (ha : a < 256) (hb : b' < 256) :
    ∀ x ∈ packHdr16 pid tag a b' i u, x < 256 := by
  intro x hx
  simp only [packHdr16, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ((rfl | rfl | rfl | rfl) | hi) | hu
  · exact hp
  · exact ht
  · exact ha
  · exact hb
  · exact packLeBytes_lt_256 8 i x hi
  · exact packLeBytes_lt_256 4 u x hu

/-- **Lemma 0(2):** Exact injectivity of `packHdr16` on valid field ranges (`i < 2^64`, `u < 2^32`). -/
theorem packHdr16_inj (pid1 tag1 a1 b1 i1 u1 pid2 tag2 a2 b2 i2 u2 : Nat)
    (hi1 : i1 < 2 ^ 64) (hi2 : i2 < 2 ^ 64) (hu1 : u1 < 2 ^ 32) (hu2 : u2 < 2 ^ 32)
    (heq : packHdr16 pid1 tag1 a1 b1 i1 u1 = packHdr16 pid2 tag2 a2 b2 i2 u2) :
    pid1 = pid2 ∧ tag1 = tag2 ∧ a1 = a2 ∧ b1 = b2 ∧ i1 = i2 ∧ u1 = u2 := by
  unfold packHdr16 at heq
  have h1 := list_append_inj_of_length_eq (by simp [packLe64_len]) heq
  have h2 := list_append_inj_of_length_eq (by simp) h1.1
  rcases h2 with ⟨h4, hi_eq⟩
  simp only [List.cons.injEq, and_true] at h4
  exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2,
    packLe64_inj i1 i2 hi1 hi2 hi_eq,
    packLe32_inj u1 u2 hu1 hu2 h1.2⟩

/-- Bridges Section 2's `(layer, tree, leaf)` address into `packHdr16`'s single 64-bit key index
    `i = tree * 2^(htHeights layer) + leaf` (zero wraparound on `tree < 2^(42 - ...)`, `leaf < 2^(hL l)`). -/
def encodeGlobalIdx (layer tree leaf : Nat) : Nat :=
  tree * 2 ^ (htHeights layer) + leaf

theorem encodeGlobalIdx_inj (layer tr1 lf1 tr2 lf2 : Nat)
    (hl1 : lf1 < 2 ^ (htHeights layer)) (hl2 : lf2 < 2 ^ (htHeights layer))
    (heq : encodeGlobalIdx layer tr1 lf1 = encodeGlobalIdx layer tr2 lf2) :
    tr1 = tr2 ∧ lf1 = lf2 := by
  unfold encodeGlobalIdx at heq
  have hpos := Nat.two_pow_pos (htHeights layer)
  have ht1 : tr1 = (lf1 + tr1 * 2 ^ (htHeights layer)) / 2 ^ (htHeights layer) := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hl1, Nat.zero_add]
  have ht2 : tr2 = (lf2 + tr2 * 2 ^ (htHeights layer)) / 2 ^ (htHeights layer) := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hl2, Nat.zero_add]
  have htr : tr1 = tr2 := by
    rw [Nat.add_comm (tr1 * _) lf1, Nat.add_comm (tr2 * _) lf2] at heq
    rw [ht1, heq, ← ht2]
  subst htr
  exact ⟨rfl, by omega⟩

theorem encodeGlobalIdx_lt_2_42 (layer tr lf : Nat)
    (hl : layer < 5) (hlf : lf < 2 ^ (htHeights layer))
    (htr : tr < 2 ^ (42 - htHeights layer)) :
    encodeGlobalIdx layer tr lf < 2 ^ 42 := by
  unfold encodeGlobalIdx
  have hbound : htHeights layer ≤ 42 := by
    match layer with
    | 0 | 1 | 2 | 3 | 4 => decide
    | n + 5 => omega
  have hpow : 2 ^ (42 - htHeights layer) * 2 ^ (htHeights layer) = 2 ^ 42 := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hbound]
  have h1 : (tr + 1) * 2 ^ (htHeights layer) ≤ 2 ^ 42 := by
    rw [← hpow]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Concrete serialized single-block message for any `06`--`0A` domain (`hdr16 || payload`). -/
def packTreeCall (pid tag a b' i u : Nat) (payload : List Nat) : List Nat :=
  packHdr16 pid tag a b' i u ++ payload

theorem lemma0_treeCall_inj
    (pid1 tag1 a1 b1 i1 u1 pid2 tag2 a2 b2 i2 u2 : Nat) (p1 p2 : List Nat)
    (hi1 : i1 < 2 ^ 64) (hi2 : i2 < 2 ^ 64) (hu1 : u1 < 2 ^ 32) (hu2 : u2 < 2 ^ 32)
    (heq : packTreeCall pid1 tag1 a1 b1 i1 u1 p1 = packTreeCall pid2 tag2 a2 b2 i2 u2 p2) :
    pid1 = pid2 ∧ tag1 = tag2 ∧ a1 = a2 ∧ b1 = b2 ∧ i1 = i2 ∧ u1 = u2 ∧ p1 = p2 := by
  unfold packTreeCall at heq
  rcases list_append_inj_of_length_eq (by rw [packHdr16_len, packHdr16_len]) heq with ⟨hhdr, hp⟩
  rcases packHdr16_inj pid1 tag1 a1 b1 i1 u1 pid2 tag2 a2 b2 i2 u2 hi1 hi2 hu1 hu2 hhdr
    with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6, hp⟩

/-- **Lemma 0(3):** FORS leaf global index `g = r * 2^12 + x` is injective in `(r, x)` for `x < 2^12`,
    and FORS parent index `u = g / 2^(h + 1)` separates distinct trees `r1 ≠ r2` at every height `h < 12`! -/
theorem lemma0_fors_leaf_idx_inj (r1 x1 r2 x2 : Nat)
    (hx1 : x1 < 4096) (hx2 : x2 < 4096)
    (heq : r1 * 4096 + x1 = r2 * 4096 + x2) : r1 = r2 ∧ x1 = x2 := by
  omega

theorem lemma0_fors_parent_idx_tree_sep (r1 x1 r2 x2 h : Nat)
    (hx1 : x1 < 4096) (hx2 : x2 < 4096) (hh : h < 12)
    (heq : (r1 * 4096 + x1) / (2 ^ (h + 1)) = (r2 * 4096 + x2) / (2 ^ (h + 1))) :
    r1 = r2 := by
  have hdvd : 2 ^ (h + 1) ∣ 4096 := by
    have h4096 : 4096 = 2 ^ 12 := by decide
    rw [h4096]
    exact Nat.pow_dvd_pow 2 (by omega)
  rcases hdvd with ⟨q, hq⟩
  have hpos : 0 < 2 ^ (h + 1) := Nat.two_pow_pos (h + 1)
  have hqpos : 0 < q := by
    cases q with
    | zero => simp at hq
    | succ _ => exact Nat.zero_lt_succ _
  have hdiv1 : (r1 * 4096 + x1) / (2 ^ (h + 1)) = r1 * q + x1 / (2 ^ (h + 1)) := by
    have hr : r1 * 4096 + x1 = x1 + (r1 * q) * 2 ^ (h + 1) := by
      rw [hq, Nat.mul_comm (2 ^ (h + 1)) q, ← Nat.mul_assoc, Nat.add_comm]
    rw [hr, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
  have hdiv2 : (r2 * 4096 + x2) / (2 ^ (h + 1)) = r2 * q + x2 / (2 ^ (h + 1)) := by
    have hr : r2 * 4096 + x2 = x2 + (r2 * q) * 2 ^ (h + 1) := by
      rw [hq, Nat.mul_comm (2 ^ (h + 1)) q, ← Nat.mul_assoc, Nat.add_comm]
    rw [hr, Nat.add_mul_div_right _ _ hpos, Nat.add_comm]
  have hlt1 : x1 / (2 ^ (h + 1)) < q := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm, ← hq]; exact hx1)
  have hlt2 : x2 / (2 ^ (h + 1)) < q := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.mul_comm, ← hq]; exact hx2)
  rw [hdiv1, hdiv2] at heq
  have hr1 : r1 = (x1 / (2 ^ (h + 1)) + r1 * q) / q := by
    rw [Nat.add_mul_div_right _ _ hqpos, Nat.div_eq_of_lt hlt1, Nat.zero_add]
  have hr2 : r2 = (x2 / (2 ^ (h + 1)) + r2 * q) / q := by
    rw [Nat.add_mul_div_right _ _ hqpos, Nat.div_eq_of_lt hlt2, Nat.zero_add]
  rw [Nat.add_comm (r1 * q), Nat.add_comm (r2 * q)] at heq
  rw [hr1, heq, ← hr2]

/-- Concrete `0B KDF_VK` (`0x59` only, 36 B: `59 0B || 0^14 || root`), `05 H_SUBSET` (60/64 B),
    `03 KDF_SALT` (`PID || 03 || 0^30 || v32 || optRand32 || ctx32`, 128 B),
    `04 KDF_MSG` (`PID || 04 || 0^30 || R32 || ctx32`, 96 B), and raw `H_SALT` / `H_MSG` (raw `M`,
    zero prefix tag, matching `BLINCS_SPEC.tex` / `BLINCS144_SPEC.tex` Table 1) packers. -/
def packKdfVk59 (root : List Nat) : List Nat :=
  [0x59, 0x0B] ++ List.replicate 14 0 ++ root

def packHSubset (pid J : Nat) (keyKJ mu : List Nat) : List Nat :=
  [pid, 0x05, 0x00, 0x00] ++ packLe64 J ++ keyKJ ++ mu

def packKdfSalt (pid : Nat) (v32 optRand32 ctx32 : List Nat) : List Nat :=
  [pid, 0x03] ++ List.replicate 30 0 ++ v32 ++ optRand32 ++ ctx32

def packKdfMsg (pid : Nat) (saltR32 ctx32 : List Nat) : List Nat :=
  [pid, 0x04] ++ List.replicate 30 0 ++ saltR32 ++ ctx32

/-- Normative raw-message inputs to `H_SALT(K_salt; M)` and `H_MSG(K_msg; M)`: both carry
    zero serialized prefix tag and hash raw message `M` directly from byte 0. -/
def packHSaltInput (rawMsg : List Nat) : List Nat := rawMsg
def packHMsgInput  (rawMsg : List Nat) : List Nat := rawMsg

/-- Unified semantic internal-domain call type covering ALL 8 single-block internal domains of
    BLINCS (`0x58`: `nb = 16`, without `kdfVk59`) and ALL 9 single-block internal domains of
    BLINCS-144 (`0x59`: `nb = 20`, with `kdfVk59`) — directly carrying Section 2's semantic
    multi-component addresses (`layer, chain/height, tree, leaf, pos/idx`)! -/
inductive InternalCall where
  | prfPairFors (J pairIdx : Nat)
  | prfPairWots (layer tree leaf pairIdx : Nat)
  | prfKey      (J : Nat)
  | hSubset     (J : Nat) (keyKJ mu : List Nat)
  | forsLeaf    (J r x : Nat) (s : List Nat)
  | chainStep   (layer chain tree leaf pos : Nat) (z : List Nat)
  | wotsOtkNode (layer h tree leaf u : Nat) (left right : List Nat)
  | forsNode    (J h parentIdx : Nat) (left right : List Nat)
  | htNode      (layer h tree u : Nat) (left right : List Nat)
  | commitNode  (J h u : Nat) (left right : List Nat)
  | kdfVk59     (root : List Nat)
  deriving DecidableEq

/-- Normative range validity predicate for `InternalCall` under suite `(pid, nb, kFors, wotsLen)`:
    enforces field-range and payload-length invariants (zero wraparound holds under the active suite
    bounds `kFors ≤ 17` and `wotsLen ≤ 44`, discharged by `lemma0_internalCall_inj`). -/
def InternalCall.valid (pid nb kFors wotsLen : Nat) : InternalCall → Prop
  | .prfPairFors J pairIdx => J < 2 ^ 42 ∧ pairIdx < kFors * 2048
  | .prfPairWots layer tr lf pairIdx =>
      layer < 5 ∧ tr < 2 ^ (42 - htHeights layer) ∧ lf < 2 ^ (htHeights layer) ∧ pairIdx < wotsLen / 2
  | .prfKey J => J < 2 ^ 42
  | .hSubset J keyKJ mu =>
      J < 2 ^ 42 ∧ keyKJ.length = nb ∧ mu.length = 32 ∧
      (∀ x ∈ keyKJ, x < 256) ∧ (∀ x ∈ mu, x < 256)
  | .forsLeaf J r x s =>
      J < 2 ^ 42 ∧ r < kFors ∧ x < 4096 ∧ s.length = nb ∧ (∀ b ∈ s, b < 256)
  | .chainStep layer c tr lf pos z =>
      layer < 5 ∧ c < wotsLen ∧ tr < 2 ^ (42 - htHeights layer) ∧ lf < 2 ^ (htHeights layer) ∧
      pos < 15 ∧ z.length = nb ∧ (∀ b ∈ z, b < 256)
  | .wotsOtkNode layer h tr lf u l r =>
      layer < 5 ∧ h < 6 ∧ tr < 2 ^ (42 - htHeights layer) ∧ lf < 2 ^ (htHeights layer) ∧
      u < 22 ∧ l.length = nb ∧ r.length = nb ∧ (∀ b ∈ l, b < 256) ∧ (∀ b ∈ r, b < 256)
  | .forsNode J h u l r =>
      J < 2 ^ 42 ∧ h < 12 ∧ u < kFors * 2048 ∧
      l.length = nb ∧ r.length = nb ∧ (∀ b ∈ l, b < 256) ∧ (∀ b ∈ r, b < 256)
  | .htNode layer h tr u l r =>
      layer < 5 ∧ h < htHeights layer ∧ tr < 2 ^ (42 - htHeights layer) ∧ u < 2 ^ 13 ∧
      l.length = nb ∧ r.length = nb ∧ (∀ b ∈ l, b < 256) ∧ (∀ b ∈ r, b < 256)
  | .commitNode J h u l r =>
      J < 2 ^ 42 ∧ h < 5 ∧ u < 16 ∧
      l.length = nb ∧ r.length = nb ∧ (∀ b ∈ l, b < 256) ∧ (∀ b ∈ r, b < 256)
  | .kdfVk59 root =>
      pid = 0x59 ∧ root.length = nb ∧ (∀ b ∈ root, b < 256)

/-- Concrete normative byte serializer mapping every `InternalCall` into its exact BLAKE3 input. -/
def serializeInternalCall (pid : Nat) : InternalCall → List Nat
  | .prfPairFors J pairIdx             => packHdr16 pid 0x01 0x00 0x00 J pairIdx
  | .prfPairWots layer tr lf pairIdx   => packHdr16 pid 0x01 0x01 layer (encodeGlobalIdx layer tr lf) pairIdx
  | .prfKey J                          => packHdr16 pid 0x02 0x00 0x00 J 0
  | .hSubset J keyKJ mu                => packHSubset pid J keyKJ mu
  | .forsLeaf J r x s                  => packTreeCall pid 0x06 0x00 0x00 J (r * 4096 + x) s
  | .chainStep layer c tr lf pos z     => packTreeCall pid 0x07 layer c (encodeGlobalIdx layer tr lf) pos z
  | .wotsOtkNode layer h tr lf u l r   => packTreeCall pid 0x08 layer h (encodeGlobalIdx layer tr lf) u (l ++ r)
  | .forsNode J h u l r                => packTreeCall pid 0x09 0xFF h J u (l ++ r)
  | .htNode layer h tr u l r           => packTreeCall pid 0x09 layer h tr u (l ++ r)
  | .commitNode J h u l r              => packTreeCall pid 0x0A 0x00 h J u (l ++ r)
  | .kdfVk59 root                      => packKdfVk59 root

/-- Every byte emitted by `serializeInternalCall` on any valid call is strictly `< 256`! -/
theorem lemma0_internalCall_bytes_lt_256 (pid nb kFors wotsLen : Nat)
    (hpid : pid < 256) (hwl : wotsLen < 256) (c : InternalCall)
    (hv : c.valid pid nb kFors wotsLen) :
    ∀ b ∈ serializeInternalCall pid c, b < 256 := by
  cases c with
  | prfPairFors J pairIdx =>
      exact packHdr16_lt_256 pid 0x01 0x00 0x00 J pairIdx hpid (by decide) (by decide) (by decide)
  | prfPairWots layer tr lf pairIdx =>
      rcases hv with ⟨hl, _, _, _⟩
      exact packHdr16_lt_256 pid 0x01 0x01 layer _ pairIdx hpid (by decide) (by decide) (by omega)
  | prfKey J =>
      exact packHdr16_lt_256 pid 0x02 0x00 0x00 J 0 hpid (by decide) (by decide) (by decide)
  | hSubset J keyKJ mu =>
      rcases hv with ⟨_, _, _, hk, hm⟩
      intro b hb
      simp only [serializeInternalCall, packHSubset, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hb
      rcases hb with (((rfl | rfl | rfl | rfl) | hJ) | hkb) | hmb
      · exact hpid
      · decide
      · decide
      · decide
      · exact packLeBytes_lt_256 8 J b hJ
      · exact hk b hkb
      · exact hm b hmb
  | forsLeaf J r x s =>
      rcases hv with ⟨_, _, _, _, hs⟩
      intro b hb
      simp only [serializeInternalCall, packTreeCall, List.mem_append] at hb
      rcases hb with hh | hsb
      · exact packHdr16_lt_256 pid 0x06 0x00 0x00 _ _ hpid (by decide) (by decide) (by decide) b hh
      · exact hs b hsb
  | chainStep layer c tr lf pos z =>
      rcases hv with ⟨hl, hc, _, _, _, _, hz⟩
      intro b hb
      simp only [serializeInternalCall, packTreeCall, List.mem_append] at hb
      rcases hb with hh | hzb
      · exact packHdr16_lt_256 pid 0x07 layer c _ pos hpid (by decide) (by omega) (by omega) b hh
      · exact hz b hzb
  | wotsOtkNode layer h tr lf u l r =>
      rcases hv with ⟨hl, hh, _, _, _, _, _, hlb, hrb⟩
      intro b hb
      simp only [serializeInternalCall, packTreeCall, List.mem_append] at hb
      rcases hb with hhd | (hb1 | hb2)
      · exact packHdr16_lt_256 pid 0x08 layer h _ u hpid (by decide) (by omega) (by omega) b hhd
      · exact hlb b hb1
      · exact hrb b hb2
  | forsNode J h u l r =>
      rcases hv with ⟨_, hh, _, _, _, hlb, hrb⟩
      intro b hb
      simp only [serializeInternalCall, packTreeCall, List.mem_append] at hb
      rcases hb with hhd | (hb1 | hb2)
      · exact packHdr16_lt_256 pid 0x09 0xFF h J u hpid (by decide) (by decide) (by omega) b hhd
      · exact hlb b hb1
      · exact hrb b hb2
  | htNode layer h tr u l r =>
      rcases hv with ⟨hl, hh, _, _, _, _, hlb, hrb⟩
      have hh256 : h < 256 := by
        match layer with
        | 0 | 1 | 2 | 3 | 4 => simp [htHeights] at hh; omega
        | n + 5 => omega
      intro b hb
      simp only [serializeInternalCall, packTreeCall, List.mem_append] at hb
      rcases hb with hhd | (hb1 | hb2)
      · exact packHdr16_lt_256 pid 0x09 layer h tr u hpid (by decide) (by omega) hh256 b hhd
      · exact hlb b hb1
      · exact hrb b hb2
  | commitNode J h u l r =>
      rcases hv with ⟨_, hh, _, _, _, hlb, hrb⟩
      intro b hb
      simp only [serializeInternalCall, packTreeCall, List.mem_append] at hb
      rcases hb with hhd | (hb1 | hb2)
      · exact packHdr16_lt_256 pid 0x0A 0x00 h J u hpid (by decide) (by decide) (by omega) b hhd
      · exact hlb b hb1
      · exact hrb b hb2
  | kdfVk59 root =>
      rcases hv with ⟨_, _, hr⟩
      intro b hb
      simp only [serializeInternalCall, packKdfVk59, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_replicate] at hb
      rcases hb with ((rfl | rfl) | ⟨_, rfl⟩) | hrb
      · decide
      · decide
      · decide
      · exact hr b hrb

/-- **Lemma 0 (Unified Semantic Tweak & Payload Injectivity across ALL internal domains!):**
    For ANY suite `(pid, nb, kFors, wotsLen)` with `kFors ≤ 17`, `wotsLen ≤ 44`, two valid
    `InternalCall`s producing equal serialized byte strings MUST be identically equal!
    This simultaneously proves:
      - pairwise disjointness of ALL domain tags (`01`, `02`, `05`, `06`, `07`, `08`, `09`, `0A`, `0B`),
        including `05 H_SUBSET` vs `06`--`0A` (even when `v = P`) and `0B KDF_VK` vs `06`--`0A`;
      - `01 PRF_PAIR` FORS (`a = 0x00`) vs WOTS (`a = 0x01`) disjointness and injectivity;
      - `09 NODE` FORS (`a = 0xFF`) vs HT (`a = layer < 5`) disjointness and injectivity;
      - injectivity of `(tree, leaf) ↦ encodeGlobalIdx layer tree leaf` for `01 WOTS`, `07`, `08`;
      - injectivity of `(r, x) ↦ r * 4096 + x` for `06 FORS_LEAF`;
      - zero wraparound across all 64-bit / 32-bit / 8-bit fields! -/
theorem lemma0_internalCall_inj (pid nb kFors wotsLen : Nat)
    (hkF : kFors ≤ 17) (hwL : wotsLen ≤ 44)
    (c1 c2 : InternalCall)
    (hv1 : c1.valid pid nb kFors wotsLen) (hv2 : c2.valid pid nb kFors wotsLen)
    (heq : serializeInternalCall pid c1 = serializeInternalCall pid c2) : c1 = c2 := by
  have htag := congrArg (fun l => l[1]?) heq
  cases c1 <;> cases c2 <;>
    (try (simp [serializeInternalCall, packTreeCall, packHdr16, packHSubset, packKdfVk59] at htag))
  · -- prfPairFors / prfPairFors
    rcases hv1 with ⟨hJ1, hp1⟩; rcases hv2 with ⟨hJ2, hp2⟩
    have h := packHdr16_inj _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) heq
    rw [h.2.2.2.2.1, h.2.2.2.2.2]
  · -- prfPairFors / prfPairWots (byte 2 differs: 0x00 vs 0x01!)
    have h2 := congrArg (fun l => l[2]?) heq
    simp [serializeInternalCall, packHdr16] at h2
  · -- prfPairWots / prfPairFors
    have h2 := congrArg (fun l => l[2]?) heq
    simp [serializeInternalCall, packHdr16] at h2
  · -- prfPairWots / prfPairWots
    rcases hv1 with ⟨hl1, htr1, hlf1, hp1⟩; rcases hv2 with ⟨hl2, htr2, hlf2, hp2⟩
    have hi1 : encodeGlobalIdx _ _ _ < 2 ^ 64 :=
      Nat.lt_trans (encodeGlobalIdx_lt_2_42 _ _ _ hl1 hlf1 htr1) (by decide)
    have hi2 : encodeGlobalIdx _ _ _ < 2 ^ 64 :=
      Nat.lt_trans (encodeGlobalIdx_lt_2_42 _ _ _ hl2 hlf2 htr2) (by decide)
    have h := packHdr16_inj _ _ _ _ _ _ _ _ _ _ _ _ hi1 hi2 (by omega) (by omega) heq
    rcases h with ⟨_, _, _, hlay, hidx, hp⟩
    subst hlay
    rcases encodeGlobalIdx_inj _ _ _ _ _ hlf1 hlf2 hidx with ⟨htr, hlf⟩
    rw [htr, hlf, hp]
  · -- prfKey / prfKey
    simp only [InternalCall.valid] at hv1 hv2
    have h := packHdr16_inj _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by decide) (by decide) heq
    rw [h.2.2.2.2.1]
  · -- hSubset / hSubset
    rcases hv1 with ⟨hJ1, hk1, hm1, _, _⟩; rcases hv2 with ⟨hJ2, hk2, hm2, _, _⟩
    unfold serializeInternalCall packHSubset at heq
    have h1 := list_append_inj_of_length_eq (by simp [packLe64_len, hk1, hk2]) heq
    have h2 := list_append_inj_of_length_eq (by simp [packLe64_len]) h1.1
    have h3 := list_append_inj_of_length_eq (by simp) h2.1
    have hJ := packLe64_inj _ _ (by omega) (by omega) h3.2
    rw [hJ, h2.2, h1.2]
  · -- forsLeaf / forsLeaf
    rcases hv1 with ⟨hJ1, hr1, hx1, _, _⟩; rcases hv2 with ⟨hJ2, hr2, hx2, _, _⟩
    have h := lemma0_treeCall_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) heq
    rcases h with ⟨_, _, _, _, hJ, hg, hs⟩
    rcases lemma0_fors_leaf_idx_inj _ _ _ _ hx1 hx2 hg with ⟨hr, hx⟩
    rw [hJ, hr, hx, hs]
  · -- chainStep / chainStep
    rcases hv1 with ⟨hl1, hc1, htr1, hlf1, hp1, _, _⟩
    rcases hv2 with ⟨hl2, hc2, htr2, hlf2, hp2, _, _⟩
    have hi1 : encodeGlobalIdx _ _ _ < 2 ^ 64 :=
      Nat.lt_trans (encodeGlobalIdx_lt_2_42 _ _ _ hl1 hlf1 htr1) (by decide)
    have hi2 : encodeGlobalIdx _ _ _ < 2 ^ 64 :=
      Nat.lt_trans (encodeGlobalIdx_lt_2_42 _ _ _ hl2 hlf2 htr2) (by decide)
    have h := lemma0_treeCall_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi1 hi2 (by omega) (by omega) heq
    rcases h with ⟨_, _, hlay, hc, hidx, hpos, hz⟩
    subst hlay
    rcases encodeGlobalIdx_inj _ _ _ _ _ hlf1 hlf2 hidx with ⟨htr, hlf⟩
    rw [hc, htr, hlf, hpos, hz]
  · -- wotsOtkNode / wotsOtkNode
    rcases hv1 with ⟨hl1, hh1, htr1, hlf1, hu1, hlen1, _, _, _⟩
    rcases hv2 with ⟨hl2, hh2, htr2, hlf2, hu2, hlen2, _, _, _⟩
    have hi1 : encodeGlobalIdx _ _ _ < 2 ^ 64 :=
      Nat.lt_trans (encodeGlobalIdx_lt_2_42 _ _ _ hl1 hlf1 htr1) (by decide)
    have hi2 : encodeGlobalIdx _ _ _ < 2 ^ 64 :=
      Nat.lt_trans (encodeGlobalIdx_lt_2_42 _ _ _ hl2 hlf2 htr2) (by decide)
    have h := lemma0_treeCall_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi1 hi2 (by omega) (by omega) heq
    rcases h with ⟨_, _, hlay, hh, hidx, hu, hlr⟩
    subst hlay
    rcases encodeGlobalIdx_inj _ _ _ _ _ hlf1 hlf2 hidx with ⟨htr, hlf⟩
    rcases list_append_inj_of_length_eq (by omega) hlr with ⟨hl, hr⟩
    rw [hh, htr, hlf, hu, hl, hr]
  · -- forsNode / forsNode
    rcases hv1 with ⟨hJ1, hh1, hu1, hlen1, _, _, _⟩
    rcases hv2 with ⟨hJ2, hh2, hu2, hlen2, _, _, _⟩
    have h := lemma0_treeCall_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) heq
    rcases h with ⟨_, _, _, hh, hJ, hu, hlr⟩
    rcases list_append_inj_of_length_eq (by omega) hlr with ⟨hl, hr⟩
    rw [hJ, hh, hu, hl, hr]
  · -- forsNode / htNode (byte 2 differs: 0xFF vs layer < 5!)
    rcases hv2 with ⟨hl2, _, _, _, _, _, _, _⟩
    have h2 := congrArg (fun l => l[2]?) heq
    simp [serializeInternalCall, packTreeCall, packHdr16] at h2
    omega
  · -- htNode / forsNode
    rcases hv1 with ⟨hl1, _, _, _, _, _, _, _⟩
    have h2 := congrArg (fun l => l[2]?) heq
    simp [serializeInternalCall, packTreeCall, packHdr16] at h2
    omega
  · -- htNode / htNode
    rcases hv1 with ⟨hl1, hh1, htr1, hu1, hlen1, _, _, _⟩
    rcases hv2 with ⟨hl2, hh2, htr2, hu2, hlen2, _, _, _⟩
    have htr1_64 : _ < 2 ^ 64 := Nat.lt_trans htr1 (Nat.pow_lt_pow_right (by decide) (by omega))
    have htr2_64 : _ < 2 ^ 64 := Nat.lt_trans htr2 (Nat.pow_lt_pow_right (by decide) (by omega))
    have h := lemma0_treeCall_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _ htr1_64 htr2_64 (by omega) (by omega) heq
    rcases h with ⟨_, _, hlay, hh, htr, hu, hlr⟩
    rcases list_append_inj_of_length_eq (by omega) hlr with ⟨hl, hr⟩
    rw [hlay, hh, htr, hu, hl, hr]
  · -- commitNode / commitNode
    rcases hv1 with ⟨hJ1, hh1, hu1, hlen1, _, _, _⟩
    rcases hv2 with ⟨hJ2, hh2, hu2, hlen2, _, _, _⟩
    have h := lemma0_treeCall_inj _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by omega) (by omega) (by omega) (by omega) heq
    rcases h with ⟨_, _, _, hh, hJ, hu, hlr⟩
    rcases list_append_inj_of_length_eq (by omega) hlr with ⟨hl, hr⟩
    rw [hJ, hh, hu, hl, hr]
  · -- kdfVk59 / kdfVk59
    unfold serializeInternalCall packKdfVk59 at heq
    rw [(list_append_inj_of_length_eq (by simp) heq).2]

/-- **Lemma 0 specialized to BLINCS (`PID = 0x58`, 16 B nodes, 15 FORS trees, 36 WOTS chains):**
    Exact byte-level injectivity & domain separation across all 8 internal domains! -/
theorem lemma0_58_tweak_injective (c1 c2 : InternalCall)
    (hv1 : c1.valid 0x58 16 15 36) (hv2 : c2.valid 0x58 16 15 36)
    (heq : serializeInternalCall 0x58 c1 = serializeInternalCall 0x58 c2) : c1 = c2 :=
  lemma0_internalCall_inj 0x58 16 15 36 (by decide) (by decide) c1 c2 hv1 hv2 heq

/-- **Lemma 0 specialized to BLINCS-144 (`PID = 0x59`, 20 B nodes, 17 FORS trees, 44 WOTS chains):**
    Exact byte-level injectivity & domain separation across all 9 internal domains (including `0B`)! -/
theorem lemma0_59_tweak_injective (c1 c2 : InternalCall)
    (hv1 : c1.valid 0x59 20 17 44) (hv2 : c2.valid 0x59 20 17 44)
    (heq : serializeInternalCall 0x59 c1 = serializeInternalCall 0x59 c2) : c1 = c2 :=
  lemma0_internalCall_inj 0x59 20 17 44 (by decide) (by decide) c1 c2 hv1 hv2 heq

/-- Exact BLAKE3 compression counter `c(m)` for ordinary hashing through the first output block. -/
def blake3Comps (m : Nat) : Nat :=
  if m = 0 then 1
  else ((m + 63) / 64) + ((m + 1023) / 1024) - 1

/-- **Proposition 2(1) core identity:** Every input of byte length `m ≤ 64` executes **strictly one**
    64-byte BLAKE3 compression call with zero multi-block chaining! -/
theorem blake3Comps_single_block (m : Nat) (hm : m ≤ 64) : blake3Comps m = 1 := by
  unfold blake3Comps
  by_cases h0 : m = 0
  · simp [h0]
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (h0 h))]
    have h1 : (m + 63) / 64 = 1 := by omega
    have h2 : (m + 1023) / 1024 = 1 := by omega
    omega

/-- **Proposition 2(1) derived directly from `serializeInternalCall`:**
    For EVERY valid `InternalCall` under BLINCS (`0x58`, `nb = 16`, all 8 internal domains) or
    BLINCS-144 (`0x59`, `nb = 20`, all 9 internal domains), the serialized byte string has
    length `≤ 64` and executes **strictly 1 BLAKE3 compression call**! -/
theorem prop2_all_internal_single_comp (pid nb kFors wotsLen : Nat) (hnb : nb ≤ 20)
    (c : InternalCall) (hv : c.valid pid nb kFors wotsLen) :
    (serializeInternalCall pid c).length ≤ 64 ∧
    blake3Comps (serializeInternalCall pid c).length = 1 := by
  have hlen : (serializeInternalCall pid c).length ≤ 64 := by
    cases c with
    | prfPairFors _ _ => simp [serializeInternalCall, packHdr16_len]
    | prfPairWots _ _ _ _ => simp [serializeInternalCall, packHdr16_len]
    | prfKey _ => simp [serializeInternalCall, packHdr16_len]
    | hSubset _ keyKJ mu =>
        rcases hv with ⟨_, hk, hm, _, _⟩
        simp [serializeInternalCall, packHSubset, packLe64_len, hk, hm]; omega
    | forsLeaf _ _ _ s =>
        rcases hv with ⟨_, _, _, hs, _⟩
        simp [serializeInternalCall, packTreeCall, packHdr16_len, hs]; omega
    | chainStep _ _ _ _ _ z =>
        rcases hv with ⟨_, _, _, _, _, hz, _⟩
        simp [serializeInternalCall, packTreeCall, packHdr16_len, hz]; omega
    | wotsOtkNode _ _ _ _ _ l r =>
        rcases hv with ⟨_, _, _, _, _, hl, hr, _, _⟩
        simp [serializeInternalCall, packTreeCall, packHdr16_len, hl, hr]; omega
    | forsNode _ _ _ l r =>
        rcases hv with ⟨_, _, _, hl, hr, _, _⟩
        simp [serializeInternalCall, packTreeCall, packHdr16_len, hl, hr]; omega
    | htNode _ _ _ _ l r =>
        rcases hv with ⟨_, _, _, _, hl, hr, _, _⟩
        simp [serializeInternalCall, packTreeCall, packHdr16_len, hl, hr]; omega
    | commitNode _ _ _ l r =>
        rcases hv with ⟨_, _, _, hl, hr, _, _⟩
        simp [serializeInternalCall, packTreeCall, packHdr16_len, hl, hr]; omega
    | kdfVk59 root =>
        rcases hv with ⟨_, hr, _⟩
        simp [serializeInternalCall, packKdfVk59, hr]; omega
  exact ⟨hlen, blake3Comps_single_block _ hlen⟩

theorem prop2_58_all_internal_single_comp (c : InternalCall) (hv : c.valid 0x58 16 15 36) :
    blake3Comps (serializeInternalCall 0x58 c).length = 1 :=
  (prop2_all_internal_single_comp 0x58 16 15 36 (by decide) c hv).2

theorem prop2_59_all_internal_single_comp (c : InternalCall) (hv : c.valid 0x59 20 17 44) :
    blake3Comps (serializeInternalCall 0x59 c).length = 1 :=
  (prop2_all_internal_single_comp 0x59 20 17 44 (by decide) c hv).2

/-- **Concrete Section 2 ↔ Section 3 Verifier-to-Bytes Bridge (`mkByteBackedOracles`):**
    Instantiates Section 2's `Oracles P.nodeBytes` directly on top of `serializeInternalCall pid`,
    a concrete byte-faithful little-endian prefix decoder `unpackNode` (`packNode (unpackNode out) =
    out.take P.nodeBytes` on valid hash outputs!), fixed 32-byte digest encoding `packLeBytes 32`,
    and an abstract keyed hash `keyedHash : Hash32 → List Nat → List Nat`.
    Proves directly on `O := mkByteBackedOracles ...` that every concrete Section 2 merge event
    (`forsLeaf`, `ChainMerge`, `ClimbMerge`, `FoldTreeMerge` on `08 WOTS_OTK_NODE` and
    `0A H_COMMIT_NODE`) extracts TWO PROVABLY DISTINCT `≤ 64`-byte (`blake3Comps = 1`) serialized
    inputs whose first `P.nodeBytes` output bytes (`16 B` / `20 B`) collide identically! -/
def packNode {nb : Nat} (x : Node nb) : List Nat := packLeBytes nb x.val

theorem packNode_len {nb : Nat} (x : Node nb) : (packNode x).length = nb :=
  packLeBytes_length nb x.val

theorem packNode_lt_256 {nb : Nat} (x : Node nb) : ∀ b ∈ packNode x, b < 256 :=
  packLeBytes_lt_256 nb x.val

theorem packNode_inj {nb : Nat} (x y : Node nb) (h : packNode x = packNode y) : x = y := by
  apply Fin.ext
  have hpow : 2 ^ (8 * nb) = 256 ^ nb := by
    have h256 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h256, ← Nat.pow_mul]
  exact packLeBytes_inj nb x.val y.val (by rw [← hpow]; exact x.isLt) (by rw [← hpow]; exact y.isLt) h

/-- Concrete little-endian `k`-byte prefix decoder (NO unconstrained `unpackNode` parameter!). -/
def unpackLeBytes : Nat → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | k + 1, b :: rest => (b % 256) + 256 * unpackLeBytes k rest

theorem unpackLeBytes_lt : ∀ (k : Nat) (bs : List Nat), unpackLeBytes k bs < 256 ^ k
  | 0, _ => by simp [unpackLeBytes]
  | k + 1, [] => by
      simp only [unpackLeBytes]
      exact Nat.pow_pos (by decide)
  | k + 1, b :: rest => by
      simp only [unpackLeBytes]
      have ih := unpackLeBytes_lt k rest
      have hmod : b % 256 < 256 := Nat.mod_lt b (by decide)
      have hpow : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]; omega

theorem packLeBytes_unpackLeBytes : ∀ (k : Nat) (bs : List Nat),
    k ≤ bs.length → (∀ b ∈ bs.take k, b < 256) →
    packLeBytes k (unpackLeBytes k bs) = bs.take k
  | 0, _, _, _ => rfl
  | k + 1, [], hlen, _ => by simp at hlen
  | k + 1, b :: rest, hlen, hlt => by
      simp only [unpackLeBytes, packLeBytes, List.take_succ_cons]
      have hb : b < 256 := hlt b (by simp)
      have hmod_b : b % 256 = b := Nat.mod_eq_of_lt hb
      have hmod : (b % 256 + 256 * unpackLeBytes k rest) % 256 = b := by
        rw [hmod_b, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
      have hdiv : (b % 256 + 256 * unpackLeBytes k rest) / 256 = unpackLeBytes k rest := by
        rw [hmod_b, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]
      have htail : ∀ x ∈ rest.take k, x < 256 := fun x hx => hlt x (by simp [hx])
      rw [hmod, hdiv, packLeBytes_unpackLeBytes k rest (by simp at hlen; omega) htail]

/-- Concrete faithful `Node nb` prefix decoder extracting the exact first `nb` bytes in little-endian. -/
def unpackNode (nb : Nat) (bs : List Nat) : Node nb :=
  ⟨unpackLeBytes nb bs, by
    have hpow : 2 ^ (8 * nb) = 256 ^ nb := by
      have h256 : (256 : Nat) = 2 ^ 8 := by decide
      rw [h256, ← Nat.pow_mul]
    rw [hpow]; exact unpackLeBytes_lt nb bs⟩

theorem packNode_unpackNode (nb : Nat) (bs : List Nat)
    (hlen : nb ≤ bs.length) (hlt : ∀ b ∈ bs.take nb, b < 256) :
    packNode (unpackNode nb bs) = bs.take nb :=
  packLeBytes_unpackLeBytes nb bs hlen hlt

/-- **Exact Truncated-Output Equivalence:** On any two byte-valid hash outputs of length `≥ nb`,
    equal decoded `Node nb` values are **logically equivalent** to byte-for-byte equality of their
    first `nb` output bytes (`out1.take nb = out2.take nb`)! -/
theorem unpackNode_eq_iff_take_eq (nb : Nat) (out1 out2 : List Nat)
    (hl1 : nb ≤ out1.length) (hb1 : ∀ b ∈ out1.take nb, b < 256)
    (hl2 : nb ≤ out2.length) (hb2 : ∀ b ∈ out2.take nb, b < 256) :
    unpackNode nb out1 = unpackNode nb out2 ↔ out1.take nb = out2.take nb := by
  constructor
  · intro heq
    rw [← packNode_unpackNode nb out1 hl1 hb1, ← packNode_unpackNode nb out2 hl2 hb2, heq]
  · intro htake
    apply packNode_inj
    rw [packNode_unpackNode nb out1 hl1 hb1, packNode_unpackNode nb out2 hl2 hb2, htake]

/-- Concrete byte-backed `Oracles P.nodeBytes` wired directly to `serializeInternalCall pid`,
    concrete `unpackNode P.nodeBytes`, and fixed 32-byte `packLeBytes 32` digest encoding! -/
def mkByteBackedOracles (P : Params) (pid : Nat)
    (keyedHash : Hash32 → List Nat → List Nat)
    (hMsgFn : Hash32 → Salt32 → CtxMsg → Hash32)
    (parseSubset : List Nat → List Nat) : Oracles P.nodeBytes where
  hMsg        := hMsgFn
  hSubset     := fun vk J keyKJ mu =>
      parseSubset (keyedHash vk (serializeInternalCall pid (.hSubset J (packNode keyKJ) (packLeBytes 32 mu))))
  forsLeaf    := fun pkKey J g s =>
      unpackNode P.nodeBytes (keyedHash pkKey (serializeInternalCall pid (.forsLeaf J (g / 4096) (g % 4096) (packNode s))))
  chainStep   := fun pkKey l c tr lf pos z =>
      unpackNode P.nodeBytes (keyedHash pkKey (serializeInternalCall pid (.chainStep l c tr lf pos (packNode z))))
  wotsOtkNode := fun pkKey l h tr lf u a b =>
      unpackNode P.nodeBytes (keyedHash pkKey (serializeInternalCall pid (.wotsOtkNode l h tr lf u (packNode a) (packNode b))))
  merkleNode  := fun pkKey l h tr u a b =>
      if l = forsLayerTag then
        unpackNode P.nodeBytes (keyedHash pkKey (serializeInternalCall pid (.forsNode tr h u (packNode a) (packNode b))))
      else
        unpackNode P.nodeBytes (keyedHash pkKey (serializeInternalCall pid (.htNode l h tr u (packNode a) (packNode b))))
  hCommitNode := fun pkKey h J u a b =>
      unpackNode P.nodeBytes (keyedHash pkKey (serializeInternalCall pid (.commitNode J h u (packNode a) (packNode b))))

/-- Byte-validity contract on `keyedHash`: every call returns a byte list of length `≥ nb`
    whose first `nb` bytes are `< 256` (e.g., standard 32-byte BLAKE3 output). -/
def HashOutputValid (nb : Nat) (keyedHash : Hash32 → List Nat → List Nat) : Prop :=
  ∀ k m, nb ≤ (keyedHash k m).length ∧ ∀ b ∈ (keyedHash k m).take nb, b < 256

/-- Digest-width contract on `hMsgFn`: every 32-byte BLAKE3 message digest is a 256-bit
    natural (`< 2^256`), matching the 32-byte little-endian `packLeBytes 32` wire input
    of `05 H_SUBSET`. -/
def HMsgRangeValid (hMsgFn : Hash32 → Salt32 → CtxMsg → Hash32) : Prop :=
  ∀ vk salt msg, hMsgFn vk salt msg < 2 ^ 256

/-- Helper: extracts a concrete distinct-input, single-block, `nb`-byte output-prefix collision
    on `keyedHash pkKey` from any two distinct valid `InternalCall` values with equal `unpackNode` outputs. -/
theorem byteBacked_collision_of_calls (P : Params) (pid : Nat)
    (keyedHash : Hash32 → List Nat → List Nat)
    (hOut : HashOutputValid P.nodeBytes keyedHash)
    (pkKey : Hash32) (hnb : P.nodeBytes ≤ 20) (hkF : P.k ≤ 17) (hwL : P.wotsLen ≤ 44)
    (c1 c2 : InternalCall)
    (hv1 : c1.valid pid P.nodeBytes P.k P.wotsLen) (hv2 : c2.valid pid P.nodeBytes P.k P.wotsLen)
    (hne : c1 ≠ c2)
    (hcoll : unpackNode P.nodeBytes (keyedHash pkKey (serializeInternalCall pid c1)) =
             unpackNode P.nodeBytes (keyedHash pkKey (serializeInternalCall pid c2))) :
    ∃ m1 m2 : List Nat,
      m1 ≠ m2 ∧ blake3Comps m1.length = 1 ∧ blake3Comps m2.length = 1 ∧
      (keyedHash pkKey m1).take P.nodeBytes = (keyedHash pkKey m2).take P.nodeBytes := by
  let m1 := serializeInternalCall pid c1
  let m2 := serializeInternalCall pid c2
  rcases hOut pkKey m1 with ⟨hl1, hb1⟩
  rcases hOut pkKey m2 with ⟨hl2, hb2⟩
  refine ⟨m1, m2,
    fun heq => hne (lemma0_internalCall_inj pid P.nodeBytes P.k P.wotsLen hkF hwL c1 c2 hv1 hv2 heq),
    (prop2_all_internal_single_comp pid P.nodeBytes P.k P.wotsLen hnb c1 hv1).2,
    (prop2_all_internal_single_comp pid P.nodeBytes P.k P.wotsLen hnb c2 hv2).2,
    (unpackNode_eq_iff_take_eq P.nodeBytes _ _ hl1 hb1 hl2 hb2).mp hcoll⟩

/-- **Bridge 1 (`06 FORS_LEAF`):** Under `O := mkByteBackedOracles ...`, any FORS-leaf merge
    (`s1 ≠ s2`, equal leaf output at valid `(J, r, x)`) yields TWO DISTINCT `≤ 64`-byte
    (`blake3Comps = 1`) serialized inputs with equal `P.nodeBytes`-byte `keyedHash` output prefixes! -/
theorem byteBacked_forsLeaf_merge (P : Params) (pid : Nat)
    (keyedHash : Hash32 → List Nat → List Nat)
    (hMsgFn : Hash32 → Salt32 → CtxMsg → Hash32) (parseSubset : List Nat → List Nat)
    (hOut : HashOutputValid P.nodeBytes keyedHash)
    (hnb : P.nodeBytes ≤ 20) (hkF : P.k ≤ 17) (hwL : P.wotsLen ≤ 44)
    (pkKey J r x : Nat) (s1 s2 : Node P.nodeBytes)
    (hJ : J < 2 ^ 42) (hr : r < P.k) (hx : x < 4096) (hne : s1 ≠ s2)
    (hEq : (mkByteBackedOracles P pid keyedHash hMsgFn parseSubset).forsLeaf pkKey J (r * 4096 + x) s1 =
           (mkByteBackedOracles P pid keyedHash hMsgFn parseSubset).forsLeaf pkKey J (r * 4096 + x) s2) :
    ∃ m1 m2 : List Nat,
      m1 ≠ m2 ∧ blake3Comps m1.length = 1 ∧ blake3Comps m2.length = 1 ∧
      (keyedHash pkKey m1).take P.nodeBytes = (keyedHash pkKey m2).take P.nodeBytes := by
  have hdiv : (r * 4096 + x) / 4096 = r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hx, Nat.zero_add]
  have hmod : (r * 4096 + x) % 4096 = x := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  simp only [mkByteBackedOracles, hdiv, hmod] at hEq
  exact byteBacked_collision_of_calls P pid keyedHash hOut pkKey hnb hkF hwL
    (.forsLeaf J r x (packNode s1)) (.forsLeaf J r x (packNode s2))
    ⟨hJ, hr, hx, packNode_len s1, packNode_lt_256 s1⟩
    ⟨hJ, hr, hx, packNode_len s2, packNode_lt_256 s2⟩
    (fun h => hne (packNode_inj s1 s2 (by injection h))) hEq

/-- **Bridge 2 (`07 CHAIN_STEP`):** Under `O := mkByteBackedOracles ...`, any Section 2 `ChainMerge`
    witness at a valid WOTS address `(layer, chain, tr, lf)` with `pos + steps ≤ 15` yields TWO
    DISTINCT `≤ 64`-byte (`blake3Comps = 1`) serialized inputs with equal `P.nodeBytes`-byte output prefixes! -/
theorem byteBacked_chainStep_merge (P : Params) (pid : Nat)
    (keyedHash : Hash32 → List Nat → List Nat)
    (hMsgFn : Hash32 → Salt32 → CtxMsg → Hash32) (parseSubset : List Nat → List Nat)
    (hOut : HashOutputValid P.nodeBytes keyedHash)
    (hnb : P.nodeBytes ≤ 20) (hkF : P.k ≤ 17) (hwL : P.wotsLen ≤ 44)
    (pkKey l c tr lf : Nat)
    (hl : l < 5) (hc : c < P.wotsLen) (htr : tr < 2 ^ (42 - htHeights l)) (hlf : lf < 2 ^ htHeights l) :
    ∀ (pos steps : Nat) (x y : Node P.nodeBytes),
      pos + steps ≤ 15 →
      ChainMerge (mkByteBackedOracles P pid keyedHash hMsgFn parseSubset) pkKey l c tr lf pos steps x y →
      ∃ m1 m2 : List Nat,
        m1 ≠ m2 ∧ blake3Comps m1.length = 1 ∧ blake3Comps m2.length = 1 ∧
        (keyedHash pkKey m1).take P.nodeBytes = (keyedHash pkKey m2).take P.nodeBytes
  | _, 0, _, _, _, h => False.elim h
  | pos, steps + 1, x, y, hpos, h => by
      unfold ChainMerge at h
      rcases h with ⟨hne, hEq⟩ | hRec
      · simp only [mkByteBackedOracles] at hEq
        exact byteBacked_collision_of_calls P pid keyedHash hOut pkKey hnb hkF hwL
          (.chainStep l c tr lf pos (packNode x)) (.chainStep l c tr lf pos (packNode y))
          ⟨hl, hc, htr, hlf, by omega, packNode_len x, packNode_lt_256 x⟩
          ⟨hl, hc, htr, hlf, by omega, packNode_len y, packNode_lt_256 y⟩
          (fun he => hne (packNode_inj x y (by injection he))) hEq
      · exact byteBacked_chainStep_merge P pid keyedHash hMsgFn parseSubset hOut hnb hkF hwL
          pkKey l c tr lf hl hc htr hlf (pos + 1) steps _ _ (by omega) hRec

/-- **Bridge 3 (`09 NODE` FORS & HT):** Under `O := mkByteBackedOracles ...`, any Section 2
    `ClimbMerge` witness at a valid FORS (`l = forsLayerTag`) or HT (`l < 5`) tree yields TWO
    DISTINCT `≤ 64`-byte (`blake3Comps = 1`) serialized inputs with equal `P.nodeBytes`-byte output prefixes! -/
theorem byteBacked_merkle_climbMerge (P : Params) (pid : Nat)
    (keyedHash : Hash32 → List Nat → List Nat)
    (hMsgFn : Hash32 → Salt32 → CtxMsg → Hash32) (parseSubset : List Nat → List Nat)
    (hOut : HashOutputValid P.nodeBytes keyedHash)
    (hnb : P.nodeBytes ≤ 20) (hkF : P.k ≤ 17) (hwL : P.wotsLen ≤ 44)
    (pkKey l tr : Nat) :
    ∀ (h idx : Nat) (c1 c2 : Node P.nodeBytes) (p1 p2 : List (Node P.nodeBytes)),
      ((l = forsLayerTag ∧ tr < 2 ^ 42 ∧ h + p1.length ≤ 12 ∧ idx / 2 < P.k * 2048) ∨
       (l < 5 ∧ tr < 2 ^ (42 - htHeights l) ∧ h + p1.length ≤ htHeights l ∧ idx / 2 < 2 ^ 13)) →
      ClimbMerge (mkByteBackedOracles P pid keyedHash hMsgFn parseSubset) pkKey l tr h idx c1 p1 c2 p2 →
      ∃ m1 m2 : List Nat,
        m1 ≠ m2 ∧ blake3Comps m1.length = 1 ∧ blake3Comps m2.length = 1 ∧
        (keyedHash pkKey m1).take P.nodeBytes = (keyedHash pkKey m2).take P.nodeBytes
  | _, _, _, _, [], p2, _, h => by cases p2 <;> exact False.elim h
  | _, _, _, _, _ :: _, [], _, h => False.elim h
  | h, idx, c1, c2, s1 :: r1, s2 :: r2, hRng, hCM => by
      unfold ClimbMerge at hCM
      rcases hCM with ⟨hne, hStep⟩ | hRec
      · unfold merkleStep at hStep
        let L1 := if idx % 2 = 0 then c1 else s1
        let R1 := if idx % 2 = 0 then s1 else c1
        let L2 := if idx % 2 = 0 then c2 else s2
        let R2 := if idx % 2 = 0 then s2 else c2
        have hPairNe : L1 ≠ L2 ∨ R1 ≠ R2 := by
          by_cases hm : idx % 2 = 0
          · simp only [L1, R1, L2, R2, ite_eq_left_iff.mpr (fun hn => False.elim (hn hm))]
            exact hne
          · simp only [L1, R1, L2, R2, ite_eq_right_iff.mpr (fun h0 => False.elim (hm h0))]
            exact hne.symm
        have hNodeEq :
            (mkByteBackedOracles P pid keyedHash hMsgFn parseSubset).merkleNode pkKey l h tr (idx / 2) L1 R1 =
            (mkByteBackedOracles P pid keyedHash hMsgFn parseSubset).merkleNode pkKey l h tr (idx / 2) L2 R2 := by
          by_cases hm : idx % 2 = 0
          · simpa only [L1, R1, L2, R2, ite_eq_left_iff.mpr (fun hn => False.elim (hn hm))] using hStep
          · simpa only [L1, R1, L2, R2, ite_eq_right_iff.mpr (fun h0 => False.elim (hm h0))] using hStep
        rcases hRng with ⟨hlF, htr, hh, hu⟩ | ⟨hlH, htr, hh, hu⟩
        · simp only [mkByteBackedOracles, hlF, ite_true] at hNodeEq
          simp only [List.length_cons] at hh
          exact byteBacked_collision_of_calls P pid keyedHash hOut pkKey hnb hkF hwL
            (.forsNode tr h (idx / 2) (packNode L1) (packNode R1))
            (.forsNode tr h (idx / 2) (packNode L2) (packNode R2))
            ⟨htr, by omega, hu, packNode_len L1, packNode_len R1, packNode_lt_256 L1, packNode_lt_256 R1⟩
            ⟨htr, by omega, hu, packNode_len L2, packNode_len R2, packNode_lt_256 L2, packNode_lt_256 R2⟩
            (fun he => by
              injection he with _ _ _ hL hR
              rcases hPairNe with h1 | h2
              · exact h1 (packNode_inj L1 L2 hL)
              · exact h2 (packNode_inj R1 R2 hR)) hNodeEq
        · have hneF : l ≠ forsLayerTag := by unfold forsLayerTag; omega
          simp only [mkByteBackedOracles, ite_eq_right_iff.mpr (fun h0 => False.elim (hneF h0))] at hNodeEq
          simp only [List.length_cons] at hh
          exact byteBacked_collision_of_calls P pid keyedHash hOut pkKey hnb hkF hwL
            (.htNode l h tr (idx / 2) (packNode L1) (packNode R1))
            (.htNode l h tr (idx / 2) (packNode L2) (packNode R2))
            ⟨hlH, by omega, htr, hu, packNode_len L1, packNode_len R1, packNode_lt_256 L1, packNode_lt_256 R1⟩
            ⟨hlH, by omega, htr, hu, packNode_len L2, packNode_len R2, packNode_lt_256 L2, packNode_lt_256 R2⟩
            (fun he => by
              injection he with _ _ _ _ hL hR
              rcases hPairNe with h1 | h2
              · exact h1 (packNode_inj L1 L2 hL)
              · exact h2 (packNode_inj R1 R2 hR)) hNodeEq
      · have hRng' :
            (l = forsLayerTag ∧ tr < 2 ^ 42 ∧ (h + 1) + r1.length ≤ 12 ∧ (idx / 2) / 2 < P.k * 2048) ∨
            (l < 5 ∧ tr < 2 ^ (42 - htHeights l) ∧ (h + 1) + r1.length ≤ htHeights l ∧ (idx / 2) / 2 < 2 ^ 13) := by
          rcases hRng with ⟨hlF, htr, hh, hu⟩ | ⟨hlH, htr, hh, hu⟩
          · left; simp only [List.length_cons] at hh; exact ⟨hlF, htr, by omega, by omega⟩
          · right; simp only [List.length_cons] at hh; exact ⟨hlH, htr, by omega, by omega⟩
        exact byteBacked_merkle_climbMerge P pid keyedHash hMsgFn parseSubset hOut hnb hkF hwL
          pkKey l tr (h + 1) (idx / 2) _ _ r1 r2 hRng' hRec

/-- Helper extracting an exact colliding pair `(h, u, a1, b1, a2, b2)` with bounded height & index
    from any Section 2 `FoldStepMerge` / `FoldTreeMerge` witness! -/
theorem foldStepMerge_extract {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) (h : Nat) :
    ∀ (idx : Nat) (xs ys : List (Node nb)),
      FoldStepMerge f h idx xs ys →
      ∃ (u : Nat) (a1 b1 a2 b2 : Node nb),
        u < idx + xs.length / 2 ∧ (a1 ≠ a2 ∨ b1 ≠ b2) ∧ f h u a1 b1 = f h u a2 b2
  | _, [], _, hM => False.elim hM
  | _, [_], _, hM => False.elim hM
  | _, _ :: _ :: _, [], hM => False.elim hM
  | _, _ :: _ :: _, [_], hM => False.elim hM
  | idx, a1 :: b1 :: r1, a2 :: b2 :: r2, hM => by
      unfold FoldStepMerge at hM
      rcases hM with ⟨hne, heq⟩ | hRec
      · exact ⟨idx, a1, b1, a2, b2, by simp, hne, heq⟩
      · rcases foldStepMerge_extract f h (idx + 1) r1 r2 hRec with ⟨u, x1, y1, x2, y2, hu, hne, heq⟩
        exact ⟨u, x1, y1, x2, y2, by simp at hu ⊢; omega, hne, heq⟩

theorem foldTreeMerge_extract {nb : Nat} (f : Nat → Nat → Node nb → Node nb → Node nb) :
    ∀ (maxH fuel h0 : Nat) (xs ys : List (Node nb)),
      xs.length ≤ 2 ^ maxH →
      FoldTreeMerge f fuel h0 xs ys →
      ∃ (h u : Nat) (a1 b1 a2 b2 : Node nb),
        h0 ≤ h ∧ h < h0 + maxH ∧ u < xs.length / 2 ∧ (a1 ≠ a2 ∨ b1 ≠ b2) ∧ f h u a1 b1 = f h u a2 b2
  | _, 0, _, _, _, _, hM => False.elim hM
  | 0, fuel + 1, h0, xs, ys, hlen, hM => by
      simp only [Nat.pow_zero] at hlen
      unfold FoldTreeMerge at hM
      rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hlen))] at hM
      exact False.elim hM
  | maxH + 1, fuel + 1, h0, xs, ys, hlen, hM => by
      unfold FoldTreeMerge at hM
      by_cases h1 : xs.length ≤ 1
      · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn h1))] at hM; exact False.elim hM
      · rw [ite_eq_right_iff.mpr (fun h0' => False.elim (h1 h0'))] at hM
        rcases hM with hStep | hRec
        · rcases foldStepMerge_extract f h0 0 xs ys hStep with ⟨u, a1, b1, a2, b2, hu, hne, heq⟩
          exact ⟨h0, u, a1, b1, a2, b2, Nat.le_refl _, by omega, by omega, hne, heq⟩
        · have hlen' : (foldStep f h0 0 xs).length ≤ 2 ^ maxH := by
            rw [foldStep_length]; rw [Nat.pow_succ] at hlen; omega
          rcases foldTreeMerge_extract f maxH fuel (h0 + 1) _ _ hlen' hRec
            with ⟨h, u, a1, b1, a2, b2, hh1, hh2, hu, hne, heq⟩
          rw [foldStep_length] at hu
          exact ⟨h, u, a1, b1, a2, b2, by omega, by omega, by omega, hne, heq⟩

/-- **Bridge 4 (`08 WOTS_OTK_NODE`):** Under `O := mkByteBackedOracles ...`, any Section 2
    `FoldTreeMerge` on `O.wotsOtkNode` (for `xs.length ≤ 44`) yields TWO DISTINCT `≤ 64`-byte
    (`blake3Comps = 1`) serialized inputs with equal `P.nodeBytes`-byte `keyedHash` output prefixes! -/
theorem byteBacked_wotsOtk_foldMerge (P : Params) (pid : Nat)
    (keyedHash : Hash32 → List Nat → List Nat)
    (hMsgFn : Hash32 → Salt32 → CtxMsg → Hash32) (parseSubset : List Nat → List Nat)
    (hOut : HashOutputValid P.nodeBytes keyedHash)
    (hnb : P.nodeBytes ≤ 20) (hkF : P.k ≤ 17) (hwL : P.wotsLen ≤ 44)
    (pkKey l tr lf fuel : Nat) (xs ys : List (Node P.nodeBytes))
    (hl : l < 5) (htr : tr < 2 ^ (42 - htHeights l)) (hlf : lf < 2 ^ htHeights l)
    (hxs : xs.length ≤ 44)
    (hFM : FoldTreeMerge (fun h u a b =>
      (mkByteBackedOracles P pid keyedHash hMsgFn parseSubset).wotsOtkNode pkKey l h tr lf u a b)
      fuel 0 xs ys) :
    ∃ m1 m2 : List Nat,
      m1 ≠ m2 ∧ blake3Comps m1.length = 1 ∧ blake3Comps m2.length = 1 ∧
      (keyedHash pkKey m1).take P.nodeBytes = (keyedHash pkKey m2).take P.nodeBytes := by
  rcases foldTreeMerge_extract _ 6 fuel 0 xs ys (by omega) hFM with ⟨h, u, a1, b1, a2, b2, _, hh, hu, hne, hEq⟩
  simp only [mkByteBackedOracles] at hEq
  exact byteBacked_collision_of_calls P pid keyedHash hOut pkKey hnb hkF hwL
    (.wotsOtkNode l h tr lf u (packNode a1) (packNode b1))
    (.wotsOtkNode l h tr lf u (packNode a2) (packNode b2))
    ⟨hl, by omega, htr, hlf, by omega, packNode_len a1, packNode_len b1, packNode_lt_256 a1, packNode_lt_256 b1⟩
    ⟨hl, by omega, htr, hlf, by omega, packNode_len a2, packNode_len b2, packNode_lt_256 a2, packNode_lt_256 b2⟩
    (fun he => by
      injection he with _ _ _ _ _ hA hB
      rcases hne with h1 | h2
      · exact h1 (packNode_inj a1 a2 hA)
      · exact h2 (packNode_inj b1 b2 hB)) hEq

/-- **Bridge 5 (`0A H_COMMIT_NODE`):** Under `O := mkByteBackedOracles ...`, any Section 2
    `FoldTreeMerge` on `O.hCommitNode` (for `xs.length ≤ 18`) yields TWO DISTINCT `≤ 64`-byte
    (`blake3Comps = 1`) serialized inputs with equal `P.nodeBytes`-byte `keyedHash` output prefixes! -/
theorem byteBacked_commit_foldMerge (P : Params) (pid : Nat)
    (keyedHash : Hash32 → List Nat → List Nat)
    (hMsgFn : Hash32 → Salt32 → CtxMsg → Hash32) (parseSubset : List Nat → List Nat)
    (hOut : HashOutputValid P.nodeBytes keyedHash)
    (hnb : P.nodeBytes ≤ 20) (hkF : P.k ≤ 17) (hwL : P.wotsLen ≤ 44)
    (pkKey J fuel : Nat) (xs ys : List (Node P.nodeBytes))
    (hJ : J < 2 ^ 42) (hxs : xs.length ≤ 18)
    (hFM : FoldTreeMerge (fun h u a b =>
      (mkByteBackedOracles P pid keyedHash hMsgFn parseSubset).hCommitNode pkKey h J u a b)
      fuel 0 xs ys) :
    ∃ m1 m2 : List Nat,
      m1 ≠ m2 ∧ blake3Comps m1.length = 1 ∧ blake3Comps m2.length = 1 ∧
      (keyedHash pkKey m1).take P.nodeBytes = (keyedHash pkKey m2).take P.nodeBytes := by
  rcases foldTreeMerge_extract _ 5 fuel 0 xs ys (by omega) hFM with ⟨h, u, a1, b1, a2, b2, _, hh, hu, hne, hEq⟩
  simp only [mkByteBackedOracles] at hEq
  exact byteBacked_collision_of_calls P pid keyedHash hOut pkKey hnb hkF hwL
    (.commitNode J h u (packNode a1) (packNode b1))
    (.commitNode J h u (packNode a2) (packNode b2))
    ⟨hJ, by omega, by omega, packNode_len a1, packNode_len b1, packNode_lt_256 a1, packNode_lt_256 b1⟩
    ⟨hJ, by omega, by omega, packNode_len a2, packNode_len b2, packNode_lt_256 a2, packNode_lt_256 b2⟩
    (fun he => by
      injection he with _ _ _ hA hB
      rcases hne with h1 | h2
      · exact h1 (packNode_inj a1 a2 hA)
      · exact h2 (packNode_inj b1 b2 hB)) hEq

/-- **Bridge 6 (`05 H_SUBSET`):** Under `mkByteBackedOracles`, EVERY `05 H_SUBSET` call for
    `P.nodeBytes ≤ 20` (`0x58`: `60 B`; `0x59`: `64 B`) executes strictly 1 compression call
    (`blake3Comps = 1`) with all bytes `< 256`, and distinct 256-bit digests `mu1 ≠ mu2`
    (`mu1, mu2 < 2^256`) produce provably distinct serialized `05 H_SUBSET` inputs! -/
theorem byteBacked_hSubset_single_block (P : Params) (pid : Nat)
    (hpid : pid < 256) (hnb : P.nodeBytes ≤ 20) (hkF : P.k ≤ 17) (hwL : P.wotsLen ≤ 44)
    (J : Nat) (hJ : J < 2 ^ 42) (keyKJ : Node P.nodeBytes) (mu1 mu2 : Hash32)
    (hm1 : mu1 < 2 ^ 256) (hm2 : mu2 < 2 ^ 256) (hne : mu1 ≠ mu2) :
    let m1 := serializeInternalCall pid (.hSubset J (packNode keyKJ) (packLeBytes 32 mu1))
    let m2 := serializeInternalCall pid (.hSubset J (packNode keyKJ) (packLeBytes 32 mu2))
    m1.length = 44 + P.nodeBytes ∧
    blake3Comps m1.length = 1 ∧
    (∀ b ∈ m1, b < 256) ∧
    m1 ≠ m2 := by
  have hv1 : (InternalCall.hSubset J (packNode keyKJ) (packLeBytes 32 mu1)).valid pid P.nodeBytes P.k P.wotsLen :=
    ⟨hJ, packNode_len keyKJ, packLeBytes_length 32 mu1, packNode_lt_256 keyKJ, packLeBytes_lt_256 32 mu1⟩
  have hv2 : (InternalCall.hSubset J (packNode keyKJ) (packLeBytes 32 mu2)).valid pid P.nodeBytes P.k P.wotsLen :=
    ⟨hJ, packNode_len keyKJ, packLeBytes_length 32 mu2, packNode_lt_256 keyKJ, packLeBytes_lt_256 32 mu2⟩
  have hlen : (serializeInternalCall pid (.hSubset J (packNode keyKJ) (packLeBytes 32 mu1))).length =
      44 + P.nodeBytes := by
    simp [serializeInternalCall, packHSubset, packLe64_len, packNode_len, packLeBytes_length]; omega
  refine ⟨hlen, (prop2_all_internal_single_comp pid P.nodeBytes P.k P.wotsLen hnb _ hv1).2,
    lemma0_internalCall_bytes_lt_256 pid P.nodeBytes P.k P.wotsLen hpid (by omega) _ hv1, ?_⟩
  intro heq
  have hc := lemma0_internalCall_inj pid P.nodeBytes P.k P.wotsLen hkF hwL _ _ hv1 hv2 heq
  injection hc with _ _ hmu
  have hpow : 2 ^ 256 = 256 ^ 32 := by decide
  exact hne (packLeBytes_inj 32 mu1 mu2 (by rw [← hpow]; exact hm1) (by rw [← hpow]; exact hm2) hmu)

/-- **Bridge 6b (`05 H_SUBSET` on actual verifier digests `sigMu`):** Under `O := mkByteBackedOracles ...`
    with `HMsgRangeValid hMsgFn` (every 32-byte BLAKE3 digest `< 2^256`) and `P.b = 42`, ANY two
    distinct actual verifier digests `sigMu P O vk msg1 sig1 ≠ sigMu P O vk msg2 sig2` at the same
    leaf address `J := sigLeafJ P O vk msg1 sig1` (which automatically satisfies `J < 2^42`) and
    subset key `keyKJ` produce provably distinct, single-block (`60 B`/`64 B`), `< 256`-byte
    serialized `05 H_SUBSET` inputs `m1 ≠ m2` that match `O.hSubset` verbatim! -/
theorem byteBacked_hSubset_of_sigMu (P : Params) (pid : Nat)
    (keyedHash : Hash32 → List Nat → List Nat)
    (hMsgFn : Hash32 → Salt32 → CtxMsg → Hash32)
    (parseSubset : List Nat → List Nat)
    (hMsgRng : HMsgRangeValid hMsgFn)
    (hpid : pid < 256) (hnb : P.nodeBytes ≤ 20) (hkF : P.k ≤ 17) (hwL : P.wotsLen ≤ 44)
    (hb : P.b = 42)
    (vk : Hash32) (keyKJ : Node P.nodeBytes)
    (msg1 msg2 : CtxMsg) (sig1 sig2 : Signature P.nodeBytes)
    (hne : sigMu P (mkByteBackedOracles P pid keyedHash hMsgFn parseSubset) vk msg1 sig1 ≠
           sigMu P (mkByteBackedOracles P pid keyedHash hMsgFn parseSubset) vk msg2 sig2) :
    let O := mkByteBackedOracles P pid keyedHash hMsgFn parseSubset
    let J := sigLeafJ P O vk msg1 sig1
    let mu1 := sigMu P O vk msg1 sig1
    let mu2 := sigMu P O vk msg2 sig2
    let m1 := serializeInternalCall pid (.hSubset J (packNode keyKJ) (packLeBytes 32 mu1))
    let m2 := serializeInternalCall pid (.hSubset J (packNode keyKJ) (packLeBytes 32 mu2))
    mu1 < 2 ^ 256 ∧
    mu2 < 2 ^ 256 ∧
    J < 2 ^ 42 ∧
    O.hSubset vk J keyKJ mu1 = parseSubset (keyedHash vk m1) ∧
    O.hSubset vk J keyKJ mu2 = parseSubset (keyedHash vk m2) ∧
    m1.length = 44 + P.nodeBytes ∧
    blake3Comps m1.length = 1 ∧
    (∀ b ∈ m1, b < 256) ∧
    m1 ≠ m2 := by
  let O := mkByteBackedOracles P pid keyedHash hMsgFn parseSubset
  have hm1 : sigMu P O vk msg1 sig1 < 2 ^ 256 := hMsgRng vk sig1.saltR msg1
  have hm2 : sigMu P O vk msg2 sig2 < 2 ^ 256 := hMsgRng vk sig2.saltR msg2
  have hJ : sigLeafJ P O vk msg1 sig1 < 2 ^ 42 := by
    simp only [sigLeafJ, hb]
    exact Nat.mod_lt _ (by decide)
  have h6 := byteBacked_hSubset_single_block P pid hpid hnb hkF hwL
    (sigLeafJ P O vk msg1 sig1) hJ keyKJ
    (sigMu P O vk msg1 sig1) (sigMu P O vk msg2 sig2) hm1 hm2 hne
  exact ⟨hm1, hm2, hJ, rfl, rfl, h6.1, h6.2.1, h6.2.2.1, h6.2.2.2⟩

/-- **Proposition 2(3) (ALL 4 multi-block-capable domains explicitly serialized and quantified):**
    1. `03 KDF_SALT` (`PID || 03 || 0^30 || v || opt_rand || ctx32`, exact 128 B): strictly `2` compressions;
    2. `04 KDF_MSG` (`PID || 04 || 0^30 || R || ctx32`, exact 96 B): strictly `2` compressions;
    3. `H_SALT(K_salt; M)` (raw `M`, zero prefix tag): `blake3Comps |M|` (`1` for `|M| ≤ 64`, `17,407` at `1 MiB`);
    4. `H_MSG(K_msg; M)` (raw `M`, zero prefix tag): `blake3Comps |M|` (`1` for `|M| ≤ 64`, `17,407` at `1 MiB`). -/
theorem prop2_multiblock_domains (pid : Nat) (v32 optRand32 ctx32 saltR32 : List Nat)
    (h1 : v32.length = 32) (h2 : optRand32.length = 32)
    (h3 : ctx32.length = 32) (h4 : saltR32.length = 32) :
    blake3Comps (packKdfSalt pid v32 optRand32 ctx32).length = 2 ∧
    blake3Comps (packKdfMsg pid saltR32 ctx32).length = 2 ∧
    (∀ M : List Nat, M.length ≤ 64 → blake3Comps (packHSaltInput M).length = 1) ∧
    (∀ M : List Nat, M.length ≤ 64 → blake3Comps (packHMsgInput M).length = 1) ∧
    (∀ M : List Nat, M.length = 1048576 →
      blake3Comps (packHSaltInput M).length = 17407 ∧
      blake3Comps (packHMsgInput M).length = 17407) := by
  have hS : (packKdfSalt pid v32 optRand32 ctx32).length = 128 := by
    simp [packKdfSalt, h1, h2, h3]
  have hM : (packKdfMsg pid saltR32 ctx32).length = 96 := by
    simp [packKdfMsg, h3, h4]
  refine ⟨by rw [hS]; decide, by rw [hM]; decide,
    fun M hm => blake3Comps_single_block M.length hm,
    fun M hm => blake3Comps_single_block M.length hm,
    fun M hm => by simp only [packHSaltInput, packHMsgInput, hm]; decide⟩

/-- Standalone arithmetic check of wire sizes, cache sizes, and zero-variance compression-count
    formulas from the normative specifications for `0x58` and `0x59` at short messages (`|M| ≤ 64`,
    so `c(|M|) = 1`; for arbitrary `M`, Sign adds `2(c(|M|) - 1)` and Verify adds `c(|M|) - 1`).
    (Closed arithmetic identities; not instrumented from an execution trace.) -/
theorem exact_counts_58_and_59 :
    -- 0x58 wire & cache & compressions
    (32 + 16 + 15 * 13 * 16 + 5 * 36 * 16 + 42 * 16 = 6720) ∧
    (((2 ^ 14) - 1) * 16 = 262128) ∧
    (18 + 36 * 15 + 35 = 593) ∧
    ((2 ^ 14) * 593 + ((2 ^ 14) - 1) = 9732095) ∧
    (6 + 2 * 1 + (15 * (2048 + 4096 + 4095) + 15) + 4 * (128 * 593 + 127) + (18 + 540 - 169) + 593 = 458714) ∧
    (3 + 1 + 15 * 14 + 5 * 35 + 42 + 5 * 169 = 1276) ∧
    -- 0x59 wire & cache & compressions
    (32 + 20 + 17 * 13 * 20 + 5 * 44 * 20 + 42 * 20 = 9712) ∧
    (((2 ^ 14) - 1) * 20 = 327660) ∧
    (22 + 44 * 15 + 43 = 725) ∧
    ((2 ^ 14) * 725 + ((2 ^ 14) - 1) = 11894783) ∧
    (7 + 2 * 1 + (17 * (2048 + 4096 + 4095) + 17) + 4 * (128 * 725 + 127) + (22 + 660 - 219) + 725 = 546985) ∧
    (4 + 1 + 17 * 14 + 5 * 43 + 42 + 5 * 219 = 1595) ∧
    -- 1-MiB BLAKE3 compression count c(1048576) = 17,407
    (blake3Comps 1048576 = 17407)
    := by decide

/-! ## Section 5: Abstract Game-Hopping & Union-Bound Algebra (Wiring Lemma 1 → Theorem 1 & Prop 1(1))

Pure core-`Init` abstract ordered-additive union-bound & telescoping algebra (`NNRat`, `ProbSpace`,
`prob_union5_le`, `hybrid_telescope`), wiring our Lean-proved `blincs_fresh_message_classification`
(Lemma 1!) into:
  - **`freshMessageEvent_to_claim_buckets`**: decomposes `FreshMessageEvent` cleanly into Theorem 1's
    5 Claim buckets with **ONE unified single-compression addressed-merge event** (`UnifiedMergeEvent`
    covering HT WOTS/Merkle, `H_COMMIT_NODE`, and FORS leaf/Merkle merges simultaneously);
  - **`theorem1_euf_cma_bound`**: combines the 2 PRF game hops (`epsPrf`, `epsPrfSalt`) with the
    5 Claim bounds into Theorem 1's **exact 8-term sum** with coefficient **1** on `epsSmtcr`
    (note: the 2 game hops and 5 Claim bounds are supplied as hypotheses; this theorem certifies
    the exact algebraic wiring from Lemma 1 to Theorem 1);
  - **`prop1_multikey_hybrid`**: proves Proposition 1(1)'s `q_s`-key hybrid telescoping bound. -/

/-- Exact non-negative rational (`num / den` with `0 < den`) in pure `Init`. -/
structure NNRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace NNRat

def zero : NNRat := ⟨0, 1, by omega⟩

def le (a b : NNRat) : Prop := a.num * b.den ≤ b.num * a.den

instance : LE NNRat := ⟨NNRat.le⟩

def add (a b : NNRat) : NNRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

instance : Add NNRat := ⟨NNRat.add⟩

def mulNat : Nat → NNRat → NNRat
  | 0, _ => zero
  | n + 1, x => add x (mulNat n x)

theorem le_refl (a : NNRat) : a ≤ a := Nat.le_refl _

theorem le_trans {a b c : NNRat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  show a.num * c.den ≤ c.num * a.den
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den := Nat.mul_le_mul_right c.den hab
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den := Nat.mul_le_mul_right a.den hbc
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
  have h3 : a.num * b.den * c.den ≤ c.num * b.den * a.den := Nat.le_trans h1 (by rw [hmid]; exact h2)
  have h4 : (a.num * c.den) * b.den ≤ (c.num * a.den) * b.den := by
    have hl : a.num * b.den * c.den = (a.num * c.den) * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den c.den, ← Nat.mul_assoc]
    have hr : c.num * b.den * a.den = (c.num * a.den) * b.den := by
      rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
    rw [← hl, ← hr]; exact h3
  exact Nat.le_of_mul_le_mul_right h4 b.den_pos

theorem add_le_add {a b c d : NNRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  show (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
       (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have ha : (a.num * b.den) * (c.den * d.den) ≤ (b.num * a.den) * (c.den * d.den) :=
    Nat.mul_le_mul_right _ h1
  have hc : (c.num * d.den) * (a.den * b.den) ≤ (d.num * c.den) * (a.den * b.den) :=
    Nat.mul_le_mul_right _ h2
  have hL : (a.num * c.den + c.num * a.den) * (b.den * d.den) =
      (a.num * b.den) * (c.den * d.den) + (c.num * d.den) * (a.den * b.den) := by
    rw [Nat.add_mul]
    have hl1 : (a.num * c.den) * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
      simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm c.den b.den d.den]
    have hl2 : (c.num * a.den) * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
      rw [Nat.mul_comm b.den d.den]
      simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm a.den d.den b.den]
    rw [hl1, hl2]
  have hR : (b.num * d.den + d.num * b.den) * (a.den * c.den) =
      (b.num * a.den) * (c.den * d.den) + (d.num * c.den) * (a.den * b.den) := by
    rw [Nat.add_mul]
    have hr1 : (b.num * d.den) * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
      simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm d.den a.den c.den, Nat.mul_comm d.den c.den]
    have hr2 : (d.num * b.den) * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
      rw [Nat.mul_comm a.den c.den]
      simp only [Nat.mul_assoc]; rw [Nat.mul_left_comm b.den c.den a.den, Nat.mul_comm b.den a.den]
    rw [hr1, hr2]
  rw [hL, hR]
  exact Nat.add_le_add ha hc

theorem add_le_add_left (c : NNRat) {a b : NNRat} (h : a ≤ b) : c + a ≤ c + b :=
  add_le_add (le_refl c) h

theorem add_le_add_right (c : NNRat) {a b : NNRat} (h : a ≤ b) : a + c ≤ b + c :=
  add_le_add h (le_refl c)

theorem zero_add_le (a : NNRat) : zero + a ≤ a := by
  show (0 * a.den + a.num * 1) * a.den ≤ a.num * (1 * a.den)
  simp

theorem add_zero_le (a : NNRat) : a + zero ≤ a := by
  show (a.num * 1 + 0 * a.den) * a.den ≤ a.num * (a.den * 1)
  simp

theorem le_add_zero (a : NNRat) : a ≤ a + zero := by
  show a.num * (a.den * 1) ≤ (a.num * 1 + 0 * a.den) * a.den
  simp

theorem add_assoc_le (a b c : NNRat) : (a + b) + c ≤ a + (b + c) := by
  show ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) ≤
       (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
  have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
      a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    simp only [Nat.add_mul, Nat.mul_assoc]
    have hm1 : b.num * (a.den * c.den) = b.num * (c.den * a.den) := by rw [Nat.mul_comm a.den c.den]
    have hm2 : c.num * (a.den * b.den) = c.num * (b.den * a.den) := by rw [Nat.mul_comm a.den b.den]
    rw [hm1, hm2, Nat.add_assoc]
  have h2 : a.den * (b.den * c.den) = (a.den * b.den) * c.den := (Nat.mul_assoc _ _ _).symm
  rw [h1, h2]
  exact Nat.le_refl _

end NNRat

/-- Abstract probability law on a sample space `Ω` supporting monotonicity and finite union bounds. -/
structure ProbSpace (Ω : Type) where
  Pr        : (Ω → Prop) → NNRat
  mono      : ∀ (A B : Ω → Prop), (∀ ω, A ω → B ω) → Pr A ≤ Pr B
  union_le  : ∀ (A B : Ω → Prop), Pr (fun ω => A ω ∨ B ω) ≤ Pr A + Pr B
  false_eq  : Pr (fun _ => False) ≤ NNRat.zero

theorem prob_union5_le {Ω : Type} (PS : ProbSpace Ω) (E1 E2 E3 E4 E5 : Ω → Prop) :
    PS.Pr (fun ω => E1 ω ∨ E2 ω ∨ E3 ω ∨ E4 ω ∨ E5 ω) ≤
      PS.Pr E1 + (PS.Pr E2 + (PS.Pr E3 + (PS.Pr E4 + PS.Pr E5))) := by
  have h1 := PS.union_le E1 (fun ω => E2 ω ∨ E3 ω ∨ E4 ω ∨ E5 ω)
  have h2 := PS.union_le E2 (fun ω => E3 ω ∨ E4 ω ∨ E5 ω)
  have h3 := PS.union_le E3 (fun ω => E4 ω ∨ E5 ω)
  have h4 := PS.union_le E4 E5
  exact NNRat.le_trans h1 (NNRat.add_le_add_left _ (NNRat.le_trans h2
    (NNRat.add_le_add_left _ (NNRat.le_trans h3 (NNRat.add_le_add_left _ h4)))))

/-- Multi-step game-hop telescoping (`Proposition 1(1)` multi-key hybrid & `Theorem 1` chain):
    if `g i ≤ g (i + 1) + step` for all `i < m`, then `g 0 ≤ g m + m · step`. -/
theorem hybrid_telescope (g : Nat → NNRat) (step : NNRat) :
    ∀ m, (∀ i, i < m → g i ≤ g (i + 1) + step) →
      g 0 ≤ g m + NNRat.mulNat m step
  | 0, _ => NNRat.le_add_zero (g 0)
  | m + 1, h => by
      have ih := hybrid_telescope (fun i => g (i + 1)) step m
        (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      have h0 := h 0 (Nat.zero_lt_succ m)
      have hstep := NNRat.le_trans h0 (NNRat.add_le_add_right step ih)
      -- (g (m+1) + mulNat m step) + step ≤ g (m+1) + (step + mulNat m step)
      have hcomm : g (m + 1) + NNRat.mulNat m step + step ≤
          g (m + 1) + NNRat.add step (NNRat.mulNat m step) := by
        have hswap : NNRat.mulNat m step + step ≤ NNRat.add step (NNRat.mulNat m step) := by
          show ((NNRat.mulNat m step).num * step.den + step.num * (NNRat.mulNat m step).den) *
               (step.den * (NNRat.mulNat m step).den) ≤
               (step.num * (NNRat.mulNat m step).den + (NNRat.mulNat m step).num * step.den) *
               ((NNRat.mulNat m step).den * step.den)
          rw [Nat.add_comm (step.num * (NNRat.mulNat m step).den),
              Nat.mul_comm (NNRat.mulNat m step).den step.den]
          exact Nat.le_refl _
        exact NNRat.le_trans (NNRat.add_assoc_le (g (m + 1)) (NNRat.mulNat m step) step)
          (NNRat.add_le_add_left (g (m + 1)) hswap)
      exact NNRat.le_trans hstep hcomm

/-- **Proposition 1(1) (`PRF_salt` multi-key hybrid):** Switching `q_s` independent salt-hash
    keys one-by-one from real single-key PRF to uniform random functions costs at most
    `q_s · ε_single_prf`. -/
theorem prop1_multikey_hybrid (g : Nat → NNRat) (epsSingle : NNRat) (qs : Nat)
    (hstep : ∀ i, i < qs → g i ≤ g (i + 1) + epsSingle) :
    g 0 ≤ g qs + NNRat.mulNat qs epsSingle :=
  hybrid_telescope g epsSingle qs hstep

/-- Decomposes `HtEventSplit` cleanly into:
      - `HtHasMerge`: ANY single-compression addressed merge across the hypertree (`08 WOTS_OTK_NODE`
        fold merge, `07 CHAIN_STEP` chain merge or unused penultimate collision, `09 NODE` climb merge);
      - `HtHasWotsPreimage`: ANY hidden WOTS chain-state recovery (`EarlierHonestState` on a visited
        key OR `preSig = preHon` penultimate tip-preimage recovery on an unused key). -/
def HtHasMerge (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32) (H : HonestHt P O pkKey)
    (transcript : List (SignRecord P.nodeBytes)) (htWots htAuth : List (List (Node P.nodeBytes))) :
    Nat → Nat → Nat → Node P.nodeBytes → Node P.nodeBytes → Prop
  | 0, _, _, _, _ => False
  | rem + 1, layer, leafJ, _honCur, curRoot =>
      let hl := P.hL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let wL := htWots[layer]?.getD []
      let aL := htAuth[layer]?.getD []
      let leafS := wotsOtk P O pkKey layer tr lf
        (wotsVerifyTops P O pkKey layer tr lf (hcEncode P curRoot) wL)
      let leafH := wotsOtk P O pkKey layer tr lf
        (wotsHonestTops P O pkKey layer tr lf (H.wotsSk layer tr lf))
      let nextRoot := climbMerkle O pkKey layer tr 0 lf leafS aL
      FoldTreeMerge (fun h idx l r => O.wotsOtkNode pkKey layer h tr lf idx l r) P.wotsLen 0
          (wotsVerifyTops P O pkKey layer tr lf (hcEncode P curRoot) wL)
          (wotsHonestTops P O pkKey layer tr lf (H.wotsSk layer tr lf))
      ∨ (∃ (c : Nat) (e : Node P.nodeBytes) (ds : Nat) (skc : Node P.nodeBytes),
            wL[c]? = some e ∧ (hcEncode P curRoot)[c]? = some ds ∧
            (H.wotsSk layer tr lf)[c]? = some skc ∧
            ChainMerge O pkKey layer c tr lf ((P.w - 1) - ds) ds e
              (walkChain O pkKey layer c tr lf 0 ((P.w - 1) - ds) skc))
      ∨ (∃ (c d : Nat) (e skc : Node P.nodeBytes),
            wL[c]? = some e ∧ (hcEncode P curRoot)[c]? = some d ∧
            (H.wotsSk layer tr lf)[c]? = some skc ∧ 0 < d ∧
            let preSig := walkChain O pkKey layer c tr lf ((P.w - 1) - d) (d - 1) e
            let preHon := walkChain O pkKey layer c tr lf 0 (P.w - 2) skc
            preSig ≠ preHon ∧
            O.chainStep pkKey layer c tr lf (P.w - 2) preSig =
            O.chainStep pkKey layer c tr lf (P.w - 2) preHon)
      ∨ ClimbMerge O pkKey layer tr 0 lf leafS aL leafH (H.authPath layer tr lf)
      ∨ HtHasMerge P O pkKey H transcript htWots htAuth rem (layer + 1) tr (H.treeRoot layer tr) nextRoot

def HtHasWotsPreimage (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32) (H : HonestHt P O pkKey)
    (transcript : List (SignRecord P.nodeBytes)) (htWots htAuth : List (List (Node P.nodeBytes))) :
    Nat → Nat → Nat → Node P.nodeBytes → Node P.nodeBytes → Prop
  | 0, _, _, _, _ => False
  | rem + 1, layer, leafJ, honCur, curRoot =>
      let hl := P.hL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let wL := htWots[layer]?.getD []
      let aL := htAuth[layer]?.getD []
      let leafS := wotsOtk P O pkKey layer tr lf
        (wotsVerifyTops P O pkKey layer tr lf (hcEncode P curRoot) wL)
      let nextRoot := climbMerkle O pkKey layer tr 0 lf leafS aL
      (htAddrUsed P transcript layer tr lf ∧
        EarlierHonestState P O pkKey layer tr lf (H.wotsSk layer tr lf) honCur curRoot wL)
      ∨ (¬ htAddrUsed P transcript layer tr lf ∧
          ∃ (c d : Nat) (e skc : Node P.nodeBytes),
            wL[c]? = some e ∧ (hcEncode P curRoot)[c]? = some d ∧
            (H.wotsSk layer tr lf)[c]? = some skc ∧ 0 < d ∧
            let preSig := walkChain O pkKey layer c tr lf ((P.w - 1) - d) (d - 1) e
            let preHon := walkChain O pkKey layer c tr lf 0 (P.w - 2) skc
            preSig = preHon ∧
            O.chainStep pkKey layer c tr lf (P.w - 2) preSig =
            walkChain O pkKey layer c tr lf 0 (P.w - 1) skc)
      ∨ HtHasWotsPreimage P O pkKey H transcript htWots htAuth rem (layer + 1) tr (H.treeRoot layer tr) nextRoot

theorem htEventSplit_decompose (P : Params) (O : Oracles P.nodeBytes) (pkKey : Hash32)
    (H : HonestHt P O pkKey) (transcript : List (SignRecord P.nodeBytes))
    (htWots htAuth : List (List (Node P.nodeBytes))) :
    ∀ (rem layer leafJ : Nat) (honCur curRoot : Node P.nodeBytes),
      HtEventSplit P O pkKey H transcript htWots htAuth rem layer leafJ honCur curRoot →
      HtHasMerge P O pkKey H transcript htWots htAuth rem layer leafJ honCur curRoot ∨
      HtHasWotsPreimage P O pkKey H transcript htWots htAuth rem layer leafJ honCur curRoot
  | 0, _, _, _, _, h => False.elim h
  | rem + 1, layer, leafJ, honCur, curRoot, h => by
      unfold HtEventSplit at h
      unfold HtHasMerge HtHasWotsPreimage
      rcases h with ⟨hu, hW | hM⟩ | ⟨hnu, hU | hM⟩ | hRec
      · rcases hW with hFold | hChain | hEar
        · exact Or.inl (Or.inl hFold)
        · exact Or.inl (Or.inr (Or.inl hChain))
        · exact Or.inr (Or.inl ⟨hu, hEar⟩)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hM))))
      · rcases hU with hFold | ⟨c, d, e, skc, h1, h2, h3, h4, hColl | hPre⟩
        · exact Or.inl (Or.inl hFold)
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨c, d, e, skc, h1, h2, h3, h4, hColl⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨hnu, c, d, e, skc, h1, h2, h3, h4, hPre⟩))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hM))))
      · rcases htEventSplit_decompose P O pkKey H transcript htWots htAuth
            rem (layer + 1) _ _ _ hRec with hm | hp
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hm))))
        · exact Or.inr (Or.inr (Or.inr hp))

/-- **Unified single-compression addressed-merge event (`Claim 5` / `sm-tcr`):**
    Captures ANY single-compression addressed merge across the ENTIRE verification tree
    (hypertree `07`/`08`/`09`, commitment `0A H_COMMIT_NODE`, or FORS `06`/`09`) in ONE event! -/
def UnifiedMergeEvent (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes)
    (transcript : List (SignRecord P.nodeBytes)) (msg : CtxMsg) (sig : Signature P.nodeBytes) : Prop :=
  let J := sigLeafJ P O vk msg sig
  let subset := sigSubset P O vk msg sig
  HtHasMerge P O pkKey H transcript sig.htWots sig.htAuth P.d 0 J
      (honCommit P O pkKey HF honKeyKJ J) (sigCommit P O pkKey vk msg sig)
  ∨ FoldTreeMerge (fun h idx l r => O.hCommitNode pkKey h J idx l r) (P.k + 1) 0
      (sig.keyKJ :: sigForsRoots P O pkKey vk msg sig)
      (honKeyKJ J :: honForsRoots P O pkKey HF J)
  ∨ (∃ (t x : Nat) (s : Node P.nodeBytes) (ap : List (Node P.nodeBytes)),
      subset[t]? = some x ∧ sig.forsSk[t]? = some s ∧ sig.forsAuth[t]? = some ap ∧
      let g := t * (2 ^ P.a) + x
      let honSk := HF.sk J g
      let honLeaf := O.forsLeaf pkKey J g honSk
      let sigLeaf := O.forsLeaf pkKey J g s
      ((s ≠ honSk ∧ sigLeaf = honLeaf) ∨
       ClimbMerge O pkKey forsLayerTag J 0 g sigLeaf ap honLeaf (HF.auth J g)))

/-- **FORS unopened-secret extraction event (`Claim 7` / `sm-ow-open`).** -/
def ForsUnopenedEvent (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
    (HF : HonestFors P O pkKey) (transcript : List (SignRecord P.nodeBytes))
    (msg : CtxMsg) (sig : Signature P.nodeBytes) : Prop :=
  let J := sigLeafJ P O vk msg sig
  let subset := sigSubset P O vk msg sig
  ∃ (t x : Nat) (s : Node P.nodeBytes) (ap : List (Node P.nodeBytes)),
    subset[t]? = some x ∧ sig.forsSk[t]? = some s ∧ sig.forsAuth[t]? = some ap ∧
    ¬ ForsLeafOpened P transcript J t x ∧ s = HF.sk J (t * (2 ^ P.a) + x)

theorem freshMessageEvent_to_claim_buckets (P : Params) (O : Oracles P.nodeBytes) (pkKey vk : Hash32)
    (H : HonestHt P O pkKey) (HF : HonestFors P O pkKey) (honKeyKJ : Nat → Node P.nodeBytes)
    (transcript : List (SignRecord P.nodeBytes)) (msg : CtxMsg) (sig : Signature P.nodeBytes)
    (hEv : FreshMessageEvent P O pkKey vk H HF honKeyKJ transcript msg sig) :
    let mu := sigMu P O vk msg sig
    let J  := sigLeafJ P O vk msg sig
    let subset := sigSubset P O vk msg sig
    UnifiedMergeEvent P O pkKey vk H HF honKeyKJ transcript msg sig
    ∨ HtHasWotsPreimage P O pkKey H transcript sig.htWots sig.htAuth P.d 0 J
        (honCommit P O pkKey HF honKeyKJ J) (sigCommit P O pkKey vk msg sig)
    ∨ ForsUnopenedEvent P O pkKey vk HF transcript msg sig
    ∨ (∃ rec ∈ transcript, rec.mu = mu ∧ rec.msg ≠ msg)
    ∨ ((∀ rec ∈ transcript, rec.mu ≠ mu) ∧ ForsSubsetCovered P transcript J subset ∧
        sig.keyKJ = honKeyKJ J) := by
  rcases hEv with hHt | hCom | hFors | hMu | hCov
  · rcases htEventSplit_decompose P O pkKey H transcript sig.htWots sig.htAuth P.d 0 _ _ _ hHt with hm | hp
    · exact Or.inl (Or.inl hm)
    · exact Or.inr (Or.inl hp)
  · exact Or.inl (Or.inr (Or.inl hCom))
  · rcases hFors with ⟨t, x, s, ap, h1, h2, h3, hLeaf | hClimb | hUnop⟩
    · exact Or.inl (Or.inr (Or.inr ⟨t, x, s, ap, h1, h2, h3, Or.inl hLeaf⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨t, x, s, ap, h1, h2, h3, Or.inr hClimb⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨t, x, s, ap, h1, h2, h3, hUnop⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hMu)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hCov)))

/-- **Theorem 1 (Concrete standard-model EU-CMA game-hop & Lemma 1 wiring — exact 8-term sum!):**
    Given ANY execution space `Ω` of BLINCS (`0x58` or `0x59`) where:
    - Game 0 → Game 1 replaces `PRF` (cost `ε_prf`, supplied as `hHop1`);
    - Game 1 → Game 2 replaces `PRF_salt` (cost `ε_prf_salt`, supplied as `hHop2`);
    - In Game 2, every winning EU-CMA execution satisfies `ValidTranscript`, `VerifySpec`, and
      freshness (`∀ rec ∈ T, rec.msg ≠ msg*`), so our Lean-proved
      `blincs_fresh_message_classification` (Lemma 1) + `freshMessageEvent_to_claim_buckets`
      covers `WinG2` by the 5 `WinG2`-scoped Claim buckets (Claims 3–7 of Theorem 1):
        - Claim 3 (`m-etcr`): `WinG2 ∧ MsgTarget` (`≤ ε_metcr`),
        - Claim 4 (`u-tsr`): `WinG2 ∧ SubsetCover ∧ keyKJ = honKeyKJ J` (`≤ ε_utsr`),
        - Claim 5 (`sm-tcr`): `WinG2 ∧ UnifiedMergeEvent` (`≤ ε_smtcr`, one unified hypothesis
          covering HT + `H_COMMIT_NODE` + FORS merges),
        - Claim 6 (`sm-ud`/`sm-ow`): `WinG2 ∧ HtHasWotsPreimage` (`≤ (w - 2) · ε_smud + ε_smow`),
        - Claim 7 (`sm-ow-open`): `WinG2 ∧ ForsUnopenedEvent` (`≤ ε_smow_open`),
    then `Pr[Win_G0]` is bounded by Theorem 1's 8-term sum!
    (Scope note: the 2 PRF game-hop costs and 5 Claim bounds are supplied as hypotheses; this
    theorem certifies the exact algebraic wiring from Lemma 1's cover to Theorem 1's 8-term bound,
    with each claim scoped to winning traces `WinG2 ω` so `VerifySpec` holds on every event.) -/
theorem theorem1_euf_cma_bound
    (P : Params) (hDpos : 0 < P.d)
    {Ω : Type} (PS : ProbSpace Ω)
    (O : Ω → Oracles P.nodeBytes)
    (pkKey vk : Ω → Hash32)
    (H : (ω : Ω) → HonestHt P (O ω) (pkKey ω))
    (HF : (ω : Ω) → HonestFors P (O ω) (pkKey ω))
    (honKeyKJ : (ω : Ω) → Nat → Node P.nodeBytes)
    (transcript : Ω → List (SignRecord P.nodeBytes))
    (msg : Ω → CtxMsg)
    (sig : Ω → Signature P.nodeBytes)
    (WinG0 WinG1 WinG2 : Ω → Prop)
    (epsPrf epsPrfSalt epsMetcr epsUtsr epsSmtcr epsSmud epsSmow epsSmowOpen : NNRat)
    -- 2 PRF game hops (Game 0 → Game 1 → Game 2)
    (hHop1 : PS.Pr WinG0 ≤ PS.Pr WinG1 + epsPrf)
    (hHop2 : PS.Pr WinG1 ≤ PS.Pr WinG2 + epsPrfSalt)
    -- Soundness of Game 2 winning condition (feeds directly into Lean-proved Lemma 1!)
    (hG2Sound : ∀ ω, WinG2 ω →
      ValidTranscript P (O ω) (pkKey ω) (vk ω) (H ω) (HF ω) (honKeyKJ ω) (transcript ω) ∧
      VerifySpec P (O ω) (pkKey ω) (vk ω) ((H ω).treeRoot (P.d - 1) 0) (msg ω) (sig ω) ∧
      (∀ rec ∈ transcript ω, rec.msg ≠ msg ω))
    -- 5 WinG2-scoped Claim bounds (Claims 3–7 of Theorem 1, with unified single `epsSmtcr`!)
    (hClaim5_merge : PS.Pr (fun ω => WinG2 ω ∧
      UnifiedMergeEvent P (O ω) (pkKey ω) (vk ω) (H ω) (HF ω) (honKeyKJ ω)
        (transcript ω) (msg ω) (sig ω)) ≤ epsSmtcr)
    (hClaim6_wots : PS.Pr (fun ω => WinG2 ω ∧
      HtHasWotsPreimage P (O ω) (pkKey ω) (H ω) (transcript ω) (sig ω).htWots (sig ω).htAuth P.d 0
        (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω))
        (honCommit P (O ω) (pkKey ω) (HF ω) (honKeyKJ ω) (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω)))
        (sigCommit P (O ω) (pkKey ω) (vk ω) (msg ω) (sig ω)))
      ≤ NNRat.mulNat (P.w - 2) epsSmud + epsSmow)
    (hClaim7_fors : PS.Pr (fun ω => WinG2 ω ∧
      ForsUnopenedEvent P (O ω) (pkKey ω) (vk ω) (HF ω) (transcript ω) (msg ω) (sig ω)) ≤ epsSmowOpen)
    (hClaim3 : PS.Pr (fun ω => WinG2 ω ∧
      ∃ rec ∈ transcript ω, rec.mu = sigMu P (O ω) (vk ω) (msg ω) (sig ω) ∧ rec.msg ≠ msg ω) ≤ epsMetcr)
    (hClaim4 : PS.Pr (fun ω => WinG2 ω ∧
      (∀ rec ∈ transcript ω, rec.mu ≠ sigMu P (O ω) (vk ω) (msg ω) (sig ω)) ∧
      ForsSubsetCovered P (transcript ω) (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω))
        (sigSubset P (O ω) (vk ω) (msg ω) (sig ω)) ∧
      (sig ω).keyKJ = honKeyKJ ω (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω))) ≤ epsUtsr) :
    PS.Pr WinG0 ≤
      ((((epsSmtcr + ((NNRat.mulNat (P.w - 2) epsSmud + epsSmow) +
        (epsSmowOpen + (epsMetcr + epsUtsr)))) + epsPrfSalt) + epsPrf)) := by
  have hWinToBuckets : ∀ ω, WinG2 ω →
      (WinG2 ω ∧ UnifiedMergeEvent P (O ω) (pkKey ω) (vk ω) (H ω) (HF ω) (honKeyKJ ω)
          (transcript ω) (msg ω) (sig ω))
      ∨ (WinG2 ω ∧ HtHasWotsPreimage P (O ω) (pkKey ω) (H ω) (transcript ω) (sig ω).htWots (sig ω).htAuth P.d 0
          (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω))
          (honCommit P (O ω) (pkKey ω) (HF ω) (honKeyKJ ω) (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω)))
          (sigCommit P (O ω) (pkKey ω) (vk ω) (msg ω) (sig ω)))
      ∨ (WinG2 ω ∧ ForsUnopenedEvent P (O ω) (pkKey ω) (vk ω) (HF ω) (transcript ω) (msg ω) (sig ω))
      ∨ (WinG2 ω ∧ ∃ rec ∈ transcript ω, rec.mu = sigMu P (O ω) (vk ω) (msg ω) (sig ω) ∧ rec.msg ≠ msg ω)
      ∨ (WinG2 ω ∧ (∀ rec ∈ transcript ω, rec.mu ≠ sigMu P (O ω) (vk ω) (msg ω) (sig ω)) ∧
         ForsSubsetCovered P (transcript ω) (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω))
           (sigSubset P (O ω) (vk ω) (msg ω) (sig ω)) ∧
         (sig ω).keyKJ = honKeyKJ ω (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω))) := by
    intro ω hW
    rcases hG2Sound ω hW with ⟨hT, hV, hF⟩
    have hb := freshMessageEvent_to_claim_buckets P (O ω) (pkKey ω) (vk ω) (H ω) (HF ω) (honKeyKJ ω)
      (transcript ω) (msg ω) (sig ω)
      (blincs_fresh_message_classification P (O ω) (pkKey ω) (vk ω) (H ω) (HF ω) (honKeyKJ ω)
        hDpos (transcript ω) hT (msg ω) (sig ω) hV hF)
    rcases hb with h1 | h2 | h3 | h4 | h5
    · exact Or.inl ⟨hW, h1⟩
    · exact Or.inr (Or.inl ⟨hW, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hW, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hW, h4⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hW, h5⟩)))
  have hG2_le : PS.Pr WinG2 ≤
      epsSmtcr + ((NNRat.mulNat (P.w - 2) epsSmud + epsSmow) +
        (epsSmowOpen + (epsMetcr + epsUtsr))) := by
    have hM := PS.mono WinG2 _ hWinToBuckets
    have hU := prob_union5_le PS
      (fun ω => WinG2 ω ∧ UnifiedMergeEvent P (O ω) (pkKey ω) (vk ω) (H ω) (HF ω) (honKeyKJ ω)
        (transcript ω) (msg ω) (sig ω))
      (fun ω => WinG2 ω ∧ HtHasWotsPreimage P (O ω) (pkKey ω) (H ω) (transcript ω) (sig ω).htWots (sig ω).htAuth P.d 0
        (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω))
        (honCommit P (O ω) (pkKey ω) (HF ω) (honKeyKJ ω) (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω)))
        (sigCommit P (O ω) (pkKey ω) (vk ω) (msg ω) (sig ω)))
      (fun ω => WinG2 ω ∧ ForsUnopenedEvent P (O ω) (pkKey ω) (vk ω) (HF ω) (transcript ω) (msg ω) (sig ω))
      (fun ω => WinG2 ω ∧ ∃ rec ∈ transcript ω, rec.mu = sigMu P (O ω) (vk ω) (msg ω) (sig ω) ∧ rec.msg ≠ msg ω)
      (fun ω => WinG2 ω ∧ (∀ rec ∈ transcript ω, rec.mu ≠ sigMu P (O ω) (vk ω) (msg ω) (sig ω)) ∧
        ForsSubsetCovered P (transcript ω) (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω))
          (sigSubset P (O ω) (vk ω) (msg ω) (sig ω)) ∧
        (sig ω).keyKJ = honKeyKJ ω (sigLeafJ P (O ω) (vk ω) (msg ω) (sig ω)))
    have hSum := NNRat.add_le_add hClaim5_merge
      (NNRat.add_le_add hClaim6_wots
        (NNRat.add_le_add hClaim7_fors
          (NNRat.add_le_add hClaim3 hClaim4)))
    exact NNRat.le_trans hM (NNRat.le_trans hU hSum)
  exact NNRat.le_trans hHop1
    (NNRat.add_le_add_right epsPrf
      (NNRat.le_trans hHop2 (NNRat.add_le_add_right epsPrfSalt hG2_le)))

end BlincsHC16
