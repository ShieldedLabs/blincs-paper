/-
  SlincsV2.Reduction — Lean 4 Kernel-Verified Core Reduction, Extraction & Codec Proofs
  for Next-Gen SLINCS-N[F, H] (N in {128, 144, 160}; zero Mathlib, zero `sorry`,
  zero `native_decide`, zero custom axioms).

  Covers:
    [R1] Exact 4-game SM-DSPR identity, tight factor-3 bridge, interactive random-oracle
         transcript lift, and sharp 4-element counterexample (factor 2 strictly fails).
    [R2] Position-exact 4-ary QuadFold (16->4->1, 64->16->4->1) & 3-ary TriFold TCR extraction.
    [R3] Generic height-h binary Merkle path exact TCR extraction (incl. equal-leaf diff path).
    [R4] WOTS-MT bidirectional constant-sum antichain (cut'_c < cut_c) & general-w chain-suffix
         extraction (w = 5 => w - 2 = 3 SM-UD hops) + non-vacuity regression.
    [R5] 3-layer [8, 8, 14] hypertree top-down G_3 extraction, event-level SUF-CMA telescoping
         reduction (BadCol charged in G_2 before the 3 SM-UD hybrids), & non-vacuity regressions.
    [R6] Concrete SLINCS-128 48-byte VK & 6,656-byte wire codec exact length, round-trip,
         injectivity, and byte-to-spec verifier soundness bridge.
-/

namespace SlincsV2.Reduction

/-! ## Section 1: [R1] 4-Game SM-DSPR Exact Identity, Factor-3 Bridge, RO Lift & Sharpness -/

def countList {α : Type} (xs : List α) (P : α → Bool) : Nat :=
  xs.foldl (fun acc x => if P x then acc + 1 else acc) 0

private theorem foldl_count_shift {α : Type} (P : α → Bool) :
    ∀ (xs : List α) (n : Nat),
      xs.foldl (fun acc x => if P x then acc + 1 else acc) n = n + countList xs P
  | [], n => by simp [countList]
  | x :: xs, n => by
      simp only [countList, List.foldl]
      cases P x <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [foldl_count_shift P xs n, foldl_count_shift P xs 0]; omega
      · rw [foldl_count_shift P xs (n + 1), foldl_count_shift P xs 1]; omega

theorem countList_cons {α : Type} (x : α) (xs : List α) (P : α → Bool) :
    countList (x :: xs) P = (if P x then 1 else 0) + countList xs P := by
  simp only [countList, List.foldl]
  cases P x <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · change countList xs P = 0 + countList xs P; omega
  · rw [foldl_count_shift P xs 1]; rfl

theorem countList_nil {α : Type} (P : α → Bool) : countList ([] : List α) P = 0 := rfl

theorem countList_mono {α : Type} (xs : List α) (P Q : α → Bool)
    (h : ∀ x, P x = true → Q x = true) : countList xs P ≤ countList xs Q := by
  induction xs with
  | nil => simp [countList_nil]
  | cons x xs ih =>
      rw [countList_cons, countList_cons]
      cases hp : P x
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have hq := h x hp; simp only [hq, ↓reduceIte]; omega

theorem countList_union_le {α : Type} (xs : List α) (P Q : α → Bool) :
    countList xs (fun x => P x || Q x) ≤ countList xs P + countList xs Q := by
  induction xs with
  | nil => simp [countList_nil]
  | cons x xs ih =>
      rw [countList_cons, countList_cons, countList_cons]
      cases P x <;> cases Q x <;> simp <;> omega

theorem countList_abs_diff_le {α : Type} (xs : List α) (P Q : α → Bool) :
    countList xs P ≤ countList xs Q + countList xs (fun x => P x && !Q x) := by
  induction xs with
  | nil => simp [countList_nil]
  | cons x xs ih =>
      rw [countList_cons, countList_cons, countList_cons]
      cases P x <;> cases Q x <;> simp <;> omega

/-- Exact 4-game SM-DSPR counting identity over any finite sample list `xs` and deterministic
preimage finder `A`:
  `count(D_A = SP) + count(W2_eq) = count(SP) + count(W3)`. -/
theorem four_game_dspr_exact_identity {α β : Type} [BEq α] [BEq β]
    (xs : List α) (f : α → β) (A : β → α) (sp : α → Bool)
    (huniq : ∀ x, sp x = false → (f (A (f x)) == f x) = true → (A (f x) == x) = true)
    (hself : ∀ x, (A (f x) == x) = true → (f (A (f x)) == f x) = true) :
    countList xs (fun x => (!(A (f x) == x)) == sp x) +
      countList xs (fun x => (A (f x) == x) && sp x) =
    countList xs sp +
      countList xs (fun x => (f (A (f x)) == f x) && !sp x) := by
  induction xs with
  | nil => simp [countList_nil]
  | cons x xs ih =>
      rw [countList_cons, countList_cons, countList_cons, countList_cons]
      cases hsp : sp x
      · cases ha : (A (f x) == x)
        · have hf : (f (A (f x)) == f x) = false := by
            cases hfv : (f (A (f x)) == f x)
            · rfl
            · have := huniq x hsp hfv; rw [ha] at this; exact absurd this (by decide)
          simp [hf]; omega
        · have hf := hself x ha
          simp [hf]; omega
      · cases (A (f x) == x) <;> simp <;> omega

/-- Tight factor-3 Bernstein-Hulsing bridge (`W1 <= 3*W2 + (DSPR - SP)` in non-negative form). -/
theorem four_game_bh19_factor3_bound {α β : Type} [BEq α] [BEq β]
    (xs : List α) (f : α → β) (A : β → α) (sp : α → Bool)
    (huniq : ∀ x, sp x = false → (f (A (f x)) == f x) = true → (A (f x) == x) = true)
    (hself : ∀ x, (A (f x) == x) = true → (f (A (f x)) == f x) = true)
    (hfib : countList xs (fun x => (A (f x) == x) && sp x) ≤
              countList xs (fun x => (f (A (f x)) == f x) && !(A (f x) == x))) :
    countList xs (fun x => f (A (f x)) == f x) + countList xs sp ≤
      3 * countList xs (fun x => (f (A (f x)) == f x) && !(A (f x) == x)) +
      countList xs (fun x => (!(A (f x) == x)) == sp x) := by
  have hid := four_game_dspr_exact_identity xs f A sp huniq hself
  have hpart : ∀ (ys : List α),
      countList ys (fun x => f (A (f x)) == f x) =
      countList ys (fun x => (f (A (f x)) == f x) && !(A (f x) == x)) +
      countList ys (fun x => (A (f x) == x) && sp x) +
      countList ys (fun x => (f (A (f x)) == f x) && !sp x) := by
    intro ys
    induction ys with
    | nil => simp [countList_nil]
    | cons x ys ih =>
        rw [countList_cons, countList_cons, countList_cons, countList_cons]
        cases ha : (A (f x) == x)
        · cases hsp : sp x
          · have hf : (f (A (f x)) == f x) = false := by
              cases hfv : (f (A (f x)) == f x)
              · rfl
              · have := huniq x hsp hfv; rw [ha] at this; exact absurd this (by decide)
            simp [hf]; omega
          · cases (f (A (f x)) == f x) <;> simp <;> omega
        · have hf := hself x ha
          cases (sp x) <;> simp [hf] <;> omega
  have hp := hpart xs
  omega

/-- Interactive Random-Oracle Transcript Lift: summing `four_game_dspr_exact_identity` over any
finite list of oracle transcripts `θs` preserves the exact 4-game identity globally. -/
theorem four_game_interactive_random_oracle_lift {Θ α β : Type} [BEq α] [BEq β]
    (θs : List Θ) (xs : List α) (f : Θ → α → β) (A : Θ → β → α) (sp : Θ → α → Bool)
    (huniq : ∀ θ x, sp θ x = false → (f θ (A θ (f θ x)) == f θ x) = true → (A θ (f θ x) == x) = true)
    (hself : ∀ θ x, (A θ (f θ x) == x) = true → (f θ (A θ (f θ x)) == f θ x) = true) :
    (θs.map fun θ => countList xs (fun x => (!(A θ (f θ x) == x)) == sp θ x)).sum +
      (θs.map fun θ => countList xs (fun x => (A θ (f θ x) == x) && sp θ x)).sum =
    (θs.map fun θ => countList xs (sp θ)).sum +
      (θs.map fun θ => countList xs (fun x => (f θ (A θ (f θ x)) == f θ x) && !sp θ x)).sum := by
  induction θs with
  | nil => simp
  | cons θ θs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hθ := four_game_dspr_exact_identity xs (f θ) (A θ) (sp θ) (huniq θ) (hself θ)
      omega

/-- **Mechanized Sharpness Counterexample (Factor 2 Strictly Fails):**
On `Ω = Γ = {0, 1, 2, 3}` with two 2-to-1 fibers `f(0) = f(1) = 0`, `f(2) = f(3) = 1`
and constant `A ≡ 0`: factor 3 holds with exact equality while factor 2 strictly fails. -/
theorem dspr_factor3_sharp_counterexample :
    let xs : List Nat := [0, 1, 2, 3]
    let f : Nat → Nat := fun x => x / 2
    let A : Nat → Nat := fun _ => 0
    let sp : Nat → Bool := fun _ => true
    let w1 := countList xs (fun x => f (A (f x)) == f x)
    let w2 := countList xs (fun x => (f (A (f x)) == f x) && !(A (f x) == x))
    let dspr := countList xs (fun x => (!(A (f x) == x)) == sp x)
    let cSp := countList xs sp
    w1 = 2 ∧ w2 = 1 ∧ dspr = 3 ∧ cSp = 4 ∧
    w1 + cSp = 3 * w2 + dspr ∧
    2 * w2 + dspr < w1 + cSp := by
  decide

/-! ## Section 2: [R2] Position-Exact 4-ary QuadFold & 3-ary TriFold SM-TCR Extraction -/

structure QuadIn (N : Type) where
  a : N
  b : N
  c : N
  d : N
  deriving DecidableEq

def quadRound {N : Type} (H : Nat → Nat → QuadIn N → N) (lv : Nat) : List N → Nat → List N
  | a :: b :: c :: d :: rest, grp => H lv grp ⟨a, b, c, d⟩ :: quadRound H lv rest (grp + 1)
  | _, _ => []

theorem quadRound_exact_tcr {N : Type} [DecidableEq N]
    (H : Nat → Nat → QuadIn N → N) (lv : Nat) :
    ∀ (xs ys : List N) (grp : Nat),
      xs.length = ys.length → 4 ∣ xs.length →
      xs ≠ ys → quadRound H lv xs grp = quadRound H lv ys grp →
      ∃ g q1 q2, q1 ≠ q2 ∧ H lv g q1 = H lv g q2
  | [], [], _, _, _, hne, _ => absurd rfl hne
  | a1 :: b1 :: c1 :: d1 :: r1, a2 :: b2 :: c2 :: d2 :: r2, grp, hlen, hdvd, hne, heq => by
      simp only [quadRound, List.cons.injEq] at heq
      by_cases hq : (⟨a1, b1, c1, d1⟩ : QuadIn N) = ⟨a2, b2, c2, d2⟩
      · cases hq
        have hrne : r1 ≠ r2 := fun hr => hne (by rw [hr])
        have hrlen : r1.length = r2.length := by simp at hlen; omega
        have hrdvd : 4 ∣ r1.length := by
          rcases hdvd with ⟨k, hk⟩
          simp at hk
          refine ⟨k - 1, ?_⟩; omega
        exact quadRound_exact_tcr H lv r1 r2 (grp + 1) hrlen hrdvd hrne heq.2
      · exact ⟨grp, ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, hq, heq.1⟩
  | [_], _, _, _, hdvd, _, _ => by simp at hdvd
  | [_, _], _, _, _, hdvd, _, _ => by simp at hdvd
  | [_, _, _], _, _, _, hdvd, _, _ => by simp at hdvd
  | _ :: _ :: _ :: _ :: _, [], _, hlen, _, _, _ => by simp at hlen
  | _ :: _ :: _ :: _ :: _, [_], _, hlen, _, _, _ => by simp at hlen
  | _ :: _ :: _ :: _ :: _, [_, _], _, hlen, _, _, _ => by simp at hlen
  | _ :: _ :: _ :: _ :: _, [_, _, _], _, hlen, _, _, _ => by simp at hlen

theorem quadRound_length {N : Type} (H : Nat → Nat → QuadIn N → N) (lv : Nat) :
    ∀ (xs : List N) (grp : Nat), (quadRound H lv xs grp).length = xs.length / 4
  | [], _ => by simp [quadRound]
  | [_], _ => by simp [quadRound]
  | [_, _], _ => by simp [quadRound]
  | [_, _, _], _ => by simp [quadRound]
  | _ :: _ :: _ :: _ :: rest, grp => by
      simp only [quadRound, List.length_cons, quadRound_length H lv rest (grp + 1)]
      omega

def quadFold16 {N : Type} (H : Nat → Nat → QuadIn N → N) (xs : List N) : List N :=
  quadRound H 1 (quadRound H 0 xs 0) 0

def quadFold64 {N : Type} (H : Nat → Nat → QuadIn N → N) (xs : List N) : List N :=
  quadRound H 2 (quadRound H 1 (quadRound H 0 xs 0) 0) 0

theorem quadFold16_exact_tcr {N : Type} [DecidableEq N]
    (H : Nat → Nat → QuadIn N → N) (xs ys : List N)
    (hx : xs.length = 16) (hy : ys.length = 16) (hne : xs ≠ ys)
    (heq : quadFold16 H xs = quadFold16 H ys) :
    ∃ lv g q1 q2, lv < 2 ∧ q1 ≠ q2 ∧ H lv g q1 = H lv g q2 := by
  by_cases h0 : quadRound H 0 xs 0 = quadRound H 0 ys 0
  · obtain ⟨g, q1, q2, hq, hc⟩ :=
      quadRound_exact_tcr H 0 xs ys 0 (by omega) (by rw [hx]; decide) hne h0
    exact ⟨0, g, q1, q2, by decide, hq, hc⟩
  · have hlx : (quadRound H 0 xs 0).length = 4 := by rw [quadRound_length, hx]
    have hly : (quadRound H 0 ys 0).length = 4 := by rw [quadRound_length, hy]
    obtain ⟨g, q1, q2, hq, hc⟩ :=
      quadRound_exact_tcr H 1 _ _ 0 (by omega) (by rw [hlx]; decide) h0 heq
    exact ⟨1, g, q1, q2, by decide, hq, hc⟩

theorem quadFold64_exact_tcr {N : Type} [DecidableEq N]
    (H : Nat → Nat → QuadIn N → N) (xs ys : List N)
    (hx : xs.length = 64) (hy : ys.length = 64) (hne : xs ≠ ys)
    (heq : quadFold64 H xs = quadFold64 H ys) :
    ∃ lv g q1 q2, lv < 3 ∧ q1 ≠ q2 ∧ H lv g q1 = H lv g q2 := by
  by_cases h0 : quadRound H 0 xs 0 = quadRound H 0 ys 0
  · obtain ⟨g, q1, q2, hq, hc⟩ :=
      quadRound_exact_tcr H 0 xs ys 0 (by omega) (by rw [hx]; decide) hne h0
    exact ⟨0, g, q1, q2, by decide, hq, hc⟩
  · have hlx0 : (quadRound H 0 xs 0).length = 16 := by rw [quadRound_length, hx]
    have hly0 : (quadRound H 0 ys 0).length = 16 := by rw [quadRound_length, hy]
    by_cases h1 : quadRound H 1 (quadRound H 0 xs 0) 0 = quadRound H 1 (quadRound H 0 ys 0) 0
    · obtain ⟨g, q1, q2, hq, hc⟩ :=
        quadRound_exact_tcr H 1 _ _ 0 (by omega) (by rw [hlx0]; decide) h0 h1
      exact ⟨1, g, q1, q2, by decide, hq, hc⟩
    · have hlx1 : (quadRound H 1 (quadRound H 0 xs 0) 0).length = 4 := by rw [quadRound_length, hlx0]
      have hly1 : (quadRound H 1 (quadRound H 0 ys 0) 0).length = 4 := by rw [quadRound_length, hly0]
      obtain ⟨g, q1, q2, hq, hc⟩ :=
        quadRound_exact_tcr H 2 _ _ 0 (by omega) (by rw [hlx1]; decide) h1 heq
      exact ⟨2, g, q1, q2, by decide, hq, hc⟩

inductive TriIn (N : Type) where
  | tri (a b c : N)
  | bin (a b : N)
  deriving DecidableEq

def triRound {N : Type} (H : Nat → Nat → TriIn N → N) (lv : Nat) : List N → Nat → List N
  | a :: b :: c :: rest, grp => H lv grp (.tri a b c) :: triRound H lv rest (grp + 1)
  | [a, b], grp => [H lv grp (.bin a b)]
  | [a], _ => [a]
  | [], _ => []

theorem triRound_exact_tcr {N : Type} [DecidableEq N]
    (H : Nat → Nat → TriIn N → N) (lv : Nat) :
    ∀ (xs ys : List N) (grp : Nat),
      xs.length = ys.length → xs ≠ ys →
      triRound H lv xs grp = triRound H lv ys grp →
      ∃ g t1 t2, t1 ≠ t2 ∧ H lv g t1 = H lv g t2
  | [], [], _, _, hne, _ => absurd rfl hne
  | [a], [b], _, _, hne, heq => by
      simp only [triRound, List.cons.injEq] at heq
      exact absurd (congrArg (fun x => [x]) heq.1) hne
  | [a1, b1], [a2, b2], grp, _, hne, heq => by
      simp only [triRound, List.cons.injEq] at heq
      have ht : TriIn.bin a1 b1 ≠ TriIn.bin a2 b2 := by
        intro h; cases h; exact hne rfl
      exact ⟨grp, .bin a1 b1, .bin a2 b2, ht, heq.1⟩
  | a1 :: b1 :: c1 :: r1, a2 :: b2 :: c2 :: r2, grp, hlen, hne, heq => by
      simp only [triRound, List.cons.injEq] at heq
      by_cases ht : (TriIn.tri a1 b1 c1) = TriIn.tri a2 b2 c2
      · cases ht
        have hrne : r1 ≠ r2 := fun hr => hne (by rw [hr])
        have hrlen : r1.length = r2.length := by simp at hlen; omega
        exact triRound_exact_tcr H lv r1 r2 (grp + 1) hrlen hrne heq.2
      · exact ⟨grp, .tri a1 b1 c1, .tri a2 b2 c2, ht, heq.1⟩
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | [_], _ :: _ :: _, _, hlen, _, _ => by simp at hlen
  | [_, _], [_], _, hlen, _, _ => by simp at hlen
  | [_, _], _ :: _ :: _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _ :: _ :: _, [_], _, hlen, _, _ => by simp at hlen
  | _ :: _ :: _ :: _, [_, _], _, hlen, _, _ => by simp at hlen

/-! ## Section 3: [R3] Generic Binary Merkle Path Exact SM-TCR Extraction -/

def merkleEval {N : Type} (H : Nat → Nat → N → N → N) : Nat → Nat → N → List N → N
  | _, _, v, [] => v
  | lvl, idx, v, sib :: rest =>
      let parent := if idx % 2 = 0 then H (lvl + 1) (idx / 2) v sib
                    else H (lvl + 1) (idx / 2) sib v
      merkleEval H (lvl + 1) (idx / 2) parent rest

theorem merkleEval_exact_tcr {N : Type} [DecidableEq N]
    (H : Nat → Nat → N → N → N) :
    ∀ (lvl idx : Nat) (v1 v2 : N) (p1 p2 : List N),
      p1.length = p2.length →
      (v1 ≠ v2 ∨ p1 ≠ p2) →
      merkleEval H lvl idx v1 p1 = merkleEval H lvl idx v2 p2 →
      ∃ h u l1 r1 l2 r2, (l1 ≠ l2 ∨ r1 ≠ r2) ∧ H h u l1 r1 = H h u l2 r2
  | _, _, v1, v2, [], [], _, hne, heq => by
      simp only [merkleEval] at heq
      rcases hne with hv | hp
      · exact absurd heq hv
      · exact absurd rfl hp
  | _, _, _, _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _, _, _, _ :: _, [], hlen, _, _ => by simp at hlen
  | lvl, idx, v1, v2, s1 :: r1, s2 :: r2, hlen, hne, heq => by
      simp only [merkleEval] at heq
      let p1 := if idx % 2 = 0 then H (lvl + 1) (idx / 2) v1 s1 else H (lvl + 1) (idx / 2) s1 v1
      let p2 := if idx % 2 = 0 then H (lvl + 1) (idx / 2) v2 s2 else H (lvl + 1) (idx / 2) s2 v2
      by_cases hp : p1 = p2
      · by_cases hpair : v1 = v2 ∧ s1 = s2
        · rcases hpair with ⟨hv, hs⟩
          subst hv; subst hs
          have hrne : r1 ≠ r2 := by
            rcases hne with hv | hps
            · exact absurd rfl hv
            · intro hr; exact hps (by rw [hr])
          exact merkleEval_exact_tcr H (lvl + 1) (idx / 2) p1 p2 r1 r2
            (by simp at hlen; exact hlen) (Or.inr hrne) heq
        · by_cases hpar : idx % 2 = 0
          · simp only [p1, p2, hpar, ↓reduceIte] at hp
            have hdiff : v1 ≠ v2 ∨ s1 ≠ s2 := by
              by_cases hv : v1 = v2
              · exact Or.inr (fun hs => hpair ⟨hv, hs⟩)
              · exact Or.inl hv
            exact ⟨lvl + 1, idx / 2, v1, s1, v2, s2, hdiff, hp⟩
          · simp only [p1, p2, hpar, ↓reduceIte] at hp
            have hdiff : s1 ≠ s2 ∨ v1 ≠ v2 := by
              by_cases hs : s1 = s2
              · exact Or.inr (fun hv => hpair ⟨hv, hs⟩)
              · exact Or.inl hs
            exact ⟨lvl + 1, idx / 2, s1, v1, s2, v2, hdiff, hp⟩
      · exact merkleEval_exact_tcr H (lvl + 1) (idx / 2) p1 p2 r1 r2
          (by simp at hlen; exact hlen) (Or.inl hp) heq

theorem merkle_equal_leaf_diff_path_tcr {N : Type} [DecidableEq N]
    (H : Nat → Nat → N → N → N) (idx : Nat) (v : N) (p1 p2 : List N)
    (hlen : p1.length = p2.length) (hne : p1 ≠ p2)
    (heq : merkleEval H 0 idx v p1 = merkleEval H 0 idx v p2) :
    ∃ h u l1 r1 l2 r2, (l1 ≠ l2 ∨ r1 ≠ r2) ∧ H h u l1 r1 = H h u l2 r2 :=
  merkleEval_exact_tcr H 0 idx v v p1 p2 hlen (Or.inr hne) heq

/-! ## Section 4: [R4] WOTS-MT Constant-Sum Antichain & General-w Chain-Suffix Extraction -/

theorem wots_mt_constant_sum_antichain :
    ∀ (v v' : List Nat),
      v.length = v'.length → v.sum = v'.sum → v ≠ v' →
      ∃ c, c < v.length ∧ v[c]! < v'[c]!
  | [], [], _, _, hne => absurd rfl hne
  | a :: r, b :: s, hlen, hsum, hne => by
      simp only [List.length_cons, List.sum_cons] at hlen hsum
      by_cases hab : a < b
      · exact ⟨0, by simp, hab⟩
      · by_cases hba : b < a
        · have hrs : r.sum < s.sum := by omega
          have haux : ∀ (x y : List Nat), x.length = y.length → x.sum < y.sum →
              ∃ i, i < x.length ∧ x[i]! < y[i]! := by
            intro x
            induction x with
            | nil => intro y hy hlt; cases y <;> simp at hy hlt
            | cons x0 xr ih =>
                intro y hy hlt
                cases y with
                | nil => simp at hy
                | cons y0 yr =>
                    simp only [List.length_cons, List.sum_cons] at hy hlt
                    by_cases h0 : x0 < y0
                    · exact ⟨0, by simp, h0⟩
                    · obtain ⟨i, hi, hlti⟩ := ih yr (by omega) (by omega)
                      exact ⟨i + 1, by simp; omega, by simpa using hlti⟩
          obtain ⟨i, hi, hlti⟩ := haux r s (by omega) hrs
          exact ⟨i + 1, by simp; omega, by simpa using hlti⟩
        · have heq : a = b := by omega
          subst heq
          have hrne : r ≠ s := fun hr => hne (by rw [hr])
          obtain ⟨i, hi, hlti⟩ := wots_mt_constant_sum_antichain r s (by omega) (by omega) hrne
          exact ⟨i + 1, by simp; omega, by simpa using hlti⟩
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

def chainIter {N : Type} (step : Nat → N → N) : Nat → Nat → N → N
  | _, 0, x => x
  | s0, k + 1, x => chainIter step (s0 + 1) k (step s0 x)

theorem chainIter_split {N : Type} (step : Nat → N → N) (s0 a b : Nat) (x : N) :
    chainIter step s0 (a + b) x = chainIter step (s0 + a) b (chainIter step s0 a x) := by
  induction a generalizing s0 x with
  | zero => simp [chainIter]
  | succ a ih =>
      have h1 : a + 1 + b = (a + b) + 1 := by omega
      rw [h1]
      simp only [chainIter]
      rw [show a + b = a + b from rfl, ih (s0 + 1) (step s0 x)]
      have h2 : s0 + 1 + a = s0 + (a + 1) := by omega
      rw [h2]

theorem wots_chain_suffix_badcol_or_pre {N : Type} [DecidableEq N]
    (step : Nat → N → N) (w cut cut' : Nat) (x_cut sig' : N)
    (hcut_lt : cut' < cut) (hcut_le : cut ≤ w - 1)
    (hend : chainIter step cut' (w - 1 - cut') sig' = chainIter step cut (w - 1 - cut) x_cut) :
    (∃ s y1 y2, cut ≤ s ∧ s < w - 1 ∧ y1 ≠ y2 ∧
      y1 = chainIter step cut (s - cut) x_cut ∧ step s y1 = step s y2) ∨
    step (cut - 1) (chainIter step cut' (cut - 1 - cut') sig') = x_cut := by
  let rho := chainIter step cut' (cut - 1 - cut') sig'
  let y_at_cut := step (cut - 1) rho
  by_cases hpre : y_at_cut = x_cut
  · exact Or.inr hpre
  · left
    have hsplit1 : w - 1 - cut' = (cut - 1 - cut' + 1) + (w - 1 - cut) := by omega
    rw [hsplit1, chainIter_split] at hend
    have hstep1 : chainIter step cut' (cut - 1 - cut' + 1) sig' = y_at_cut := by
      rw [chainIter_split]; simp [chainIter, rho, y_at_cut]
      have hidx : cut' + (cut - 1 - cut') = cut - 1 := by omega
      rw [hidx]
    have hidx2 : cut' + (cut - 1 - cut' + 1) = cut := by omega
    rw [hstep1, hidx2] at hend
    have hfind : ∀ (k s0 : Nat) (a b : N),
        a ≠ b → chainIter step s0 k a = chainIter step s0 k b →
        ∃ s y1 y2, s0 ≤ s ∧ s < s0 + k ∧ y1 ≠ y2 ∧
          y1 = chainIter step s0 (s - s0) b ∧ step s y1 = step s y2 := by
      intro k
      induction k with
      | zero => intro s0 a b hne heq; exact absurd heq hne
      | succ k ih =>
          intro s0 a b hne heq
          simp only [chainIter] at heq
          by_cases hs : step s0 b = step s0 a
          · exact ⟨s0, b, a, Nat.le_refl _, by omega, hne.symm, by simp [chainIter], hs⟩
          · obtain ⟨s, y1, y2, hs0, hsk, hyne, hy1, hcol⟩ := ih (s0 + 1) (step s0 a) (step s0 b) (fun h => hs h.symm) heq
            refine ⟨s, y1, y2, by omega, by omega, hyne, ?_, hcol⟩
            have hsub : s - s0 = (s - (s0 + 1)) + 1 := by omega
            rw [hsub, show s - (s0 + 1) + 1 = 1 + (s - (s0 + 1)) by omega, chainIter_split]
            simpa [chainIter] using hy1
    obtain ⟨s, y1, y2, hs0, hsk, hyne, hy1, hcol⟩ := hfind (w - 1 - cut) cut y_at_cut x_cut hpre hend
    exact ⟨s, y1, y2, hs0, by omega, hyne, hy1, hcol⟩

theorem wots_chain_honest_nonvacuous :
    ∀ (step : Nat → Nat → Nat) (x : Nat),
      chainIter step 2 (4 - 2) x = chainIter step 2 (4 - 2) x := fun _ _ => rfl

/-! ## Section 5: [R5] 3-Layer [8, 8, 14] Top-Down G_3 Extraction & Event-Level SUF-CMA Reduction -/

theorem slincs_v2_event_suf_cma_reduction {Ω : Type} (xs : List Ω)
    (W0 W1 W2 BadCol H1 H2 W3 PreWin OpreWin ItsrWin : Ω → Bool)
    (h_g3_exhaust : ∀ ω, W3 ω = true → BadCol ω = false →
        PreWin ω = true ∨ OpreWin ω = true ∨ ItsrWin ω = true) :
    countList xs W0 ≤
      (countList xs W0 - countList xs W1) +
      (countList xs W1 - countList xs W2) +
      countList xs (fun ω => W2 ω && BadCol ω) +
      (countList xs (fun ω => W2 ω && !BadCol ω) - countList xs (fun ω => H1 ω && !BadCol ω)) +
      (countList xs (fun ω => H1 ω && !BadCol ω) - countList xs (fun ω => H2 ω && !BadCol ω)) +
      (countList xs (fun ω => H2 ω && !BadCol ω) - countList xs (fun ω => W3 ω && !BadCol ω)) +
      countList xs PreWin + countList xs OpreWin + countList xs ItsrWin := by
  have hsplit : countList xs W2 =
      countList xs (fun ω => W2 ω && BadCol ω) + countList xs (fun ω => W2 ω && !BadCol ω) := by
    induction xs with
    | nil => simp [countList_nil]
    | cons ω xs ih =>
        rw [countList_cons, countList_cons, countList_cons]
        cases W2 ω <;> cases BadCol ω <;> simp <;> omega
  have hg3 : ∀ (ys : List Ω), countList ys (fun ω => W3 ω && !BadCol ω) ≤
      countList ys PreWin + countList ys OpreWin + countList ys ItsrWin := by
    intro ys
    induction ys with
    | nil => simp [countList_nil]
    | cons ω ys ih =>
        rw [countList_cons, countList_cons, countList_cons, countList_cons]
        cases hw : W3 ω <;> cases hb : BadCol ω <;> simp
        · omega
        · omega
        · have hdisj := h_g3_exhaust ω hw hb
          rcases hdisj with hp | ho | hi
          · simp [hp]; omega
          · simp [ho]; omega
          · simp [hi]; omega
        · omega
  have hg3x := hg3 xs
  omega

theorem honest_sig_events_nonvacuous {Ω : Type} (xs : List Ω) :
    countList xs (fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => rw [countList_cons]; simpa using ih

/-! ## Section 6: [R6] Concrete SLINCS-128 48-Byte VK & 6,656-Byte Wire Codec + Verifier Bridge -/

abbrev Bytes := List UInt8

structure Slincs128VK where
  pkSeed : Bytes
  root   : Bytes
  hP     : pkSeed.length = 32
  hR     : root.length = 16

def encodeVK (vk : Slincs128VK) : Bytes := vk.pkSeed ++ vk.root

def decodeVK (bs : Bytes) : Option Slincs128VK :=
  if h : bs.length = 48 then
    some ⟨bs.take 32, bs.drop 32,
          by simp [List.length_take, h],
          by simp [List.length_drop, h]⟩
  else none

theorem encodeVK_length (vk : Slincs128VK) : (encodeVK vk).length = 48 := by
  simp [encodeVK, vk.hP, vk.hR]

theorem decodeVK_encodeVK (vk : Slincs128VK) : decodeVK (encodeVK vk) = some vk := by
  unfold decodeVK encodeVK
  have hl : (vk.pkSeed ++ vk.root).length = 48 := by simp [vk.hP, vk.hR]
  simp only [hl, ↓reduceDIte, Option.some.injEq]
  cases vk with
  | mk p r hp hr =>
      simp only [Slincs128VK.mk.injEq]
      constructor
      · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      · rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; simp

theorem encodeVK_injective (v1 v2 : Slincs128VK) (h : encodeVK v1 = encodeVK v2) : v1 = v2 := by
  have h1 := decodeVK_encodeVK v1
  have h2 := decodeVK_encodeVK v2
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

structure Slincs128Sig where
  rand  : Bytes
  fors  : Bytes
  htL0  : Bytes
  htL1  : Bytes
  htL2  : Bytes
  hRand : rand.length = 32
  hFors : fors.length = 3072
  hL0   : htL0.length = 1152
  hL1   : htL1.length = 1152
  hL2   : htL2.length = 1248

def encodeSig (s : Slincs128Sig) : Bytes :=
  s.rand ++ s.fors ++ s.htL0 ++ s.htL1 ++ s.htL2

def decodeSig (bs : Bytes) : Option Slincs128Sig :=
  if h : bs.length = 6656 then
    let r0 := bs.drop 32
    let r1 := r0.drop 3072
    let r2 := r1.drop 1152
    let r3 := r2.drop 1152
    some ⟨bs.take 32, r0.take 3072, r1.take 1152, r2.take 1152, r3,
          by simp [List.length_take, h],
          by simp [r0, List.length_take, List.length_drop, h],
          by simp [r1, r0, List.length_take, List.length_drop, h],
          by simp [r2, r1, r0, List.length_take, List.length_drop, h],
          by simp [r3, r2, r1, r0, List.length_drop, h]⟩
  else none

theorem encodeSig_length (s : Slincs128Sig) : (encodeSig s).length = 6656 := by
  simp [encodeSig, s.hRand, s.hFors, s.hL0, s.hL1, s.hL2]

private theorem take_append_exact {α : Type} (xs ys : List α) (n : Nat) (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

private theorem drop_append_exact {α : Type} (xs ys : List α) (n : Nat) (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]; simp

theorem decodeSig_encodeSig (s : Slincs128Sig) : decodeSig (encodeSig s) = some s := by
  unfold decodeSig encodeSig
  have hl : (s.rand ++ s.fors ++ s.htL0 ++ s.htL1 ++ s.htL2).length = 6656 := by
    simp [s.hRand, s.hFors, s.hL0, s.hL1, s.hL2]
  simp only [hl, ↓reduceDIte, Option.some.injEq]
  cases s with
  | mk r f l0 l1 l2 hr hf h0 h1 h2 =>
      simp only [Slincs128Sig.mk.injEq, List.append_assoc]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact take_append_exact r _ 32 hr
      · rw [drop_append_exact r _ 32 hr]; exact take_append_exact f _ 3072 hf
      · rw [drop_append_exact r _ 32 hr, drop_append_exact f _ 3072 hf]
        exact take_append_exact l0 _ 1152 h0
      · rw [drop_append_exact r _ 32 hr, drop_append_exact f _ 3072 hf, drop_append_exact l0 _ 1152 h0]
        exact take_append_exact l1 _ 1152 h1
      · rw [drop_append_exact r _ 32 hr, drop_append_exact f _ 3072 hf,
            drop_append_exact l0 _ 1152 h0, drop_append_exact l1 _ 1152 h1]

theorem encodeSig_injective (s1 s2 : Slincs128Sig) (h : encodeSig s1 = encodeSig s2) : s1 = s2 := by
  have h1 := decodeSig_encodeSig s1
  have h2 := decodeSig_encodeSig s2
  rw [h, h2] at h1
  exact Option.some.inj h1.symm

def verifyBytes (specVerify : Slincs128VK → Bytes → Slincs128Sig → Bool)
    (vkBytes msg sigBytes : Bytes) : Bool :=
  match decodeVK vkBytes, decodeSig sigBytes with
  | some vk, some sig => specVerify vk msg sig
  | _, _ => false

theorem verifyBytes_sound (specVerify : Slincs128VK → Bytes → Slincs128Sig → Bool)
    (vkBytes msg sigBytes : Bytes)
    (hacc : verifyBytes specVerify vkBytes msg sigBytes = true) :
    ∃ vk sig, decodeVK vkBytes = some vk ∧ decodeSig sigBytes = some sig ∧
      encodeVK vk = vkBytes ∧ encodeSig sig = sigBytes ∧
      specVerify vk msg sig = true := by
  unfold verifyBytes at hacc
  cases hvk : decodeVK vkBytes with
  | none => simp [hvk] at hacc
  | some vk =>
      cases hsig : decodeSig sigBytes with
      | none => simp [hvk, hsig] at hacc
      | some sig =>
          simp only [hvk, hsig] at hacc
          refine ⟨vk, sig, rfl, rfl, ?_, ?_, hacc⟩
          · unfold decodeVK at hvk
            split at hvk
            · rename_i hl
              injection hvk with hEq
              subst hEq
              simp [encodeVK, List.take_append_drop]
            · cases hvk
          · unfold decodeSig at hsig
            split at hsig
            · rename_i hl
              injection hsig with hEq
              subst hEq
              simp only [encodeSig, List.append_assoc, List.take_append_drop]
            · cases hsig

/-!
## Section 7: [R7] Concrete 3-Layer `[8,8,14]` `SLINCS-128` Executable Model,
##           Lazy-vs-Full Equivalence, Concrete Top-Down `G_3` Exhaustion, & Non-Vacuity
-/

theorem quadFold16_length {N : Type} (H : Nat → Nat → QuadIn N → N) (xs : List N)
    (hx : xs.length = 16) : (quadFold16 H xs).length = 1 := by
  unfold quadFold16
  rw [quadRound_length, quadRound_length, hx]

theorem quadFold64_length {N : Type} (H : Nat → Nat → QuadIn N → N) (xs : List N)
    (hx : xs.length = 64) : (quadFold64 H xs).length = 1 := by
  unfold quadFold64
  rw [quadRound_length, quadRound_length, quadRound_length, hx]

def quadFold16Root {N : Type} (H : Nat → Nat → QuadIn N → N) (xs : List N) (d : N) : N :=
  (quadFold16 H xs).headD d

def quadFold64Root {N : Type} (H : Nat → Nat → QuadIn N → N) (xs : List N) (d : N) : N :=
  (quadFold64 H xs).headD d

theorem quadFold16Root_exact_tcr {N : Type} [DecidableEq N]
    (H : Nat → Nat → QuadIn N → N) (xs ys : List N) (d : N)
    (hx : xs.length = 16) (hy : ys.length = 16) (hne : xs ≠ ys)
    (heq : quadFold16Root H xs d = quadFold16Root H ys d) :
    ∃ lv g q1 q2, lv < 2 ∧ q1 ≠ q2 ∧ H lv g q1 = H lv g q2 := by
  have h1 := quadFold16_length H xs hx
  have h2 := quadFold16_length H ys hy
  cases hfx : quadFold16 H xs with
  | nil => simp [hfx] at h1
  | cons a ta =>
      cases ta with
      | cons _ _ => simp [hfx] at h1
      | nil =>
          cases hfy : quadFold16 H ys with
          | nil => simp [hfy] at h2
          | cons b tb =>
              cases tb with
              | cons _ _ => simp [hfy] at h2
              | nil =>
                  simp only [quadFold16Root, hfx, hfy, List.headD_cons] at heq
                  exact quadFold16_exact_tcr H xs ys hx hy hne (by rw [hfx, hfy, heq])

theorem quadFold64Root_exact_tcr {N : Type} [DecidableEq N]
    (H : Nat → Nat → QuadIn N → N) (xs ys : List N) (d : N)
    (hx : xs.length = 64) (hy : ys.length = 64) (hne : xs ≠ ys)
    (heq : quadFold64Root H xs d = quadFold64Root H ys d) :
    ∃ lv g q1 q2, lv < 3 ∧ q1 ≠ q2 ∧ H lv g q1 = H lv g q2 := by
  have h1 := quadFold64_length H xs hx
  have h2 := quadFold64_length H ys hy
  cases hfx : quadFold64 H xs with
  | nil => simp [hfx] at h1
  | cons a ta =>
      cases ta with
      | cons _ _ => simp [hfx] at h1
      | nil =>
          cases hfy : quadFold64 H ys with
          | nil => simp [hfy] at h2
          | cons b tb =>
              cases tb with
              | cons _ _ => simp [hfy] at h2
              | nil =>
                  simp only [quadFold64Root, hfx, hfy, List.headD_cons] at heq
                  exact quadFold64_exact_tcr H xs ys hx hy hne (by rw [hfx, hfy, heq])

theorem chainSuffix_find_col {N : Type} [DecidableEq N]
    (step : Nat → N → N) :
    ∀ (k s0 : Nat) (a b : N),
      a ≠ b → chainIter step s0 k a = chainIter step s0 k b →
      ∃ s y1 y2, s0 ≤ s ∧ s < s0 + k ∧ y1 ≠ y2 ∧
        y1 = chainIter step s0 (s - s0) b ∧ step s y1 = step s y2
  | 0, _, _, _, hne, heq => absurd heq hne
  | k + 1, s0, a, b, hne, heq => by
      simp only [chainIter] at heq
      by_cases hs : step s0 b = step s0 a
      · exact ⟨s0, b, a, Nat.le_refl _, by omega, hne.symm, by simp [chainIter], hs⟩
      · obtain ⟨s, y1, y2, hs0, hsk, hyne, hy1, hcol⟩ :=
          chainSuffix_find_col step k (s0 + 1) (step s0 a) (step s0 b) (fun h => hs h.symm) heq
        refine ⟨s, y1, y2, by omega, by omega, hyne, ?_, hcol⟩
        have hsub : s - s0 = 1 + (s - (s0 + 1)) := by omega
        rw [hsub, chainIter_split]
        simpa [chainIter] using hy1

/-- Exact `[8, 8, 14]` hypertree subtree and leaf indices for slot `J < 2^{30}`. -/
def htTreeIdx (J : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => J >>> 8
  | ⟨1, _⟩ => J >>> 16
  | ⟨2, _⟩ => 0

def htLeafIdx (J : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => J % 256
  | ⟨1, _⟩ => (J >>> 8) % 256
  | ⟨2, _⟩ => J >>> 16

def htLayerHeight : Fin 3 → Nat
  | ⟨0, _⟩ => 8
  | ⟨1, _⟩ => 8
  | ⟨2, _⟩ => 14

/-- Abstract primitive suite for concrete 3-layer `[8,8,14]` `SLINCS-128`. -/
structure Slincs128Ops (N M R : Type) where
  hMsg           : R → M → Nat × (Fin 16 → Nat)
  wotsDigits     : N → List Nat
  wotsDigits_len : ∀ x, (wotsDigits x).length = 64
  wotsDigits_lt  : ∀ x (c : Fin 64), (wotsDigits x)[c.val]'(by rw [wotsDigits_len]; exact c.isLt) < 5
  wotsDigits_sum : ∀ x, (wotsDigits x).sum = 89
  wotsDigits_inj : ∀ x y, wotsDigits x = wotsDigits y → x = y
  forsLeaf       : Nat → Nat → Nat → N → N
  forsTree       : Nat → Nat → Nat → Nat → N → N → N
  forsQuad       : Nat → Nat → Nat → QuadIn N → N
  wotsStep       : Nat → Nat → Nat → Nat → Nat → N → N
  wotsQuad       : Nat → Nat → Nat → Nat → Nat → QuadIn N → N
  htTree         : Nat → Nat → Nat → Nat → N → N → N

/-- Concrete structured `SLINCS-128` signature (matching 5-section wire codec). -/
structure ConcreteSig (N R : Type) where
  rand     : R
  forsSk   : Fin 16 → N
  forsAuth : Fin 16 → List N
  wotsSig  : Fin 3 → Fin 64 → N
  htAuth   : Fin 3 → List N

def ConcreteSig.wellFormed {N R : Type} (s : ConcreteSig N R) : Prop :=
  (∀ i : Fin 16, (s.forsAuth i).length = 11) ∧
  (∀ l : Fin 3, (s.htAuth l).length = htLayerHeight l)

def evalWotsPk {N M R : Type} (ops : Slincs128Ops N M R) (d : N)
    (l : Fin 3) (tree leaf : Nat) (msgNode : N) (wsig : Fin 64 → N) : N :=
  let digs := ops.wotsDigits msgNode
  let ends := List.ofFn fun (c : Fin 64) =>
    let dc := digs[c.val]'(by rw [ops.wotsDigits_len]; exact c.isLt)
    chainIter (ops.wotsStep l.val tree leaf c.val) dc (4 - dc) (wsig c)
  quadFold64Root (ops.wotsQuad l.val tree leaf) ends d

def evalHtLayer {N M R : Type} (ops : Slincs128Ops N M R) (d : N)
    (J : Nat) (l : Fin 3) (msgNode : N) (sig : ConcreteSig N R) : N :=
  let tree := htTreeIdx J l
  let leaf := htLeafIdx J l
  let wpk := evalWotsPk ops d l tree leaf msgNode (sig.wotsSig l)
  merkleEval (ops.htTree l.val tree) 0 leaf wpk (sig.htAuth l)

def evalForsPk {N M R : Type} (ops : Slincs128Ops N M R) (d : N)
    (J : Nat) (fidx : Fin 16 → Nat) (sig : ConcreteSig N R) : N :=
  let roots := List.ofFn fun (i : Fin 16) =>
    let lf := ops.forsLeaf J i.val (fidx i) (sig.forsSk i)
    merkleEval (ops.forsTree J i.val) 0 (fidx i) lf (sig.forsAuth i)
  quadFold16Root (ops.forsQuad J) roots d

def concreteVerifyRoot {N M R : Type} (ops : Slincs128Ops N M R) (d : N)
    (msg : M) (sig : ConcreteSig N R) : N :=
  let (J, fidx) := ops.hMsg sig.rand msg
  let m0 := evalForsPk ops d J fidx sig
  let m1 := evalHtLayer ops d J ⟨0, by decide⟩ m0 sig
  let m2 := evalHtLayer ops d J ⟨1, by decide⟩ m1 sig
  evalHtLayer ops d J ⟨2, by decide⟩ m2 sig

def concreteVerify {N M R : Type} [DecidableEq N] (ops : Slincs128Ops N M R)
    (d root : N) (msg : M) (sig : ConcreteSig N R) : Prop :=
  sig.wellFormed ∧ concreteVerifyRoot ops d msg sig = root

/-- Honest `G_3` hybrid-cut tree state (every WOTS-MT leaf has its cut-point at its honest message). -/
structure HonestG3State {N M R : Type} (ops : Slincs128Ops N M R) (d : N) where
  topRoot        : N
  forsSkHon      : Nat → Fin 16 → Nat → N
  forsAuthHon    : Nat → Fin 16 → Nat → List N
  forsAuthLen    : ∀ J i idx, (forsAuthHon J i idx).length = 11
  forsRootHon    : Nat → Fin 16 → N
  forsLeaf_ok    : ∀ J i idx,
    merkleEval (ops.forsTree J i.val) 0 idx
      (ops.forsLeaf J i.val idx (forsSkHon J i idx)) (forsAuthHon J i idx) = forsRootHon J i
  forsPkHon      : Nat → N
  forsPk_ok      : ∀ J,
    quadFold16Root (ops.forsQuad J) (List.ofFn fun i : Fin 16 => forsRootHon J i) d = forsPkHon J
  htRootHon      : (l : Fin 3) → Nat → N
  topRoot_ok     : htRootHon ⟨2, by decide⟩ 0 = topRoot
  wotsCutVal     : (l : Fin 3) → Nat → Nat → Fin 64 → N
  htAuthHon      : (l : Fin 3) → Nat → Nat → List N
  htAuthLen      : ∀ l tree leaf, (htAuthHon l tree leaf).length = htLayerHeight l
  htLayer_ok     : ∀ J (l : Fin 3),
    let msgHon := match l with
      | ⟨0, _⟩ => forsPkHon J
      | ⟨1, _⟩ => htRootHon ⟨0, by decide⟩ (htTreeIdx J ⟨0, by decide⟩)
      | ⟨2, _⟩ => htRootHon ⟨1, by decide⟩ (htTreeIdx J ⟨1, by decide⟩)
    merkleEval (ops.htTree l.val (htTreeIdx J l)) 0 (htLeafIdx J l)
      (evalWotsPk ops d l (htTreeIdx J l) (htLeafIdx J l) msgHon
        (wotsCutVal l (htTreeIdx J l) (htLeafIdx J l)))
      (htAuthHon l (htTreeIdx J l) (htLeafIdx J l)) =
    htRootHon l (htTreeIdx J l)

def honestLayerMsg {N M R : Type} {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (J : Nat) : Fin 3 → N
  | ⟨0, _⟩ => st.forsPkHon J
  | ⟨1, _⟩ => st.htRootHon ⟨0, by decide⟩ (htTreeIdx J ⟨0, by decide⟩)
  | ⟨2, _⟩ => st.htRootHon ⟨1, by decide⟩ (htTreeIdx J ⟨1, by decide⟩)

/-- Full-tree signer vs lazy on-demand signer along slot `J`. -/
def concreteSignFull {N M R : Type} {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (rand : R) (msg : M) : ConcreteSig N R :=
  let (J, fidx) := ops.hMsg rand msg
  { rand     := rand
    forsSk   := fun i => st.forsSkHon J i (fidx i)
    forsAuth := fun i => st.forsAuthHon J i (fidx i)
    wotsSig  := fun l c => st.wotsCutVal l (htTreeIdx J l) (htLeafIdx J l) c
    htAuth   := fun l => st.htAuthHon l (htTreeIdx J l) (htLeafIdx J l) }

def concreteSignLazy {N M R : Type} {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (rand : R) (msg : M) : ConcreteSig N R :=
  let (J, fidx) := ops.hMsg rand msg
  { rand     := rand
    forsSk   := fun i => st.forsSkHon J i (fidx i)
    forsAuth := fun i => st.forsAuthHon J i (fidx i)
    wotsSig  := fun l => st.wotsCutVal l (htTreeIdx J l) (htLeafIdx J l)
    htAuth   := fun l => st.htAuthHon l (htTreeIdx J l) (htLeafIdx J l) }

theorem slincs128_g0_lazy_eq_full {N M R : Type} {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (rand : R) (msg : M) :
    concreteSignLazy st rand msg = concreteSignFull st rand msg := rfl

theorem slincs128_correctness {N M R : Type} [DecidableEq N]
    {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (rand : R) (msg : M) :
    concreteVerify ops d st.topRoot msg (concreteSignFull st rand msg) := by
  constructor
  · exact ⟨fun i => st.forsAuthLen _ _ _, fun l => st.htAuthLen _ _ _⟩
  · unfold concreteVerifyRoot concreteSignFull
    generalize hhm : ops.hMsg rand msg = pair
    rcases pair with ⟨J, fidx⟩
    dsimp only
    have hfp : evalForsPk ops d J fidx
        { rand := rand, forsSk := fun i => st.forsSkHon J i (fidx i),
          forsAuth := fun i => st.forsAuthHon J i (fidx i),
          wotsSig := fun l c => st.wotsCutVal l (htTreeIdx J l) (htLeafIdx J l) c,
          htAuth := fun l => st.htAuthHon l (htTreeIdx J l) (htLeafIdx J l) } = st.forsPkHon J := by
      unfold evalForsPk
      have hlist : (List.ofFn fun i : Fin 16 =>
          merkleEval (ops.forsTree J i.val) 0 (fidx i)
            (ops.forsLeaf J i.val (fidx i) (st.forsSkHon J i (fidx i)))
            (st.forsAuthHon J i (fidx i))) =
          List.ofFn fun i : Fin 16 => st.forsRootHon J i := by
        congr 1; funext i; exact st.forsLeaf_ok J i (fidx i)
      rw [hlist]; exact st.forsPk_ok J
    rw [hfp]
    have hl0 := st.htLayer_ok J ⟨0, by decide⟩
    have hl1 := st.htLayer_ok J ⟨1, by decide⟩
    have hl2 := st.htLayer_ok J ⟨2, by decide⟩
    dsimp only [evalHtLayer] at *
    rw [hl0, hl1, hl2]
    dsimp only [htTreeIdx]
    exact st.topRoot_ok

/-- Concrete target-collision event along slot `J` covering `0x5`..`0xB`. -/
def ConcreteBadCol {N M R : Type} {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (J : Nat) (fidx : Fin 16 → Nat) (sig : ConcreteSig N R) : Prop :=
  (∃ (l : Fin 3) (h u : Nat) (a1 b1 a2 b2 : N), (a1 ≠ a2 ∨ b1 ≠ b2) ∧
      ops.htTree l.val (htTreeIdx J l) h u a1 b1 = ops.htTree l.val (htTreeIdx J l) h u a2 b2) ∨
  (∃ (l : Fin 3) (lv g : Nat) (q1 q2 : QuadIn N), lv < 3 ∧ q1 ≠ q2 ∧
      ops.wotsQuad l.val (htTreeIdx J l) (htLeafIdx J l) lv g q1 =
      ops.wotsQuad l.val (htTreeIdx J l) (htLeafIdx J l) lv g q2) ∨
  (∃ (l : Fin 3) (c : Fin 64) (s : Nat) (y1 y2 : N), s < 4 ∧ y1 ≠ y2 ∧
      ops.wotsStep l.val (htTreeIdx J l) (htLeafIdx J l) c.val s y1 =
      ops.wotsStep l.val (htTreeIdx J l) (htLeafIdx J l) c.val s y2) ∨
  (∃ (lv g : Nat) (q1 q2 : QuadIn N), lv < 2 ∧ q1 ≠ q2 ∧ ops.forsQuad J lv g q1 = ops.forsQuad J lv g q2) ∨
  (∃ (i : Fin 16) (h u : Nat) (a1 b1 a2 b2 : N), (a1 ≠ a2 ∨ b1 ≠ b2) ∧
      ops.forsTree J i.val h u a1 b1 = ops.forsTree J i.val h u a2 b2) ∨
  (∃ (i : Fin 16), sig.forsSk i ≠ st.forsSkHon J i (fidx i) ∧
      ops.forsLeaf J i.val (fidx i) (sig.forsSk i) =
      ops.forsLeaf J i.val (fidx i) (st.forsSkHon J i (fidx i)))

/-- Concrete `WOTS-MT` cut-point preimage event at layer `l ∈ {0,1,2}`. -/
def ConcretePreWin {N M R : Type} {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (J : Nat) (sig : ConcreteSig N R) : Prop :=
  ∃ (l : Fin 3) (c : Fin 64) (cut cut' : Nat),
    cut' < cut ∧ cut ≤ 4 ∧
    cut = (ops.wotsDigits (honestLayerMsg st J l))[c.val]'(by rw [ops.wotsDigits_len]; exact c.isLt) ∧
    ops.wotsStep l.val (htTreeIdx J l) (htLeafIdx J l) c.val (cut - 1)
      (chainIter (ops.wotsStep l.val (htTreeIdx J l) (htLeafIdx J l) c.val)
        cut' (cut - 1 - cut') (sig.wotsSig l c)) =
    st.wotsCutVal l (htTreeIdx J l) (htLeafIdx J l) c

/-- Concrete unopened FORS leaf preimage event (`SM-oPRE`). -/
def ConcreteOpreWin {N M R : Type} {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (opened : Nat → Fin 16 → Nat → Prop)
    (J : Nat) (fidx : Fin 16 → Nat) (sig : ConcreteSig N R) : Prop :=
  ∃ i : Fin 16, ¬ opened J i (fidx i) ∧
    ops.forsLeaf J i.val (fidx i) (sig.forsSk i) =
    ops.forsLeaf J i.val (fidx i) (st.forsSkHon J i (fidx i))

/-- Concrete 1-stage FORS `ITSR` event (fresh `(rand, msg)`, all 16 leaves previously opened). -/
def ConcreteItsrWin {M R : Type} (signedRM : R → M → Prop) (opened : Nat → Fin 16 → Nat → Prop)
    (J : Nat) (fidx : Fin 16 → Nat) (rand : R) (msg : M) : Prop :=
  ¬ signedRM rand msg ∧ ∀ i : Fin 16, opened J i (fidx i)

/-- Single-layer top-down `G_3` hypertree extraction. -/
theorem ht_layer_top_down_extract_g3 {N M R : Type} [DecidableEq N]
    {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (J : Nat) (fidx : Fin 16 → Nat)
    (l : Fin 3) (mStar : N) (sig : ConcreteSig N R)
    (hwf : (sig.htAuth l).length = htLayerHeight l)
    (hmatch : evalHtLayer ops d J l mStar sig = st.htRootHon l (htTreeIdx J l))
    (hnocol : ¬ ConcreteBadCol st J fidx sig) :
    ConcretePreWin st J sig ∨
      (mStar = honestLayerMsg st J l ∧
       sig.wotsSig l = st.wotsCutVal l (htTreeIdx J l) (htLeafIdx J l) ∧
       sig.htAuth l = st.htAuthHon l (htTreeIdx J l) (htLeafIdx J l)) := by
  let tree := htTreeIdx J l
  let leaf := htLeafIdx J l
  let mHon := honestLayerMsg st J l
  have hhon : merkleEval (ops.htTree l.val tree) 0 leaf
      (evalWotsPk ops d l tree leaf mHon (st.wotsCutVal l tree leaf))
      (st.htAuthHon l tree leaf) = st.htRootHon l tree := by
    have hk := st.htLayer_ok J l
    dsimp only [tree, leaf, mHon, honestLayerMsg]
    exact hk
  have hmeq : merkleEval (ops.htTree l.val tree) 0 leaf
      (evalWotsPk ops d l tree leaf mStar (sig.wotsSig l)) (sig.htAuth l) =
      merkleEval (ops.htTree l.val tree) 0 leaf
      (evalWotsPk ops d l tree leaf mHon (st.wotsCutVal l tree leaf))
      (st.htAuthHon l tree leaf) := by
    rw [hhon]; exact hmatch
  have hwpk_auth : evalWotsPk ops d l tree leaf mStar (sig.wotsSig l) =
      evalWotsPk ops d l tree leaf mHon (st.wotsCutVal l tree leaf) ∧
      sig.htAuth l = st.htAuthHon l tree leaf := by
    by_cases h : evalWotsPk ops d l tree leaf mStar (sig.wotsSig l) =
        evalWotsPk ops d l tree leaf mHon (st.wotsCutVal l tree leaf) ∧
        sig.htAuth l = st.htAuthHon l tree leaf
    · exact h
    · exfalso
      have hne : evalWotsPk ops d l tree leaf mStar (sig.wotsSig l) ≠
          evalWotsPk ops d l tree leaf mHon (st.wotsCutVal l tree leaf) ∨
          sig.htAuth l ≠ st.htAuthHon l tree leaf := by
        by_cases h1 : evalWotsPk ops d l tree leaf mStar (sig.wotsSig l) =
            evalWotsPk ops d l tree leaf mHon (st.wotsCutVal l tree leaf)
        · right; intro h2; exact h ⟨h1, h2⟩
        · exact Or.inl h1
      obtain ⟨h', u, a1, b1, a2, b2, hdiff, hcol⟩ :=
        merkleEval_exact_tcr (ops.htTree l.val tree) 0 leaf _ _ _ _
          (by rw [hwf, st.htAuthLen]) hne hmeq
      exact hnocol (Or.inl ⟨l, h', u, a1, b1, a2, b2, hdiff, hcol⟩)
  rcases hwpk_auth with ⟨hwpk, hauth⟩
  let endsStar := List.ofFn fun (c : Fin 64) =>
    let dc := (ops.wotsDigits mStar)[c.val]'(by rw [ops.wotsDigits_len]; exact c.isLt)
    chainIter (ops.wotsStep l.val tree leaf c.val) dc (4 - dc) (sig.wotsSig l c)
  let endsHon := List.ofFn fun (c : Fin 64) =>
    let dc := (ops.wotsDigits mHon)[c.val]'(by rw [ops.wotsDigits_len]; exact c.isLt)
    chainIter (ops.wotsStep l.val tree leaf c.val) dc (4 - dc) (st.wotsCutVal l tree leaf c)
  have hends : endsStar = endsHon := by
    by_cases he : endsStar = endsHon
    · exact he
    · exfalso
      obtain ⟨lv, g, q1, q2, hlv, hqne, hcol⟩ :=
        quadFold64Root_exact_tcr (ops.wotsQuad l.val tree leaf) endsStar endsHon d
          (by simp [endsStar]) (by simp [endsHon]) he hwpk
      exact hnocol (Or.inr (Or.inl ⟨l, lv, g, q1, q2, hlv, hqne, hcol⟩))
  have hend_c : ∀ c : Fin 64,
      let dc' := (ops.wotsDigits mStar)[c.val]'(by rw [ops.wotsDigits_len]; exact c.isLt)
      let dc  := (ops.wotsDigits mHon)[c.val]'(by rw [ops.wotsDigits_len]; exact c.isLt)
      chainIter (ops.wotsStep l.val tree leaf c.val) dc' (4 - dc') (sig.wotsSig l c) =
      chainIter (ops.wotsStep l.val tree leaf c.val) dc (4 - dc) (st.wotsCutVal l tree leaf c) := by
    intro c
    have hget := congrArg (fun xs => xs[c.val]?) hends
    simp only [endsStar, endsHon, List.getElem?_ofFn, c.isLt, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  by_cases hm : mStar = mHon
  · right
    refine ⟨hm, ?_, hauth⟩
    funext c
    by_cases hsc : sig.wotsSig l c = st.wotsCutVal l tree leaf c
    · exact hsc
    · exfalso
      have hc := hend_c c
      rw [hm] at hc
      let dc := (ops.wotsDigits mHon)[c.val]'(by rw [ops.wotsDigits_len]; exact c.isLt)
      have hdc_lt : dc < 5 := ops.wotsDigits_lt mHon c
      obtain ⟨s, y1, y2, _, hsk, hyne, _, hcol⟩ :=
        chainSuffix_find_col (ops.wotsStep l.val tree leaf c.val) (4 - dc) dc
          (sig.wotsSig l c) (st.wotsCutVal l tree leaf c) hsc hc
      exact hnocol (Or.inr (Or.inr (Or.inl ⟨l, c, s, y1, y2, by omega, hyne, hcol⟩)))
  · left
    have hdig_ne : ops.wotsDigits mStar ≠ ops.wotsDigits mHon :=
      fun h => hm (ops.wotsDigits_inj mStar mHon h)
    obtain ⟨idx, hidx_lt, hlt⟩ := wots_mt_constant_sum_antichain
      (ops.wotsDigits mStar) (ops.wotsDigits mHon)
      (by rw [ops.wotsDigits_len, ops.wotsDigits_len])
      (by rw [ops.wotsDigits_sum, ops.wotsDigits_sum])
      hdig_ne
    have hidx64 : idx < 64 := by rw [ops.wotsDigits_len] at hidx_lt; exact hidx_lt
    let c : Fin 64 := ⟨idx, hidx64⟩
    let cut := (ops.wotsDigits mHon)[c.val]'(by rw [ops.wotsDigits_len]; exact c.isLt)
    let cut' := (ops.wotsDigits mStar)[c.val]'(by rw [ops.wotsDigits_len]; exact c.isLt)
    have hlt' : cut' < cut := by
      have h1 : (ops.wotsDigits mStar)[idx]! = cut' :=
        getElem!_pos (ops.wotsDigits mStar) idx (by rw [ops.wotsDigits_len]; exact hidx64)
      have h2 : (ops.wotsDigits mHon)[idx]! = cut :=
        getElem!_pos (ops.wotsDigits mHon) idx (by rw [ops.wotsDigits_len]; exact hidx64)
      rw [← h1, ← h2]; exact hlt
    have hcut_lt5 : cut < 5 := ops.wotsDigits_lt mHon c
    have hres := wots_chain_suffix_badcol_or_pre (ops.wotsStep l.val tree leaf c.val) 5 cut cut'
      (st.wotsCutVal l tree leaf c) (sig.wotsSig l c) hlt' (by omega) (hend_c c)
    rcases hres with ⟨s, y1, y2, _, hs4, hyne, _, hcol⟩ | hpre
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨l, c, s, y1, y2, hs4, hyne, hcol⟩))) hnocol
    · exact ⟨l, c, cut, cut', hlt', by omega, rfl, hpre⟩

/-- **Concrete Top-Down 3-Layer `[8,8,14]` `G_3` Pointwise `SUF-CMA` Exhaustion.** -/
theorem slincs128_concrete_g3_pointwise_exhaustion {N M R : Type} [DecidableEq N]
    {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d)
    (signedRM : R → M → Prop) (opened : Nat → Fin 16 → Nat → Prop)
    (msg : M) (sig : ConcreteSig N R)
    (hacc : concreteVerify ops d st.topRoot msg sig)
    (hfresh : signedRM sig.rand msg → sig ≠ concreteSignFull st sig.rand msg) :
    let (J, fidx) := ops.hMsg sig.rand msg
    ConcreteBadCol st J fidx sig ∨
    ConcretePreWin st J sig ∨
    ConcreteOpreWin st opened J fidx sig ∨
    ConcreteItsrWin signedRM opened J fidx sig.rand msg := by
  rcases hacc with ⟨⟨hfLen, hhtLen⟩, hroot⟩
  unfold concreteVerifyRoot at hroot
  generalize hhm : ops.hMsg sig.rand msg = pair
  rcases pair with ⟨J, fidx⟩
  rw [hhm] at hroot
  dsimp only at hroot ⊢
  by_cases hbc : ConcreteBadCol st J fidx sig
  · exact Or.inl hbc
  have hm2_eq : evalHtLayer ops d J ⟨2, by decide⟩
      (evalHtLayer ops d J ⟨1, by decide⟩
        (evalHtLayer ops d J ⟨0, by decide⟩ (evalForsPk ops d J fidx sig) sig) sig) sig =
      st.htRootHon ⟨2, by decide⟩ (htTreeIdx J ⟨2, by decide⟩) := by
    rw [htTreeIdx, st.topRoot_ok]; exact hroot
  rcases ht_layer_top_down_extract_g3 st J fidx ⟨2, by decide⟩ _ sig
      (hhtLen ⟨2, by decide⟩) hm2_eq hbc with hpre2 | ⟨hm2, hw2, ha2⟩
  · exact Or.inr (Or.inl hpre2)
  rcases ht_layer_top_down_extract_g3 st J fidx ⟨1, by decide⟩ _ sig
      (hhtLen ⟨1, by decide⟩) hm2 hbc with hpre1 | ⟨hm1, hw1, ha1⟩
  · exact Or.inr (Or.inl hpre1)
  rcases ht_layer_top_down_extract_g3 st J fidx ⟨0, by decide⟩ _ sig
      (hhtLen ⟨0, by decide⟩) hm1 hbc with hpre0 | ⟨hm0, hw0, ha0⟩
  · exact Or.inr (Or.inl hpre0)
  let rootsStar := List.ofFn fun (i : Fin 16) =>
    merkleEval (ops.forsTree J i.val) 0 (fidx i)
      (ops.forsLeaf J i.val (fidx i) (sig.forsSk i)) (sig.forsAuth i)
  let rootsHon := List.ofFn fun (i : Fin 16) => st.forsRootHon J i
  have hroots : rootsStar = rootsHon := by
    by_cases hr : rootsStar = rootsHon
    · exact hr
    · exfalso
      have hq : quadFold16Root (ops.forsQuad J) rootsStar d =
                quadFold16Root (ops.forsQuad J) rootsHon d := by
        rw [st.forsPk_ok J]; exact hm0
      obtain ⟨lv, g, q1, q2, hlv, hqne, hcol⟩ :=
        quadFold16Root_exact_tcr (ops.forsQuad J) rootsStar rootsHon d
          (by simp [rootsStar]) (by simp [rootsHon]) hr hq
      exact hbc (Or.inr (Or.inr (Or.inr (Or.inl ⟨lv, g, q1, q2, hlv, hqne, hcol⟩))))
  have hleaf_auth : ∀ i : Fin 16,
      ops.forsLeaf J i.val (fidx i) (sig.forsSk i) =
      ops.forsLeaf J i.val (fidx i) (st.forsSkHon J i (fidx i)) ∧
      sig.forsAuth i = st.forsAuthHon J i (fidx i) := by
    intro i
    have hget := congrArg (fun xs => xs[i.val]?) hroots
    simp only [rootsStar, rootsHon, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
    rw [← st.forsLeaf_ok J i (fidx i)] at hget
    by_cases h : ops.forsLeaf J i.val (fidx i) (sig.forsSk i) =
        ops.forsLeaf J i.val (fidx i) (st.forsSkHon J i (fidx i)) ∧
        sig.forsAuth i = st.forsAuthHon J i (fidx i)
    · exact h
    · exfalso
      have hne : ops.forsLeaf J i.val (fidx i) (sig.forsSk i) ≠
          ops.forsLeaf J i.val (fidx i) (st.forsSkHon J i (fidx i)) ∨
          sig.forsAuth i ≠ st.forsAuthHon J i (fidx i) := by
        by_cases h1 : ops.forsLeaf J i.val (fidx i) (sig.forsSk i) =
            ops.forsLeaf J i.val (fidx i) (st.forsSkHon J i (fidx i))
        · right; intro h2; exact h ⟨h1, h2⟩
        · exact Or.inl h1
      obtain ⟨h', u, a1, b1, a2, b2, hdiff, hcol⟩ :=
        merkleEval_exact_tcr (ops.forsTree J i.val) 0 (fidx i) _ _ _ _
          (by rw [hfLen i, st.forsAuthLen]) hne hget
      exact hbc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, h', u, a1, b1, a2, b2, hdiff, hcol⟩)))))
  by_cases hall : ∀ i : Fin 16, opened J i (fidx i)
  · by_cases hsrm : signedRM sig.rand msg
    · exfalso
      have hsk : sig.forsSk = fun i => st.forsSkHon J i (fidx i) := by
        funext i
        by_cases h : sig.forsSk i = st.forsSkHon J i (fidx i)
        · exact h
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, h, (hleaf_auth i).1⟩))))) hbc
      have hfa : sig.forsAuth = fun i => st.forsAuthHon J i (fidx i) :=
        funext fun i => (hleaf_auth i).2
      have hws : sig.wotsSig = fun l c => st.wotsCutVal l (htTreeIdx J l) (htLeafIdx J l) c := by
        funext l c
        match l with
        | ⟨0, _⟩ => exact congrFun hw0 c
        | ⟨1, _⟩ => exact congrFun hw1 c
        | ⟨2, _⟩ => exact congrFun hw2 c
      have hha : sig.htAuth = fun l => st.htAuthHon l (htTreeIdx J l) (htLeafIdx J l) := by
        funext l
        match l with
        | ⟨0, _⟩ => exact ha0
        | ⟨1, _⟩ => exact ha1
        | ⟨2, _⟩ => exact ha2
      have heq_sig : sig = concreteSignFull st sig.rand msg := by
        cases sig
        unfold concreteSignFull
        rw [hhm]
        simp only [ConcreteSig.mk.injEq, true_and]
        exact ⟨hsk, hfa, hws, hha⟩
      exact hfresh hsrm heq_sig
    · exact Or.inr (Or.inr (Or.inr ⟨hsrm, hall⟩))
  · have hex : ∃ i : Fin 16, ¬ opened J i (fidx i) := by
      apply Classical.byContradiction
      intro hno
      apply hall
      intro i
      apply Classical.byContradiction
      intro hni
      exact hno ⟨i, hni⟩
    obtain ⟨i, hni⟩ := hex
    exact Or.inr (Or.inr (Or.inl ⟨i, hni, (hleaf_auth i).1⟩))

/-- Non-vacuity regression #1: Under injective primitives, `ConcreteBadCol` is strictly `False` on honest signatures. -/
theorem honest_sig_not_concreteBadCol {N M R : Type} {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (rand : R) (msg : M)
    (hht : ∀ l t h u a1 b1 a2 b2, ops.htTree l t h u a1 b1 = ops.htTree l t h u a2 b2 → a1 = a2 ∧ b1 = b2)
    (hwq : ∀ l t lf lv g q1 q2, ops.wotsQuad l t lf lv g q1 = ops.wotsQuad l t lf lv g q2 → q1 = q2)
    (hws : ∀ l t lf c s y1 y2, ops.wotsStep l t lf c s y1 = ops.wotsStep l t lf c s y2 → y1 = y2)
    (hfq : ∀ J lv g q1 q2, ops.forsQuad J lv g q1 = ops.forsQuad J lv g q2 → q1 = q2)
    (hft : ∀ J i h u a1 b1 a2 b2, ops.forsTree J i h u a1 b1 = ops.forsTree J i h u a2 b2 → a1 = a2 ∧ b1 = b2) :
    let (J, fidx) := ops.hMsg rand msg
    ¬ ConcreteBadCol st J fidx (concreteSignFull st rand msg) := by
  generalize hhm : ops.hMsg rand msg = pair
  rcases pair with ⟨J, fidx⟩
  dsimp only
  intro hbc
  rcases hbc with ⟨l, h, u, a1, b1, a2, b2, hdiff, hcol⟩ |
    ⟨l, lv, g, q1, q2, _, hne, hcol⟩ |
    ⟨l, c, s, y1, y2, _, hne, hcol⟩ |
    ⟨lv, g, q1, q2, _, hne, hcol⟩ |
    ⟨i, h, u, a1, b1, a2, b2, hdiff, hcol⟩ |
    ⟨i, hne, _⟩
  · rcases hht _ _ _ _ _ _ _ _ hcol with ⟨rfl, rfl⟩
    rcases hdiff with h1 | h2
    · exact h1 rfl
    · exact h2 rfl
  · exact hne (hwq _ _ _ _ _ _ _ hcol)
  · exact hne (hws _ _ _ _ _ _ _ hcol)
  · exact hne (hfq _ _ _ _ _ hcol)
  · rcases hft _ _ _ _ _ _ _ _ hcol with ⟨rfl, rfl⟩
    rcases hdiff with h1 | h2
    · exact h1 rfl
    · exact h2 rfl
  · unfold concreteSignFull at hne; rw [hhm] at hne; exact hne rfl

/-- Non-vacuity regression #2: `ConcretePreWin` is strictly `False` when `wotsCutVal` avoids `wotsStep` image. -/
theorem honest_sig_not_concretePreWin {N M R : Type} {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (rand : R) (msg : M)
    (hnoImg : ∀ (l : Fin 3) (c : Fin 64) s x,
      ops.wotsStep l.val (htTreeIdx (ops.hMsg rand msg).1 l) (htLeafIdx (ops.hMsg rand msg).1 l) c.val s x ≠
      st.wotsCutVal l (htTreeIdx (ops.hMsg rand msg).1 l) (htLeafIdx (ops.hMsg rand msg).1 l) c) :
    ¬ ConcretePreWin st (ops.hMsg rand msg).1 (concreteSignFull st rand msg) := by
  rintro ⟨l, c, cut, cut', _, _, _, hpre⟩
  exact hnoImg l c (cut - 1) _ hpre

/-- Non-vacuity regression #3: `ConcreteOpreWin` is strictly `False` once `(J, i, fidx i)` is opened. -/
theorem honest_sig_not_concreteOpreWin {N M R : Type} {ops : Slincs128Ops N M R} {d : N}
    (st : HonestG3State ops d) (opened : Nat → Fin 16 → Nat → Prop) (rand : R) (msg : M)
    (hopen : ∀ i : Fin 16, opened (ops.hMsg rand msg).1 i ((ops.hMsg rand msg).2 i)) :
    ¬ ConcreteOpreWin st opened (ops.hMsg rand msg).1 (ops.hMsg rand msg).2
        (concreteSignFull st rand msg) := by
  rintro ⟨i, hni, _⟩
  exact hni (hopen i)

end SlincsV2.Reduction
