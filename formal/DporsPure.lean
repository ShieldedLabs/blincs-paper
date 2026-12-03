/-
  DporsPure.lean (Draft 3) — Core Init-only Lean 4 formalization for D-PORS-PURE
  (Unrouted Deterministic Fixed-Length PORS with Decoupled Subset Key K_J,
   H_COMMIT Binding, Total 1-Block 512-bit Sampler, and Shifted Constant-Sum WOTS-CS*).

  Closes all Round-1 structural Lean gaps (zero `sorryAx`, zero warnings):
    1. WOTS-CS* antichain & no-forward-forgery wired to explicit `UnrankSpec`.
    2. Concrete `climbMerkle` completeness + concrete `NODE` collision extractor
       (both differing-leaf AND same-leaf differing-auth cases for SUF-CMA!).
    3. Concrete multi-layer `verifyHypertree` completeness + concrete induction
       extracting an explicit `NODE` collision, `WOTS_OTK` collision, or
       `CHAIN_STEP` backward-walk break across all `d` layers.
    4. Concrete deduplicated PORS multiproof algorithm `porsLevelStep` / `porsClimb`
       with PROVED (not hypothesized!) level recurrence `m_cur + auth = 2 * m_par`,
       PROVED `m_par ≤ m_cur`, PROVED concrete `auth_count ≤ A_max(H, k)`,
       and concrete `PORS_LEAF`/`NODE` collision extractor.
    5. Concrete decoupled-`K_J` + `H_COMMIT` `VerifySpec` enforcing per-layer exact
       WOTS/auth lengths and canonical zero-padding, conditional hypertree completeness,
       and a transcript-classification theorem (taking `VerifySpec` as a hypothesis and covering
       both fresh-header and identical-header forgeries). These are case splits over one
       verifying forgery and an honest transcript; no security game, probability, or running
       time is formalized.
    6. Draft 3: `Hash16 = Fin (2^128)`, constructive `csUnrank`/`csRank` with a proved inhabitant of
       `UnrankSpec`, kernel-checked `2^128 ≤ csWays` for five bases, break predicates whose
       witnesses are the forged signature's own values, in-range honest fixtures.
-/

set_option maxRecDepth 20000

namespace DporsPure

/-! ## Section 1: WOTS-CS* Antichain & UnrankSpec -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem list_eq_of_ge_of_sum_eq :
    ∀ (v v' : List Nat) (hlen : v.length = v'.length),
      (∀ i (h : i < v.length), v'[i]'(by omega) ≤ v[i]'h) →
      listSum v = listSum v' →
      v = v'
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hge, hsum => by
      have h0 : y ≤ x := hge 0 (Nat.zero_lt_succ _)
      have htail_len : xs.length = ys.length := Nat.succ.inj hlen
      have htail_ge : ∀ i (h : i < xs.length), ys[i]'(by omega) ≤ xs[i]'h := by
        intro i hi; exact hge (i + 1) (Nat.succ_lt_succ hi)
      have htail_sum_le : listSum ys ≤ listSum xs := by
        clear h0 hsum hlen hge
        induction xs generalizing ys with
        | nil =>
            cases ys with
            | nil => exact Nat.le_refl 0
            | cons _ _ => simp at htail_len
        | cons a as ih =>
            cases ys with
            | nil => simp at htail_len
            | cons b bs =>
                have hba : b ≤ a := htail_ge 0 (Nat.zero_lt_succ _)
                have hbs : listSum bs ≤ listSum as :=
                  ih bs (Nat.succ.inj htail_len) (fun i hi => htail_ge (i + 1) (Nat.succ_lt_succ hi))
                show b + listSum bs ≤ a + listSum as
                omega
      have hxy : x = y := by have : x + listSum xs = y + listSum ys := hsum; omega
      have htail_sum_eq : listSum xs = listSum ys := by have : x + listSum xs = y + listSum ys := hsum; omega
      rw [hxy, list_eq_of_ge_of_sum_eq xs ys htail_len htail_ge htail_sum_eq]

theorem wots_cs_antichain (v v' : List Nat)
    (hlen : v.length = v'.length)
    (hsum : listSum v = listSum v')
    (hne : v ≠ v') :
    ∃ (i : Nat) (h : i < v.length), v[i]'h < v'[i]'(by omega) := by
  apply Classical.byContradiction
  intro hno
  apply hne
  apply list_eq_of_ge_of_sum_eq v v' hlen _ hsum
  intro i hi
  apply Classical.byContradiction
  intro hnotle
  exact hno ⟨i, hi, Nat.lt_of_not_le hnotle⟩

theorem wots_cs_no_forward_forge (w : Nat) (v v' : List Nat)
    (hlen : v.length = v'.length)
    (hsum : listSum v = listSum v')
    (hbnd : ∀ i (h : i < v.length), v[i]'h ≤ w - 1)
    (hbnd' : ∀ i (h : i < v'.length), v'[i]'h ≤ w - 1)
    (hne : v ≠ v') :
    ∃ (i : Nat) (h : i < v.length),
      (w - 1) - v'[i]'(by omega) < (w - 1) - v[i]'h := by
  rcases wots_cs_antichain v v' hlen hsum hne with ⟨i, hi, hlt⟩
  have h1 := hbnd i hi
  have h2 := hbnd' i (by omega)
  exact ⟨i, hi, by omega⟩

/-! ## Section 1b: Constructive WOTS-CS* unranking (`csUnrank`), exact inverse `csRank`,
    and kernel-checked `2^128 ≤ csWays L w V` for all five production bases -/

def sumRange (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | a, n + 1 => f a + sumRange f (a + 1) n

theorem sumRange_add (f : Nat → Nat) (a m n : Nat) :
    sumRange f a (m + n) = sumRange f a m + sumRange f (a + m) n := by
  induction m generalizing a with
  | zero => simp [sumRange]
  | succ t ih =>
      have h1 : (t + 1) + n = (t + n) + 1 := by omega
      have h2 : a + (t + 1) = (a + 1) + t := by omega
      rw [h1, h2]
      simp only [sumRange]
      rw [ih (a + 1)]
      omega

theorem sumRange_succ_last (f : Nat → Nat) (a n : Nat) :
    sumRange f a (n + 1) = sumRange f a n + f (a + n) := by
  have h := sumRange_add f a n 1
  simp only [sumRange, Nat.add_zero] at h
  exact h

theorem sumRange_congr (a n : Nat) (f g : Nat → Nat)
    (h : ∀ k, k < n → f (a + k) = g (a + k)) :
    sumRange f a n = sumRange g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ t ih =>
      simp only [sumRange]
      have h0 := h 0 (Nat.zero_lt_succ t)
      simp only [Nat.add_zero] at h0
      rw [h0]
      congr 1
      apply ih (a + 1)
      intro k hk
      have h1 := h (k + 1) (Nat.succ_lt_succ hk)
      have ha : a + (k + 1) = (a + 1) + k := by omega
      rw [← ha]
      exact h1

theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (a n : Nat) :
    c * sumRange f a n = sumRange (fun k => c * f k) a n := by
  induction n generalizing a with
  | zero => simp [sumRange]
  | succ t ih => simp only [sumRange, Nat.mul_add, ih]

theorem sumRange_mul_right (c : Nat) (f : Nat → Nat) (a n : Nat) :
    sumRange f a n * c = sumRange (fun k => f k * c) a n := by
  induction n generalizing a with
  | zero => simp [sumRange]
  | succ t ih => simp only [sumRange, Nat.add_mul, ih]

theorem sumRange_shift (f : Nat → Nat) (a n : Nat) :
    sumRange f a n = sumRange (fun k => f (a + k)) 0 n := by
  induction n generalizing a with
  | zero => rfl
  | succ t ih =>
      simp only [sumRange, Nat.add_zero]
      rw [ih (a + 1)]
      congr 1
      have hsub : ∀ c m, sumRange (fun k => f (a + 1 + k)) c m = sumRange (fun k => f (a + k)) (c + 1) m := by
        intro c m
        induction m generalizing c with
        | zero => rfl
        | succ u ihu =>
            simp only [sumRange]
            have h1 : a + 1 + c = a + (c + 1) := by omega
            rw [h1, ihu (c + 1)]
      exact hsub 0 t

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
  | zero =>
      intro d r hlt
      simp [sumRange] at hlt
  | succ t ih =>
      intro d r hlt
      simp only [sumRange] at hlt
      by_cases hrc : r < csWays m w (s - d)
      · have hfd : csFindDigit m w s (t + 1) d r = (d, r) := by
          simp [csFindDigit, hrc]
        show d ≤ (csFindDigit m w s (t + 1) d r).1 ∧
             (csFindDigit m w s (t + 1) d r).1 < d + (t + 1) ∧
             (csFindDigit m w s (t + 1) d r).2 < csWays m w (s - (csFindDigit m w s (t + 1) d r).1) ∧
             sumRange (fun k => csWays m w (s - k)) d ((csFindDigit m w s (t + 1) d r).1 - d) +
               (csFindDigit m w s (t + 1) d r).2 = r
        rw [hfd]
        exact ⟨Nat.le_refl d, by omega, hrc, by simp [sumRange]⟩
      · have hfd : csFindDigit m w s (t + 1) d r = csFindDigit m w s t (d + 1) (r - csWays m w (s - d)) := by
          simp [csFindDigit, hrc]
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
      | succ V' => simp [csWays] at hlt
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
          · have hieq : i = k := by omega
            subst hieq
            have hge_rev : acc.reverse.length ≤ i := by simp [hlen]
            rw [List.getElem?_append_right hge_rev]
            have hsub0 : i - acc.reverse.length = 0 := by simp [hlen]
            rw [hsub0]
            simpa using hwin'
        · simp only [Nat.succ_ne_zero, ite_false]
          simpa using hwin'
        · omega
  intro m
  induction m with
  | zero =>
      intro s hs
      cases s with
      | zero => simp [csRow, csWays]
      | succ s' =>
          simp only [csRow, csWays, List.getElem?_cons_succ]
          have hrep : (List.replicate maxV 0)[s']? = some 0 := by
            rw [List.getElem?_replicate]
            have : s' < maxV := by omega
            simp [this]
          simp [hrep]
  | succ r ih =>
      intro s hs
      simp only [csRow, csNext, csWays]
      apply haux (fun k => csWays r w k) (maxV + 1) 0 (csRow w maxV r) (List.replicate w 0 ++ csRow w maxV r) [] 0
      · intro j hj
        rw [Nat.zero_add]
        exact ih j (by omega)
      · intro j hj
        rw [Nat.zero_add]
        by_cases hjw : j < w
        · have hlt : j < (List.replicate w 0).length := by simp [hjw]
          rw [List.getElem?_append_left hlt, List.getElem?_replicate,
              ite_eq_left_iff.mpr (fun h => False.elim (h hjw)),
              ite_eq_right_iff.mpr (fun h => by omega)]
          rfl
        · have hge : (List.replicate w 0).length ≤ j := by simp; omega
          rw [List.getElem?_append_right hge, List.length_replicate,
              ite_eq_left_iff.mpr (fun h => by omega)]
          exact ih (j - w) (by omega)
      · rfl
      · intro i hi; omega
      · rfl
      · omega

theorem csWays_mul_eq (w1 w2 : Nat) (_hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) :
    ∀ L V, csWays L (w1 * w2) V =
      sumRange (fun Q => csWays L w1 Q * csWays L w2 (V - w2 * Q)) 0 (V / w2 + 1) := by
  have hsum_zero_tail : ∀ (f : Nat → Nat) (a n : Nat),
      (∀ k, k < n → f (a + k) = 0) → sumRange f a n = 0 := by
    intro f a n hz
    induction n generalizing a with
    | zero => rfl
    | succ t iht =>
        simp only [sumRange]
        have h0 := hz 0 (Nat.zero_lt_succ t); simp at h0
        rw [h0, Nat.zero_add]
        exact iht (a + 1) (fun k hk => by
          have h1 := hz (k + 1) (Nat.succ_lt_succ hk)
          have : a + (k + 1) = (a + 1) + k := by omega
          rw [← this]; exact h1)
  have hsum_extend : ∀ (f : Nat → Nat) (n m : Nat), n ≤ m →
      (∀ k, n ≤ k → k < m → f k = 0) → sumRange f 0 n = sumRange f 0 m := by
    intro f n m hle hz
    have hadd := sumRange_add f 0 n (m - n)
    have hmn : n + (m - n) = m := Nat.add_sub_of_le hle
    rw [hmn, Nat.zero_add] at hadd
    rw [hadd, hsum_zero_tail f n (m - n) (fun k hk => hz (n + k) (by omega) (by omega)), Nat.add_zero]
  have hswap : ∀ (g : Nat → Nat → Nat) (m n : Nat),
      sumRange (fun i => sumRange (fun j => g i j) 0 n) 0 m =
      sumRange (fun j => sumRange (fun i => g i j) 0 m) 0 n := by
    intro g m
    induction m with
    | zero =>
        intro n; simp only [sumRange]
        exact (hsum_zero_tail (fun _ => 0) 0 n (fun _ _ => rfl)).symm
    | succ t iht =>
        intro n
        rw [sumRange_succ_last, iht n]
        have hadd_fn : ∀ (f1 f2 : Nat → Nat) (a k : Nat),
            sumRange f1 a k + sumRange f2 a k = sumRange (fun j => f1 j + f2 j) a k := by
          intro f1 f2 a k
          induction k generalizing a with
          | zero => simp [sumRange]
          | succ s ihs => simp only [sumRange]; rw [← ihs (a + 1)]; omega
        rw [hadd_fn]
        apply sumRange_congr 0 n
        intro j _
        rw [Nat.zero_add, sumRange_succ_last, Nat.zero_add]
  have hsplit2d : ∀ (f : Nat → Nat),
      sumRange f 0 (w1 * w2) = sumRange (fun q => sumRange (fun r => f (w2 * q + r)) 0 w2) 0 w1 := by
    intro f
    have hgen : ∀ a, sumRange f 0 (a * w2) = sumRange (fun q => sumRange (fun r => f (w2 * q + r)) 0 w2) 0 a := by
      intro a
      induction a with
      | zero => simp [sumRange]
      | succ t iht =>
          have hmul : (t + 1) * w2 = t * w2 + w2 := Nat.succ_mul t w2
          rw [hmul, sumRange_add, iht, sumRange_succ_last, Nat.zero_add, Nat.zero_add]
          have hcomm : t * w2 = w2 * t := Nat.mul_comm t w2
          rw [hcomm, sumRange_shift f (w2 * t) w2]
    exact hgen w1
  have hcs_ind : ∀ m w s, csWays (m + 1) w s = sumRange (fun d => if d ≤ s then csWays m w (s - d) else 0) 0 w := by
    intro m w s
    simp only [csWays]
    have hmin_le : min w (s + 1) ≤ w := Nat.min_le_left _ _
    have h1 : sumRange (fun d => csWays m w (s - d)) 0 (min w (s + 1)) =
              sumRange (fun d => if d ≤ s then csWays m w (s - d) else 0) 0 (min w (s + 1)) := by
      apply sumRange_congr 0 (min w (s + 1))
      intro j hj
      rw [Nat.zero_add, ite_eq_left_iff.mpr (fun h => by omega)]
    rw [h1]
    exact hsum_extend _ (min w (s + 1)) w hmin_le (fun k hlo _ => ite_eq_right_iff.mpr (fun h => by omega))
  have hQ_ind : ∀ L V,
      sumRange (fun Q => csWays L w1 Q * csWays L w2 (V - w2 * Q)) 0 (V / w2 + 1) =
      sumRange (fun Q => if w2 * Q ≤ V then csWays L w1 Q * csWays L w2 (V - w2 * Q) else 0) 0 (V + 1) := by
    intro L V
    have hle : V / w2 + 1 ≤ V + 1 := by
      have : V / w2 ≤ V := Nat.div_le_self V w2
      omega
    have h1 : sumRange (fun Q => csWays L w1 Q * csWays L w2 (V - w2 * Q)) 0 (V / w2 + 1) =
              sumRange (fun Q => if w2 * Q ≤ V then csWays L w1 Q * csWays L w2 (V - w2 * Q) else 0) 0 (V / w2 + 1) := by
      apply sumRange_congr 0 (V / w2 + 1)
      intro j hj
      rw [Nat.zero_add]
      have hmul_le : w2 * j ≤ V := by
        have hj' : j ≤ V / w2 := by omega
        calc w2 * j ≤ w2 * (V / w2) := Nat.mul_le_mul_left w2 hj'
          _ ≤ V := Nat.mul_div_le V w2
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hmul_le))]
    rw [h1]
    apply hsum_extend _ (V / w2 + 1) (V + 1) hle
    intro k hlo _
    have hgt : ¬(w2 * k ≤ V) := by
      intro hle_k
      have hdiv : k ≤ V / w2 := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact hle_k)
      omega
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hgt h))]
  intro L
  induction L with
  | zero =>
      intro V
      rw [hQ_ind 0 V]
      cases V with
      | zero => simp [csWays, sumRange]
      | succ V' =>
          simp only [csWays]
          symm
          apply hsum_zero_tail _ 0 (V' + 2)
          intro k _
          simp only [Nat.zero_add]
          by_cases hk0 : k = 0
          · subst hk0; simp [csWays]
          · by_cases hle : w2 * k ≤ V' + 1
            · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hle))]
              cases k with
              | zero => exact False.elim (hk0 rfl)
              | succ k' => simp [csWays]
            · rw [ite_eq_right_iff.mpr (fun h => False.elim (hle h))]
  | succ m ih =>
      intro V
      rw [hcs_ind m (w1 * w2) V, hsplit2d, hQ_ind (m + 1) V]
      have hlhs :
          sumRange (fun q => sumRange (fun r =>
            if w2 * q + r ≤ V then csWays m (w1 * w2) (V - (w2 * q + r)) else 0) 0 w2) 0 w1 =
          sumRange (fun q => sumRange (fun r => sumRange (fun Q' =>
            if w2 * (q + Q') + r ≤ V then csWays m w1 Q' * csWays m w2 (V - w2 * (q + Q') - r) else 0) 0 (V + 1)) 0 w2) 0 w1 := by
        apply sumRange_congr 0 w1; intro q _
        apply sumRange_congr 0 w2; intro r _
        simp only [Nat.zero_add]
        by_cases hqr : w2 * q + r ≤ V
        · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hqr)), ih (V - (w2 * q + r)), hQ_ind m (V - (w2 * q + r))]
          have hle_ext : V - (w2 * q + r) + 1 ≤ V + 1 := by omega
          rw [hsum_extend _ (V - (w2 * q + r) + 1) (V + 1) hle_ext (fun Q' hlo _ => by
            have hnot : ¬(w2 * Q' ≤ V - (w2 * q + r)) := by
              have h1 : Q' ≤ w2 * Q' := Nat.le_mul_of_pos_left Q' hw2
              omega
            rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h))])]
          apply sumRange_congr 0 (V + 1); intro Q' _
          simp only [Nat.zero_add]
          have hcond : (w2 * Q' ≤ V - (w2 * q + r)) ↔ (w2 * (q + Q') + r ≤ V) := by
            rw [Nat.mul_add]; omega
          by_cases hc : w2 * (q + Q') + r ≤ V
          · rw [ite_eq_left_iff.mpr (fun h => False.elim (h (hcond.2 hc))),
                ite_eq_left_iff.mpr (fun h => False.elim (h hc))]
            have hsub_eq : V - (w2 * q + r) - w2 * Q' = V - w2 * (q + Q') - r := by
              rw [Nat.mul_add]; omega
            rw [hsub_eq]
          · rw [ite_eq_right_iff.mpr (fun h => False.elim (hc (hcond.1 h))),
                ite_eq_right_iff.mpr (fun h => False.elim (hc h))]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hqr h))]
          symm
          apply hsum_zero_tail _ 0 (V + 1)
          intro Q' _
          simp only [Nat.zero_add]
          have hnot : ¬(w2 * (q + Q') + r ≤ V) := by rw [Nat.mul_add]; omega
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h))]
      have hrhs :
          sumRange (fun Q => if w2 * Q ≤ V then csWays (m + 1) w1 Q * csWays (m + 1) w2 (V - w2 * Q) else 0) 0 (V + 1) =
          sumRange (fun Q => sumRange (fun q => sumRange (fun r =>
            if w2 * Q ≤ V ∧ q ≤ Q ∧ r ≤ V - w2 * Q then csWays m w1 (Q - q) * csWays m w2 (V - w2 * Q - r) else 0) 0 w2) 0 w1) 0 (V + 1) := by
        apply sumRange_congr 0 (V + 1); intro Q _
        simp only [Nat.zero_add]
        by_cases hQ : w2 * Q ≤ V
        · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hQ)), hcs_ind m w1 Q, hcs_ind m w2 (V - w2 * Q), sumRange_mul_right]
          apply sumRange_congr 0 w1; intro q _
          simp only [Nat.zero_add, sumRange_mul_left]
          apply sumRange_congr 0 w2; intro r _
          simp only [Nat.zero_add]
          by_cases hq : q ≤ Q
          · by_cases hr : r ≤ V - w2 * Q
            · simp [hQ, hq, hr]
            · simp [hQ, hq, hr]
          · simp [hQ, hq]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hQ h))]
          symm
          apply hsum_zero_tail _ 0 w1; intro q _
          apply hsum_zero_tail _ 0 w2; intro r _
          simp [hQ]
      rw [hlhs, hrhs]
      rw [hswap (fun Q q => sumRange (fun r =>
            if w2 * Q ≤ V ∧ q ≤ Q ∧ r ≤ V - w2 * Q then csWays m w1 (Q - q) * csWays m w2 (V - w2 * Q - r) else 0) 0 w2)]
      apply sumRange_congr 0 w1; intro q _
      simp only [Nat.zero_add]
      rw [hswap (fun Q r => if w2 * Q ≤ V ∧ q ≤ Q ∧ r ≤ V - w2 * Q then csWays m w1 (Q - q) * csWays m w2 (V - w2 * Q - r) else 0)]
      apply sumRange_congr 0 w2; intro r _
      simp only [Nat.zero_add]
      by_cases hqV : q ≤ V
      · have hsplitQ := sumRange_add (fun Q => if w2 * Q ≤ V ∧ q ≤ Q ∧ r ≤ V - w2 * Q then csWays m w1 (Q - q) * csWays m w2 (V - w2 * Q - r) else 0) 0 q (V + 1 - q)
        have hsum_len : q + (V + 1 - q) = V + 1 := by omega
        rw [hsum_len, Nat.zero_add] at hsplitQ
        rw [hsplitQ]
        have hpre0 : sumRange (fun Q => if w2 * Q ≤ V ∧ q ≤ Q ∧ r ≤ V - w2 * Q then csWays m w1 (Q - q) * csWays m w2 (V - w2 * Q - r) else 0) 0 q = 0 :=
          hsum_zero_tail _ 0 q (fun k hk => by simp only [Nat.zero_add]; rw [ite_eq_right_iff.mpr (fun h => by omega)])
        rw [hpre0, Nat.zero_add]
        rw [sumRange_shift (fun Q => if w2 * Q ≤ V ∧ q ≤ Q ∧ r ≤ V - w2 * Q then csWays m w1 (Q - q) * csWays m w2 (V - w2 * Q - r) else 0) q (V + 1 - q)]
        symm
        rw [← hsum_extend _ (V + 1 - q) (V + 1) (by omega) (fun Q' hlo _ => by
          have hnot : ¬(w2 * (q + Q') + r ≤ V) := by
            have : q + Q' ≤ w2 * (q + Q') := Nat.le_mul_of_pos_left _ hw2
            omega
          rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h))])]
        apply sumRange_congr 0 (V + 1 - q); intro Q' _
        simp only [Nat.zero_add]
        have hsubq : q + Q' - q = Q' := by omega
        have hcond : (w2 * (q + Q') + r ≤ V) ↔ (w2 * (q + Q') ≤ V ∧ q ≤ q + Q' ∧ r ≤ V - w2 * (q + Q')) := by omega
        by_cases hc : w2 * (q + Q') + r ≤ V
        · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hc)),
              ite_eq_left_iff.mpr (fun h => False.elim (h (hcond.1 hc))), hsubq]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hc h)),
              ite_eq_right_iff.mpr (fun h => False.elim (hc (hcond.2 h)))]
      · have hl0 : sumRange (fun Q' => if w2 * (q + Q') + r ≤ V then csWays m w1 Q' * csWays m w2 (V - w2 * (q + Q') - r) else 0) 0 (V + 1) = 0 :=
          hsum_zero_tail _ 0 (V + 1) (fun Q' _ => by
            simp only [Nat.zero_add]
            have : q + Q' ≤ w2 * (q + Q') := Nat.le_mul_of_pos_left _ hw2
            rw [ite_eq_right_iff.mpr (fun h => by omega)])
        have hr0 : sumRange (fun Q => if w2 * Q ≤ V ∧ q ≤ Q ∧ r ≤ V - w2 * Q then csWays m w1 (Q - q) * csWays m w2 (V - w2 * Q - r) else 0) 0 (V + 1) = 0 :=
          hsum_zero_tail _ 0 (V + 1) (fun Q hQ => by
            simp only [Nat.zero_add]
            rw [ite_eq_right_iff.mpr (fun h => by omega)])
        rw [hl0, hr0]

def csWaysWindow (L w1 w2 V qLo qLen maxR : Nat) : Nat :=
  let r1 := csRow w1 (qLo + qLen) L
  let r2 := csRow w2 maxR L
  sumRange (fun Q => r1[Q]?.getD 0 * r2[V - w2 * Q]?.getD 0) qLo qLen

theorem csWays_ge_window (L w1 w2 V qLo qLen maxR : Nat)
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2)
    (hqHi : qLo + qLen ≤ V / w2 + 1)
    (hrHi : ∀ Q, qLo ≤ Q → Q < qLo + qLen → V - w2 * Q ≤ maxR) :
    csWaysWindow L w1 w2 V qLo qLen maxR ≤ csWays L (w1 * w2) V := by
  unfold csWaysWindow
  rw [csWays_mul_eq w1 w2 hw1 hw2 L V]
  have h1 : sumRange (fun Q => (csRow w1 (qLo + qLen) L)[Q]?.getD 0 * (csRow w2 maxR L)[V - w2 * Q]?.getD 0) qLo qLen =
            sumRange (fun Q => csWays L w1 Q * csWays L w2 (V - w2 * Q)) qLo qLen := by
    apply sumRange_congr qLo qLen
    intro j hj
    rw [csRow_get w1 (qLo + qLen) hw1 L (qLo + j) (by omega),
        csRow_get w2 maxR hw2 L (V - w2 * (qLo + j)) (hrHi (qLo + j) (by omega) (by omega))]
  rw [h1]
  have hsp1 := sumRange_add (fun Q => csWays L w1 Q * csWays L w2 (V - w2 * Q)) 0 qLo (V / w2 + 1 - qLo)
  have hlen1 : qLo + (V / w2 + 1 - qLo) = V / w2 + 1 := by omega
  rw [hlen1, Nat.zero_add] at hsp1
  have hsp2 := sumRange_add (fun Q => csWays L w1 Q * csWays L w2 (V - w2 * Q)) qLo qLen (V / w2 + 1 - qLo - qLen)
  have hlen2 : qLen + (V / w2 + 1 - qLo - qLen) = V / w2 + 1 - qLo := by omega
  rw [hlen2] at hsp2
  omega

theorem csWays_w64_ok  : 2 ^ 128 ≤ csWays 23 64 569 := by
  have h := csWays_ge_window 23 8 8 569 50 22 169 (by omega) (by omega) (by omega) (fun Q h1 _ => by omega)
  exact Nat.le_trans (by decide : 2 ^ 128 ≤ csWaysWindow 23 8 8 569 50 22 169) h

theorem csWays_w80_ok  : 2 ^ 128 ≤ csWays 22 80 648 := by
  have h := csWays_ge_window 22 8 10 648 45 20 198 (by omega) (by omega) (by omega) (fun Q h1 _ => by omega)
  exact Nat.le_trans (by decide : 2 ^ 128 ≤ csWaysWindow 22 8 10 648 45 20 198) h

theorem csWays_w128_ok : 2 ^ 128 ≤ csWays 20 128 916 := by
  have h := csWays_ge_window 20 8 16 916 39 19 292 (by omega) (by omega) (by omega) (fun Q h1 _ => by omega)
  exact Nat.le_trans (by decide : 2 ^ 128 ≤ csWaysWindow 20 8 16 916 39 19 292) h

theorem csWays_w160_ok : 2 ^ 128 ≤ csWays 19 160 1163 := by
  have h := csWays_ge_window 19 10 16 1163 55 18 283 (by omega) (by omega) (by omega) (fun Q h1 _ => by omega)
  exact Nat.le_trans (by decide : 2 ^ 128 ≤ csWaysWindow 19 10 16 1163 55 18 283) h

theorem csWays_w1024_ok : 2 ^ 128 ≤ csWays 14 1024 6180 := by
  have h := csWays_ge_window 14 32 32 6180 180 14 420 (by omega) (by omega) (by omega) (fun Q h1 _ => by omega)
  exact Nat.le_trans (by decide : 2 ^ 128 ≤ csWaysWindow 14 32 32 6180 180 14 420) h


/-! ## Section 2: Concrete Deduplicated PORS Multiproof & Proved `A_max(H, k)` Ceiling -/

theorem pors_union_len_le :
    ∀ (subsets : List (List Nat)) (k : Nat),
      (∀ s ∈ subsets, s.length ≤ k) →
      subsets.flatten.length ≤ subsets.length * k
  | [], _, _ => by simp
  | s :: ss, k, h => by
      have hs : s.length ≤ k := h s (List.mem_cons_self ..)
      have hss : ss.flatten.length ≤ ss.length * k :=
        pors_union_len_le ss k (fun t ht => h t (List.mem_cons_of_mem s ht))
      show (s ++ ss.flatten).length ≤ (ss.length + 1) * k
      rw [List.length_append, Nat.succ_mul]
      omega

/-- Concrete one-level deduplicated Merkle multiproof index reducer:
    Given a strictly ascending list of active node indices at level `l`, pairs adjacent
    siblings `(2p, 2p+1)` into parent `p` (consuming 0 auth siblings), and lifts unpaired
    nodes `x` to parent `x / 2` (consuming 1 auth sibling). Returns `(parents, auth_consumed)`. -/
def porsIndexStep : List Nat → (List Nat × Nat)
  | [] => ([], 0)
  | [x] => ([x / 2], 1)
  | x :: y :: rest =>
      if x % 2 = 0 ∧ y = x + 1 then
        let (ps, a) := porsIndexStep rest
        (x / 2 :: ps, a)
      else
        let (ps, a) := porsIndexStep (y :: rest)
        (x / 2 :: ps, a + 1)

/-- **Proved Level Recurrence (NOT hypothesized!):**
    For EVERY list `xs`, `porsIndexStep xs = (ps, a)` satisfies:
      1. `xs.length + a = 2 * ps.length` (exact sibling balance!),
      2. `ps.length ≤ xs.length` (active count never increases!),
      3. `xs ≠ [] → ps ≠ []` (non-empty stays non-empty!). -/
theorem porsIndexStep_props :
    ∀ (xs : List Nat),
      let r := porsIndexStep xs
      xs.length + r.2 = 2 * r.1.length ∧
      r.1.length ≤ xs.length ∧
      (xs ≠ [] → r.1 ≠ []) := by
  have haux : ∀ (n : Nat) (xs : List Nat), xs.length ≤ n →
      let r := porsIndexStep xs
      xs.length + r.2 = 2 * r.1.length ∧
      r.1.length ≤ xs.length ∧
      (xs ≠ [] → r.1 ≠ []) := by
    intro n
    induction n with
    | zero =>
        intro xs hle
        cases xs with
        | nil => simp [porsIndexStep]
        | cons _ _ => simp at hle
    | succ m ih =>
        intro xs hle
        cases xs with
        | nil => simp [porsIndexStep]
        | cons x rest =>
            cases rest with
            | nil => simp [porsIndexStep]
            | cons y ys =>
                by_cases hpair : x % 2 = 0 ∧ y = x + 1
                · simp only [porsIndexStep, hpair, and_self, ite_true]
                  rcases ih ys (by simp at hle; omega) with ⟨hbal, hl, _⟩
                  refine ⟨by simp; omega, by simp; omega, by simp⟩
                · simp only [porsIndexStep, hpair, ite_false]
                  rcases ih (y :: ys) (by simp at hle; omega) with ⟨hbal, hl, _⟩
                  refine ⟨by simp at hbal ⊢; omega, by simp at hl ⊢; omega, by simp⟩
  intro xs
  exact haux xs.length xs (Nat.le_refl _)

/-- Strictly ascending list predicate. -/
def StrictlyAsc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ StrictlyAsc (y :: rest)

/-- Upper bound predicate on all elements of a list. -/
def AllLt (B : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x < B ∧ AllLt B xs

theorem allLt_of_strictlyAsc_len :
    ∀ (B : Nat) (xs : List Nat), StrictlyAsc xs → AllLt B xs → xs.length ≤ B := by
  intro B xs hasc hlt
  -- Prove stronger: if all elements are >= lo and < B, then xs.length <= B - lo
  have hgen : ∀ (lo : Nat) (ys : List Nat), StrictlyAsc ys → AllLt B ys →
      (∀ y ∈ ys, lo ≤ y) → ys.length ≤ B - lo := by
    intro lo ys
    induction ys generalizing lo with
    | nil => intro _ _ _; simp
    | cons a as ih =>
        intro ha hb hlo
        have ha_lt : a < B := hb.1
        have ha_ge : lo ≤ a := hlo a (List.mem_cons_self ..)
        cases as with
        | nil => simp; omega
        | cons b bs =>
            have hab : a < b := ha.1
            have htail_ge : ∀ y ∈ b :: bs, a + 1 ≤ y := by
              intro y hy
              -- Every element in a strictly ascending list starting at b is >= b > a
              have hge_head : ∀ (z : Nat) (zs : List Nat), StrictlyAsc (z :: zs) →
                  ∀ w ∈ z :: zs, z ≤ w := by
                intro z zs
                induction zs generalizing z with
                | nil =>
                    intro _ w hw
                    cases hw with
                    | head => exact Nat.le_refl z
                    | tail _ h => cases h
                | cons c cs ihz =>
                    intro hsc w hw
                    cases hw with
                    | head => exact Nat.le_refl z
                    | tail _ hw' =>
                        have hcw := ihz c hsc.2 w hw'
                        have hzc : z < c := hsc.1
                        omega
              have hby := hge_head b bs ha.2 y hy
              omega
            have ih_res := ih (a + 1) ha.2 hb.2 htail_ge
            show (b :: bs).length + 1 ≤ B - lo
            omega
  have h0 := hgen 0 xs hasc hlt (fun _ _ => Nat.zero_le _)
  omega

/-- `porsIndexStep` preserves `StrictlyAsc` and halves the element upper bound `2 * B → B`! -/
theorem porsIndexStep_asc_bound :
    ∀ (B : Nat) (xs : List Nat),
      StrictlyAsc xs → AllLt (2 * B) xs →
      let r := porsIndexStep xs
      StrictlyAsc r.1 ∧ AllLt B r.1 := by
  intro B xs hasc hlt
  have hhead : ∀ (ys : List Nat) (x : Nat),
      StrictlyAsc (x :: ys) → AllLt (2 * B) (x :: ys) →
      ∀ (p : Nat) (ps : List Nat), (porsIndexStep ys).1 = p :: ps →
        (¬(x % 2 = 0 ∧ ys.head? = some (x + 1)) → x / 2 < p) := by
    intro ys x hsc _ p ps hpeq hnp
    cases ys with
    | nil => simp [porsIndexStep] at hpeq
    | cons y rest =>
        cases rest with
        | nil =>
            simp [porsIndexStep] at hpeq
            rcases hpeq with ⟨rfl, _⟩
            have hxy : x < y := hsc.1
            have hnotpair : ¬(x % 2 = 0 ∧ y = x + 1) := by
              intro hp; apply hnp; simp [hp.1, hp.2]
            omega
        | cons z zs =>
            simp only [porsIndexStep] at hpeq
            split at hpeq
            · simp at hpeq
              rcases hpeq with ⟨rfl, _⟩
              have hxy : x < y := hsc.1
              have hnotpair : ¬(x % 2 = 0 ∧ y = x + 1) := by
                intro hp; apply hnp; simp [hp.1, hp.2]
              omega
            · simp at hpeq
              rcases hpeq with ⟨rfl, _⟩
              have hxy : x < y := hsc.1
              have hnotpair : ¬(x % 2 = 0 ∧ y = x + 1) := by
                intro hp; apply hnp; simp [hp.1, hp.2]
              omega
  have haux : ∀ (n : Nat) (xs : List Nat), xs.length ≤ n →
      StrictlyAsc xs → AllLt (2 * B) xs →
      let r := porsIndexStep xs
      StrictlyAsc r.1 ∧ AllLt B r.1 := by
    intro n
    induction n with
    | zero =>
        intro xs hlen _ _
        cases xs with
        | nil => simp [porsIndexStep, StrictlyAsc, AllLt]
        | cons _ _ => simp at hlen
    | succ m ih =>
        intro xs hlen hasc hlt
        cases xs with
        | nil => simp [porsIndexStep, StrictlyAsc, AllLt]
        | cons x rest =>
            cases rest with
            | nil =>
                simp only [porsIndexStep, StrictlyAsc, AllLt]
                exact ⟨trivial, by have := hlt.1; omega, trivial⟩
            | cons y ys =>
                by_cases hpair : x % 2 = 0 ∧ y = x + 1
                · simp only [porsIndexStep, hpair, and_self, ite_true]
                  have hrest_asc : StrictlyAsc ys := by
                    cases ys with
                    | nil => trivial
                    | cons _ _ => exact hasc.2.2
                  have hrest_lt : AllLt (2 * B) ys := hlt.2.2
                  rcases ih ys (by simp at hlen; omega) hrest_asc hrest_lt with ⟨ih_asc, ih_lt⟩
                  refine ⟨?_, by have := hlt.1; omega, ih_lt⟩
                  cases hpeq : (porsIndexStep ys).1 with
                  | nil => trivial
                  | cons p ps =>
                      rw [hpeq] at ih_asc
                      refine ⟨?_, ih_asc⟩
                      cases ys with
                      | nil => simp [porsIndexStep] at hpeq
                      | cons z zs =>
                          have hyz : y < z := hasc.2.1
                          have hfp : p = z / 2 := by
                            cases zs with
                            | nil => simp [porsIndexStep] at hpeq; exact hpeq.1.symm
                            | cons w ws =>
                                simp only [porsIndexStep] at hpeq
                                split at hpeq <;> (simp at hpeq; exact hpeq.1.symm)
                          rw [hfp]
                          omega
                · simp only [porsIndexStep, hpair, ite_false]
                  rcases ih (y :: ys) (by simp at hlen; omega) hasc.2 hlt.2 with ⟨ih_asc, ih_lt⟩
                  refine ⟨?_, by have := hlt.1; omega, ih_lt⟩
                  cases hpeq : (porsIndexStep (y :: ys)).1 with
                  | nil => trivial
                  | cons p ps =>
                      rw [hpeq] at ih_asc
                      refine ⟨?_, ih_asc⟩
                      apply hhead (y :: ys) x hasc hlt p ps hpeq
                      intro hp
                      apply hpair
                      simp only [List.head?_cons, Option.some.injEq] at hp
                      exact hp
  exact haux xs.length xs (Nat.le_refl _) hasc hlt

/-- Multi-level concrete PORS index climb returning `(final_indices, total_auth_consumed)`. -/
def porsIndexClimb : Nat → List Nat → (List Nat × Nat)
  | 0, xs => (xs, 0)
  | n + 1, xs =>
      let (ps, a0) := porsIndexStep xs
      let (top, aRest) := porsIndexClimb n ps
      (top, a0 + aRest)

def porsAmax (H k c : Nat) : Nat := k * (H - c) + (2 ^ c - k)

/-- **Theorem 2 (PROVED Concrete PORS Multiproof Ceiling `A_max(H, k)` — Zero Unproved Hypotheses!):**
    For ANY strictly ascending non-empty list `S` of `k = S.length` indices `< 2^H`,
    the concrete deduplicated multiproof algorithm `porsIndexClimb H S` reduces `S` to
    the single root `[0]` and consumes AT MOST `porsAmax H k c` authentication nodes
    (whenever `c ≤ H` and `k ≤ 2^c`). -/
theorem concrete_pors_amax_ceiling :
    ∀ (H c : Nat) (S : List Nat),
      c ≤ H → S.length ≤ 2 ^ c → S ≠ [] → StrictlyAsc S → AllLt (2 ^ H) S →
      (porsIndexClimb H S).1.length = 1 ∧
      (porsIndexClimb H S).2 ≤ porsAmax H S.length c := by
  intro H c S hc hkc hne hasc hlt
  -- Define concrete sequences directly from iterating `porsIndexClimb`!
  have hclimb_step : ∀ (l : Nat) (xs : List Nat),
      (porsIndexClimb (l + 1) xs).1 = (porsIndexStep (porsIndexClimb l xs).1).1 := by
    intro l
    induction l with
    | zero => intro xs; rfl
    | succ r ih =>
        intro xs
        show (porsIndexClimb (r + 1) (porsIndexStep xs).1).1 =
             (porsIndexStep (porsIndexClimb r (porsIndexStep xs).1).1).1
        exact ih (porsIndexStep xs).1
  have hclimb_auth : ∀ (l : Nat) (xs : List Nat),
      (porsIndexClimb (l + 1) xs).2 =
      (porsIndexClimb l xs).2 + (porsIndexStep (porsIndexClimb l xs).1).2 := by
    intro l
    induction l with
    | zero => intro xs; simp [porsIndexClimb]
    | succ r ih =>
        intro xs
        show (porsIndexStep xs).2 + (porsIndexClimb (r + 1) (porsIndexStep xs).1).2 =
             ((porsIndexStep xs).2 + (porsIndexClimb r (porsIndexStep xs).1).2) +
             (porsIndexStep (porsIndexClimb r (porsIndexStep xs).1).1).2
        rw [ih (porsIndexStep xs).1]
        omega
  let state : Nat → List Nat := fun l => (porsIndexClimb l S).1
  -- Prove invariant at every level l <= H: StrictlyAsc, AllLt (2^(H-l)), non-empty, len <= S.length
  have hinv : ∀ l, l ≤ H →
      StrictlyAsc (state l) ∧ AllLt (2 ^ (H - l)) (state l) ∧
      state l ≠ [] ∧ (state l).length ≤ S.length := by
    intro l hl
    induction l with
    | zero =>
        exact ⟨hasc, hlt, hne, Nat.le_refl _⟩
    | succ r ih =>
        rcases ih (by omega) with ⟨hr_asc, hr_lt, hr_ne, hr_len⟩
        have hst : state (r + 1) = (porsIndexStep (state r)).1 := hclimb_step r S
        rw [hst]
        have hpow : 2 ^ (H - r) = 2 * 2 ^ (H - (r + 1)) := by
          have : H - r = (H - (r + 1)) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        rw [hpow] at hr_lt
        rcases porsIndexStep_asc_bound (2 ^ (H - (r + 1))) (state r) hr_asc hr_lt with ⟨h1, h2⟩
        rcases porsIndexStep_props (state r) with ⟨_, hle, hne'⟩
        exact ⟨h1, h2, hne' hr_ne, Nat.le_trans hle hr_len⟩
  -- At l = H, AllLt (2^0 = 1) + StrictlyAsc + non-empty => length = 1!
  have htop_len : (state H).length = 1 := by
    rcases hinv H (Nat.le_refl H) with ⟨hHa, hHl, hHne, _⟩
    have hsub : H - H = 0 := Nat.sub_self H
    rw [hsub, Nat.pow_zero] at hHl
    have hle1 := allLt_of_strictlyAsc_len 1 (state H) hHa hHl
    cases hst : state H with
    | nil => exact False.elim (hHne hst)
    | cons _ _ => rw [hst] at hle1; simp at hle1; simp [hle1]
  refine ⟨htop_len, ?_⟩
  -- Now prove the exact telescoping + split bound directly on (porsIndexClimb H S).2!
  have htel : ∀ n, (porsIndexClimb n S).2 + S.length =
      (List.range n).foldl (fun acc l => acc + (state (l + 1)).length) 0 + (state n).length := by
    intro n
    induction n with
    | zero => simp [porsIndexClimb, state]
    | succ r ih =>
        rw [hclimb_auth r S, List.range_succ, List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
        have hbal := (porsIndexStep_props (state r)).1
        have hst : state (r + 1) = (porsIndexStep (state r)).1 := hclimb_step r S
        have hst_def : (porsIndexClimb r S).1 = state r := rfl
        rw [hst_def]
        rw [← hst] at hbal
        omega
  have hfold_bound : (List.range H).foldl (fun acc l => acc + (state (l + 1)).length) 0 + 1 ≤
      S.length * (H - c) + 2 ^ c := by
    have hsplit_range : ∀ a b (g : Nat → Nat),
        (List.range (a + b)).foldl (fun acc l => acc + g l) 0 =
        (List.range a).foldl (fun acc l => acc + g l) 0 +
        (List.range b).foldl (fun acc l => acc + g (a + l)) 0 := by
      intro a b g
      induction b with
      | zero => simp
      | succ t iht =>
          have heq : a + (t + 1) = (a + t) + 1 := by omega
          rw [heq, List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          omega
    have hfold_le : ∀ n (f g : Nat → Nat), (∀ l, l < n → f l ≤ g l) →
        (List.range n).foldl (fun acc l => acc + f l) 0 ≤
        (List.range n).foldl (fun acc l => acc + g l) 0 := by
      intro n f g hfg
      induction n with
      | zero => exact Nat.le_refl 0
      | succ r ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_append]
          simp only [List.foldl_cons, List.foldl_nil]
          have h1 := ih (fun l hl => hfg l (Nat.lt_succ_of_lt hl))
          have h2 := hfg r (Nat.lt_succ_self r)
          omega
    have hrev : ∀ n (g : Nat → Nat), (∀ j, j < n → g j ≤ 2 ^ (n - 1 - j)) →
        (List.range n).foldl (fun acc j => acc + g j) 0 + 1 ≤ 2 ^ n := by
      intro n g hg
      induction n generalizing g with
      | zero => simp
      | succ t iht =>
          have h1t : t + 1 = 1 + t := by omega
          rw [h1t, hsplit_range 1 t g]
          simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
          have h0 : g 0 ≤ 2 ^ t := by
            have hgt := hg 0 (by omega)
            have hsub : t + 1 - 1 - 0 = t := by omega
            rw [hsub] at hgt
            exact hgt
          have hrest : (List.range t).foldl (fun acc j => acc + g (1 + j)) 0 + 1 ≤ 2 ^ t := by
            apply iht (fun j => g (1 + j))
            intro j hj
            have hgt := hg (1 + j) (by omega)
            have hsub : t + 1 - 1 - (1 + j) = t - 1 - j := by omega
            rw [hsub] at hgt
            exact hgt
          have hpow : 2 ^ (1 + t) = 2 ^ t + 2 ^ t := by
            have : 1 + t = t + 1 := by omega
            rw [this, Nat.pow_succ]; omega
          omega
    have hrc : (H - c) + c = H := Nat.sub_add_cancel hc
    have hsplitH : (List.range H).foldl (fun acc l => acc + (state (l + 1)).length) 0 =
        (List.range (H - c)).foldl (fun acc l => acc + (state (l + 1)).length) 0 +
        (List.range c).foldl (fun acc l => acc + (state ((H - c) + l + 1)).length) 0 := by
      have h1 := hsplit_range (H - c) c (fun l => (state (l + 1)).length)
      rw [hrc] at h1
      exact h1
    rw [hsplitH]
    have hp1 : (List.range (H - c)).foldl (fun acc l => acc + (state (l + 1)).length) 0 ≤ S.length * (H - c) := by
      have hconst : ∀ n, (List.range n).foldl (fun acc _ => acc + S.length) 0 = S.length * n := by
        intro n; induction n with
        | zero => simp
        | succ t iht => rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; rw [iht, Nat.mul_succ]
      calc (List.range (H - c)).foldl (fun acc l => acc + (state (l + 1)).length) 0
          ≤ (List.range (H - c)).foldl (fun acc _ => acc + S.length) 0 :=
            hfold_le (H - c) _ _ (fun l hl => (hinv (l + 1) (by omega)).2.2.2)
        _ = S.length * (H - c) := hconst (H - c)
    have hp2 : (List.range c).foldl (fun acc l => acc + (state ((H - c) + l + 1)).length) 0 + 1 ≤ 2 ^ c := by
      apply hrev c (fun l => (state ((H - c) + l + 1)).length)
      intro j hj
      rcases hinv ((H - c) + j + 1) (by omega) with ⟨ha, hl, _, _⟩
      have hlen := allLt_of_strictlyAsc_len _ _ ha hl
      have hsub : H - ((H - c) + j + 1) = c - 1 - j := by omega
      rw [hsub] at hlen
      exact hlen
    omega
  have htelH := htel H
  have hsn : (state H).length = 1 := htop_len
  rw [hsn] at htelH
  unfold porsAmax
  omega

theorem porsIndexClimb_asc_bound :
    ∀ (H : Nat) (S : List Nat), StrictlyAsc S → AllLt (2 ^ H) S →
      StrictlyAsc (porsIndexClimb H S).1 ∧ AllLt 1 (porsIndexClimb H S).1
  | 0, _, ha, hl => ⟨ha, hl⟩
  | n + 1, S, ha, hl => by
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
      rw [hpow] at hl
      rcases porsIndexStep_asc_bound (2 ^ n) S ha hl with ⟨h1, h2⟩
      exact porsIndexClimb_asc_bound n (porsIndexStep S).1 h1 h2

/-- The concrete multiproof reducer ends at exactly the root index list `[0]`. -/
theorem concrete_pors_root_index (H : Nat) (S : List Nat)
    (hne : S ≠ []) (hasc : StrictlyAsc S) (hlt : AllLt (2 ^ H) S) :
    (porsIndexClimb H S).1 = [0] := by
  have h1 := (concrete_pors_amax_ceiling H H S (Nat.le_refl _)
    (allLt_of_strictlyAsc_len _ _ hasc hlt) hne hasc hlt).1
  have h2 := (porsIndexClimb_asc_bound H S hasc hlt).2
  cases hc : (porsIndexClimb H S).1 with
  | nil => rw [hc] at h1; simp at h1
  | cons x xs =>
      rw [hc] at h1 h2
      cases xs with
      | nil =>
          have hx : x < 1 := h2.1
          have hx0 : x = 0 := by omega
          rw [hx0]
      | cons _ _ => simp at h1

/-! ## Section 3: Concrete Cryptographic Oracles, `climbMerkle`, and `verifyHypertree` -/

abbrev Hash16 := Fin (2 ^ 128)
abbrev Hash32 := Nat

structure Params where
  b    : Nat
  Hp   : Nat
  k    : Nat
  aMax : Nat
  d    : Nat
  hL   : Nat → Nat
  wL   : Nat → Nat
  LL   : Nat → Nat
  VL   : Nat → Nat

/-- Concrete keyed BLAKE3 oracle interface matching Section 3.1 (decoupled `K_J` + `H_COMMIT`!). -/
structure Oracles where
  prfPair   : Hash32 → Nat → Nat → Nat → Nat → Nat → (Hash16 × Hash16)  -- 0x01
  porsLeaf  : Hash32 → Nat → Nat → Hash16 → Hash16                       -- 0x02
  chainStep : Hash32 → Nat → Nat → Nat → Nat → Nat → Hash16 → Hash16    -- 0x03
  wotsOtk   : Hash32 → Nat → Nat → Nat → List Hash16 → Hash16            -- 0x04
  node      : Hash32 → Nat → Nat → Nat → Nat → Hash16 → Hash16 → Hash16  -- 0x05
  hMsg      : Hash32 → Hash16 → Nat → Hash16 → Nat → Hash32              -- 0x09+0x07 (pkSeed, R, J, root, M)
  hSubset   : Hash32 → Hash16 → Nat → Hash32 → List Nat                  -- 0x0A+0x08 (pkSeed, K_J, J, mu)
  hCommit   : Hash32 → Nat → Hash16 → Hash16 → Hash16                    -- 0x0C (pkSeed, J, K_J, root_PORS)
  unrankV   : Nat → Nat → Nat → Hash16 → List Nat                        -- WOTS-CS* unranking

/-- Explicit `UnrankSpec` linking `O.unrankV` to exact constant-sum injectivity (verified in Python). -/
structure UnrankSpec (P : Params) (O : Oracles) : Prop where
  len_ok : ∀ l x, (O.unrankV (P.LL l) (P.wL l) (P.VL l) x).length = P.LL l
  sum_ok : ∀ l x, listSum (O.unrankV (P.LL l) (P.wL l) (P.VL l) x) = P.VL l
  bnd_ok : ∀ l x i (h : i < (O.unrankV (P.LL l) (P.wL l) (P.VL l) x).length),
             (O.unrankV (P.LL l) (P.wL l) (P.VL l) x)[i]'h ≤ P.wL l - 1
  inj_ok : ∀ l x y, x ≠ y →
             O.unrankV (P.LL l) (P.wL l) (P.VL l) x ≠ O.unrankV (P.LL l) (P.wL l) (P.VL l) y

theorem csUnrank_inj (L w V r1 r2 : Nat)
    (h1 : r1 < csWays L w V) (h2 : r2 < csWays L w V)
    (he : csUnrank L w V r1 = csUnrank L w V r2) : r1 = r2 := by
  have a : csRank w (csUnrank L w V r1) V = r1 := (csUnrank_props L w V r1 h1).2.2.2
  have b : csRank w (csUnrank L w V r2) V = r2 := (csUnrank_props L w V r2 h2).2.2.2
  rw [he] at a
  exact a.symm.trans b

/-- **`UnrankSpec` is inhabited (closes Round-2 P0.1):** whenever `O.unrankV` is the constructive
    lexicographic unranker `csUnrank` on the 128-bit value and every layer's slice has at least
    `2^128` codewords, all four `UnrankSpec` fields hold. -/
theorem unrankSpec_of_csUnrank (P : Params) (O : Oracles)
    (hO : ∀ L w V (x : Hash16), O.unrankV L w V x = csUnrank L w V x.val)
    (hways : ∀ l, 2 ^ 128 ≤ csWays (P.LL l) (P.wL l) (P.VL l)) : UnrankSpec P O where
  len_ok := fun l x => by
    rw [hO]; exact (csUnrank_props _ _ _ _ (Nat.lt_of_lt_of_le x.isLt (hways l))).1
  sum_ok := fun l x => by
    rw [hO]; exact (csUnrank_props _ _ _ _ (Nat.lt_of_lt_of_le x.isLt (hways l))).2.1
  bnd_ok := fun l x i h => by
    have hp := (csUnrank_props _ _ _ _ (Nat.lt_of_lt_of_le x.isLt (hways l))).2.2.1
    have h' : i < (csUnrank (P.LL l) (P.wL l) (P.VL l) x.val).length := by rw [← hO]; exact h
    have hb := hp i h'
    simp only [hO]
    exact hb
  inj_ok := fun l x y hne heq => by
    rw [hO, hO] at heq
    exact hne (Fin.ext (csUnrank_inj _ _ _ _ _
      (Nat.lt_of_lt_of_le x.isLt (hways l)) (Nat.lt_of_lt_of_le y.isLt (hways l)) heq))

/-- Flagship uniform `W64-CS*` parameters (`[8,8,8,18]`, `L=23`, `V=569`). -/
def paramsUniformW64 : Params :=
  { b := 42, Hp := 17, k := 13, aMax := 172, d := 4,
    hL := fun l => if l = 3 then 18 else 8, wL := fun _ => 64, LL := fun _ => 23, VL := fun _ => 569 }

/-- Oracle record whose only meaningful field is the real unranker; the hash fields are dummies,
    used solely to witness that the `UnrankSpec` interface is satisfiable. -/
def csOracles : Oracles :=
  { prfPair := fun _ _ _ _ _ _ => (0, 0), porsLeaf := fun _ _ _ _ => 0,
    chainStep := fun _ _ _ _ _ _ _ => 0, wotsOtk := fun _ _ _ _ _ => 0,
    node := fun _ _ _ _ _ _ _ => 0, hMsg := fun _ _ _ _ _ => 0, hSubset := fun _ _ _ _ => [],
    hCommit := fun _ _ _ _ => 0, unrankV := fun L w V x => csUnrank L w V x.val }

theorem unrankSpec_dpors42s_inhabited : UnrankSpec paramsUniformW64 csOracles :=
  unrankSpec_of_csUnrank _ _ (fun _ _ _ _ => rfl) (fun _ => csWays_w64_ok)

def walkChain (O : Oracles) (pkSeed : Hash32) (layer chain tree leaf startStep : Nat) :
    Nat → Hash16 → Hash16
  | 0, x => x
  | s + 1, x =>
      walkChain O pkSeed layer chain tree leaf (startStep + 1) s
        (O.chainStep pkSeed layer chain tree leaf startStep x)

theorem walkChain_add (O : Oracles) (pkSeed : Hash32) (layer chain tree leaf : Nat) :
    ∀ a b start x,
      walkChain O pkSeed layer chain tree leaf (startStep := start + a) b
        (walkChain O pkSeed layer chain tree leaf start a x) =
      walkChain O pkSeed layer chain tree leaf start (a + b) x
  | 0, b, start, x => by simp [walkChain]
  | a + 1, b, start, x => by
      have h1 : start + (a + 1) = (start + 1) + a := by omega
      have h2 : a + 1 + b = (a + b) + 1 := by omega
      rw [h1, h2]
      simp only [walkChain]
      exact walkChain_add O pkSeed layer chain tree leaf a b (start + 1)
        (O.chainStep pkSeed layer chain tree leaf start x)

def wotsVerifyTops (O : Oracles) (pkSeed : Hash32) (layer tree leaf w : Nat)
    (v : List Nat) (sigElems : List Hash16) : List Hash16 :=
  (List.range v.length).map fun c =>
    let vc := v[c]?.getD 0
    let elem := sigElems[c]?.getD 0
    walkChain O pkSeed layer c tree leaf ((w - 1) - vc) vc elem

def wotsHonestTops (O : Oracles) (pkSeed : Hash32) (layer tree leaf w : Nat)
    (sks : List Hash16) : List Hash16 :=
  (List.range sks.length).map fun c =>
    walkChain O pkSeed layer c tree leaf 0 (w - 1) (sks[c]?.getD 0)

def wotsSignElems (O : Oracles) (pkSeed : Hash32) (layer tree leaf w : Nat)
    (v : List Nat) (sks : List Hash16) : List Hash16 :=
  (List.range v.length).map fun c =>
    let vc := v[c]?.getD 0
    walkChain O pkSeed layer c tree leaf 0 ((w - 1) - vc) (sks[c]?.getD 0)

theorem wots_cs_layer_complete (O : Oracles) (pkSeed : Hash32) (layer tree leaf w : Nat)
    (v : List Nat) (sks : List Hash16)
    (hlen : v.length = sks.length)
    (hbnd : ∀ c (h : c < v.length), v[c]'h ≤ w - 1) :
    wotsVerifyTops O pkSeed layer tree leaf w v (wotsSignElems O pkSeed layer tree leaf w v sks) =
    wotsHonestTops O pkSeed layer tree leaf w sks := by
  unfold wotsVerifyTops wotsSignElems wotsHonestTops
  rw [hlen]
  apply List.map_congr_left
  intro c hc
  rw [List.mem_range] at hc
  have hcv : c < v.length := by omega
  have hvb : v[c]'hcv ≤ w - 1 := hbnd c hcv
  have hget_v : (v[c]?.getD 0) = v[c]'hcv := by simp [List.getElem?_eq_getElem hcv]
  have hget_s : (sks[c]?.getD 0) = sks[c]'hc := by simp [List.getElem?_eq_getElem hc]
  dsimp only
  rw [List.getElem?_map, List.getElem?_range hc]
  simp only [Option.map_some, Option.getD_some, hget_v, hget_s]
  have hadd := walkChain_add O pkSeed layer c tree leaf ((w - 1) - v[c]'hcv) (v[c]'hcv) 0 (sks[c]'hc)
  have h0 : 0 + ((w - 1) - v[c]'hcv) = (w - 1) - v[c]'hcv := Nat.zero_add _
  have hsum : ((w - 1) - v[c]'hcv) + v[c]'hcv = w - 1 := Nat.sub_add_cancel hvb
  rw [h0, hsum] at hadd
  exact hadd

/-- Two different `NODE` inputs at one address with equal output.
    KNOWN WEAKNESS (Round 3): with 128-bit outputs such a pair exists for every oracle by counting,
    so this proposition is always true and carries no information by itself. The extractor
    lemmas below prove more (one input comes from the honest climb, the other from the forgery),
    but that provenance is not recorded in this predicate. The same holds for `OtkCollision` and
    `PorsLeafCollision`. -/
def NodeCollision (O : Oracles) (pkSeed : Hash32) : Prop :=
  ∃ layer height tree idx l1 r1 l2 r2,
    (l1 ≠ l2 ∨ r1 ≠ r2) ∧
    O.node pkSeed layer height tree idx l1 r1 = O.node pkSeed layer height tree idx l2 r2

/-- Concrete explicit `WOTS_OTK` collision witness. -/
def OtkCollision (O : Oracles) (pkSeed : Hash32) : Prop :=
  ∃ layer tree leaf tops1 tops2,
    tops1 ≠ tops2 ∧
    O.wotsOtk pkSeed layer tree leaf tops1 = O.wotsOtk pkSeed layer tree leaf tops2

/-- Concrete explicit `CHAIN_STEP` collision or backward-walk break witness. -/
def ChainBreak (P : Params) (O : Oracles) (pkSeed : Hash32)
    (honWotsSk : Nat → Nat → Nat → List Hash16) (htWots : List (List Hash16)) : Prop :=
  ∃ layer tree leaf c sStart steps,
    -- The value is the forged signature's own chain element at the layer's real base `P.wL layer`;
    -- it differs from the honest chain value at the same position yet reaches the honest top.
    (sStart + steps = P.wL layer - 1) ∧
    walkChain O pkSeed layer c tree leaf sStart steps ((htWots[layer]?.getD [])[c]?.getD 0) =
      walkChain O pkSeed layer c tree leaf 0 (P.wL layer - 1) ((honWotsSk layer tree leaf)[c]?.getD 0) ∧
    (htWots[layer]?.getD [])[c]?.getD 0 ≠
      walkChain O pkSeed layer c tree leaf 0 sStart ((honWotsSk layer tree leaf)[c]?.getD 0)

/-- Concrete Merkle climb. -/
def climbMerkle (O : Oracles) (pkSeed : Hash32) (layer tree : Nat) :
    Nat → Nat → Hash16 → List Hash16 → Hash16
  | _, _, node, [] => node
  | height, idx, node, sib :: rest =>
      let parent :=
        if idx % 2 = 0 then
          O.node pkSeed layer height tree (idx / 2) node sib
        else
          O.node pkSeed layer height tree (idx / 2) sib node
      climbMerkle O pkSeed layer tree (height + 1) (idx / 2) parent rest

/-- **Theorem 3A (Concrete `climbMerkle` Collision Extractor — Both Differing-Leaf & Differing-Auth!):**
    If two climbs of equal length at the same `(layer, tree, height, idx)` reach the same root
    while differing in EITHER their starting node OR their authentication path, then there exists
    an explicit `NodeCollision` at some level along the climb! -/
theorem climbMerkle_extract_collision (O : Oracles) (pkSeed : Hash32) (layer tree : Nat) :
    ∀ (height idx : Nat) (n1 n2 : Hash16) (a1 a2 : List Hash16),
      a1.length = a2.length →
      (n1 ≠ n2 ∨ a1 ≠ a2) →
      climbMerkle O pkSeed layer tree height idx n1 a1 =
      climbMerkle O pkSeed layer tree height idx n2 a2 →
      NodeCollision O pkSeed
  | _, _, n1, n2, [], [], _, hdiff, heq => by
      simp [climbMerkle] at heq
      rcases hdiff with hne | hane
      · exact False.elim (hne heq)
      · exact False.elim (hane rfl)
  | height, idx, n1, n2, s1 :: r1, s2 :: r2, hlen, hdiff, heq => by
      simp only [climbMerkle] at heq
      let p1 := if idx % 2 = 0 then O.node pkSeed layer height tree (idx / 2) n1 s1
                else O.node pkSeed layer height tree (idx / 2) s1 n1
      let p2 := if idx % 2 = 0 then O.node pkSeed layer height tree (idx / 2) n2 s2
                else O.node pkSeed layer height tree (idx / 2) s2 n2
      by_cases hp : p1 = p2
      · by_cases hns : n1 = n2 ∧ s1 = s2
        · -- Both current node & sibling match, so remainder `r1 ≠ r2`!
          have hrne : r1 ≠ r2 := by
            rcases hdiff with hn | ha
            · exact False.elim (hn hns.1)
            · intro hreq; apply ha; rw [hns.2, hreq]
          exact climbMerkle_extract_collision O pkSeed layer tree (height + 1) (idx / 2)
            p1 p2 r1 r2 (Nat.succ.inj hlen) (Or.inr hrne) heq
        · -- Current `(n1, s1) ≠ (n2, s2)` yet `p1 = p2` => EXPLICIT `NodeCollision`!
          have hne_pair : n1 ≠ n2 ∨ s1 ≠ s2 := by
            apply Classical.byContradiction
            intro hno; apply hns
            exact ⟨Classical.byContradiction (fun h => hno (Or.inl h)),
                   Classical.byContradiction (fun h => hno (Or.inr h))⟩
          by_cases heven : idx % 2 = 0
          · simp only [p1, p2, heven, ite_true] at hp
            exact ⟨layer, height, tree, idx / 2, n1, s1, n2, s2, hne_pair, hp⟩
          · simp only [p1, p2, heven, ite_false] at hp
            exact ⟨layer, height, tree, idx / 2, s1, n1, s2, n2, hne_pair.symm, hp⟩
      · exact climbMerkle_extract_collision O pkSeed layer tree (height + 1) (idx / 2)
          p1 p2 r1 r2 (Nat.succ.inj hlen) (Or.inl hp) heq

/-- Concrete `WOTS-CS*` same-root differing-elements break extractor (for SUF-CMA!) -/
theorem wots_same_root_diff_sig_break (O : Oracles) (pkSeed : Hash32)
    (honWotsSk : Nat → Nat → Nat → List Hash16)
    (layer tree leaf w : Nat) (v : List Nat) (sig1 : List Hash16)
    (hlen_sig : sig1.length = v.length)
    (hlen_sk  : (honWotsSk layer tree leaf).length = v.length)
    (hbnd     : ∀ c (h : c < v.length), v[c]'h ≤ w - 1)
    (hne      : sig1 ≠ wotsSignElems O pkSeed layer tree leaf w v (honWotsSk layer tree leaf))
    (hotk     : O.wotsOtk pkSeed layer tree leaf (wotsVerifyTops O pkSeed layer tree leaf w v sig1) =
                O.wotsOtk pkSeed layer tree leaf (wotsHonestTops O pkSeed layer tree leaf w (honWotsSk layer tree leaf)))
    (P : Params) (htWots : List (List Hash16))
    (hw : w = P.wL layer) (hsig : sig1 = htWots[layer]?.getD []) :
    OtkCollision O pkSeed ∨ ChainBreak P O pkSeed honWotsSk htWots := by
  by_cases htops : wotsVerifyTops O pkSeed layer tree leaf w v sig1 =
                   wotsHonestTops O pkSeed layer tree leaf w (honWotsSk layer tree leaf)
  · right
    -- Since `sig1 ≠ honSign` and equal length `v.length`, there exists an index `c < v.length` where they differ!
    have hlen_hon : (wotsSignElems O pkSeed layer tree leaf w v (honWotsSk layer tree leaf)).length = v.length := by
      simp [wotsSignElems]
    have hex : ∃ (c : Nat) (h : c < v.length),
        sig1[c]?.getD 0 ≠ (wotsSignElems O pkSeed layer tree leaf w v (honWotsSk layer tree leaf))[c]?.getD 0 := by
      apply Classical.byContradiction
      intro hno; apply hne
      apply List.ext_getElem (by omega)
      intro i hi1 hi2
      have hiv : i < v.length := by omega
      apply Classical.byContradiction
      intro hne_i
      apply hno
      refine ⟨i, hiv, ?_⟩
      simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some]
      exact hne_i
    rcases hex with ⟨c, hc, hdiff_c⟩
    have hvb := hbnd c hc
    have hcs : c < (honWotsSk layer tree leaf).length := by omega
    have hidx := congrArg (fun l => l[c]?.getD 0) htops
    unfold wotsVerifyTops wotsHonestTops at hidx
    rw [List.getElem?_map, List.getElem?_range hc, List.getElem?_map, List.getElem?_range hcs] at hidx
    simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hc] at hidx
    have hhon_c : (wotsSignElems O pkSeed layer tree leaf w v (honWotsSk layer tree leaf))[c]?.getD 0 =
        walkChain O pkSeed layer c tree leaf 0 ((w - 1) - v[c]'hc) ((honWotsSk layer tree leaf)[c]?.getD 0) := by
      unfold wotsSignElems
      rw [List.getElem?_map, List.getElem?_range hc]
      simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hc]
    rw [hhon_c] at hdiff_c
    refine ⟨layer, tree, leaf, c, (w - 1) - v[c]'hc, v[c]'hc, ?_, ?_, ?_⟩
    · rw [← hw]; exact Nat.sub_add_cancel hvb
    · rw [← hw, ← hsig]; exact hidx
    · rw [← hsig]; exact hdiff_c
  · left
    exact ⟨layer, tree, leaf, wotsVerifyTops O pkSeed layer tree leaf w v sig1,
      wotsHonestTops O pkSeed layer tree leaf w (honWotsSk layer tree leaf), htops, hotk⟩

/-- Concrete `WOTS-CS*` distinct-root forgery break extractor (using `UnrankSpec` + `wots_cs_no_forward_forge`!). -/
theorem wots_diff_root_break (P : Params) (O : Oracles) (U : UnrankSpec P O)
    (pkSeed : Hash32) (honWotsSk : Nat → Nat → Nat → List Hash16)
    (layer tree leaf : Nat) (rHon rStar : Hash16) (sigStar : List Hash16)
    (hlen_sk : (honWotsSk layer tree leaf).length = P.LL layer)
    (hne_r   : rStar ≠ rHon)
    (hotk    : O.wotsOtk pkSeed layer tree leaf
                 (wotsVerifyTops O pkSeed layer tree leaf (P.wL layer)
                   (O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) rStar) sigStar) =
               O.wotsOtk pkSeed layer tree leaf
                 (wotsHonestTops O pkSeed layer tree leaf (P.wL layer) (honWotsSk layer tree leaf))) :
    OtkCollision O pkSeed ∨
    (∃ (c : Nat) (h : c < P.LL layer),
      let vH := O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) rHon
      let vS := O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) rStar
      (P.wL layer - 1) - vS[c]'(by rw [U.len_ok]; exact h) <
        (P.wL layer - 1) - vH[c]'(by rw [U.len_ok]; exact h) ∧
      walkChain O pkSeed layer c tree leaf
        ((P.wL layer - 1) - vS[c]'(by rw [U.len_ok]; exact h))
        (vS[c]'(by rw [U.len_ok]; exact h))
        (sigStar[c]?.getD 0) =
      walkChain O pkSeed layer c tree leaf 0 (P.wL layer - 1) ((honWotsSk layer tree leaf)[c]?.getD 0)) := by
  let vH := O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) rHon
  let vS := O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) rStar
  by_cases htops : wotsVerifyTops O pkSeed layer tree leaf (P.wL layer) vS sigStar =
                   wotsHonestTops O pkSeed layer tree leaf (P.wL layer) (honWotsSk layer tree leaf)
  · right
    have hne_v : vH ≠ vS := U.inj_ok layer rHon rStar (Ne.symm hne_r)
    have hlen_v : vH.length = vS.length := by rw [U.len_ok, U.len_ok]
    have hsum_v : listSum vH = listSum vS := by rw [U.sum_ok, U.sum_ok]
    rcases wots_cs_no_forward_forge (P.wL layer) vH vS hlen_v hsum_v
      (U.bnd_ok layer rHon) (U.bnd_ok layer rStar) hne_v with ⟨c, hcH, hlt⟩
    have hcL : c < P.LL layer := by rw [← U.len_ok layer rHon]; exact hcH
    have hcS : c < vS.length := by rw [U.len_ok]; exact hcL
    have hcSk : c < (honWotsSk layer tree leaf).length := by omega
    refine ⟨c, hcL, hlt, ?_⟩
    have hidx := congrArg (fun l => l[c]?.getD 0) htops
    unfold wotsVerifyTops wotsHonestTops at hidx
    rw [List.getElem?_map, List.getElem?_range hcS, List.getElem?_map, List.getElem?_range hcSk] at hidx
    simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem hcS] at hidx
    exact hidx
  · left
    exact ⟨layer, tree, leaf, wotsVerifyTops O pkSeed layer tree leaf (P.wL layer) vS sigStar,
      wotsHonestTops O pkSeed layer tree leaf (P.wL layer) (honWotsSk layer tree leaf), htops, hotk⟩

/-- Concrete explicit backward-walk `WOTS-CS*` break (`dStar < dHon` reaching honest top). -/
def BackwardWotsBreak (P : Params) (O : Oracles) (pkSeed : Hash32)
    (honWotsSk : Nat → Nat → Nat → List Hash16) (htWots : List (List Hash16)) : Prop :=
  ∃ (layer tree leaf c : Nat) (rHon : Hash16) (dStar : Nat),
    c < P.LL layer ∧
    -- `dStar` lies strictly below the signer digit `(w-1) - v_c(rHon)` of a 128-bit value `rHon`,
    -- so at least one `CHAIN_STEP` separates it from the chain top, and the chain value is the
    -- forged signature's element at a real coordinate `c < L`.
    -- KNOWN WEAKNESS (Round 3): `rHon` is existential, not tied to the value honestly signed at
    -- this address, so an honest signature also satisfies this predicate against a suitable
    -- `rHon`. The local theorem `wots_diff_root_break` carries the real pair of values; this
    -- exported predicate does not yet.
    dStar < (P.wL layer - 1) -
      ((O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) rHon)[c]?.getD 0) ∧
    walkChain O pkSeed layer c tree leaf dStar ((P.wL layer - 1) - dStar)
        ((htWots[layer]?.getD [])[c]?.getD 0) =
      walkChain O pkSeed layer c tree leaf 0 (P.wL layer - 1) ((honWotsSk layer tree leaf)[c]?.getD 0)

/-- Every witness of `BackwardWotsBreak` is at a real coordinate and has `dStar < w - 1`.
    This does not make the predicate a break of anything; see the note in its definition. -/
theorem backwardWotsBreak_strict (P : Params) (O : Oracles) (pkSeed : Hash32)
    (honWotsSk : Nat → Nat → Nat → List Hash16) (htWots : List (List Hash16))
    (h : BackwardWotsBreak P O pkSeed honWotsSk htWots) :
    ∃ layer tree leaf c dStar,
      c < P.LL layer ∧ dStar < P.wL layer - 1 ∧
      walkChain O pkSeed layer c tree leaf dStar ((P.wL layer - 1) - dStar)
          ((htWots[layer]?.getD [])[c]?.getD 0) =
        walkChain O pkSeed layer c tree leaf 0 (P.wL layer - 1) ((honWotsSk layer tree leaf)[c]?.getD 0) := by
  rcases h with ⟨layer, tree, leaf, c, rHon, dStar, hc, hlt, hwalk⟩
  exact ⟨layer, tree, leaf, c, dStar, hc, by omega, hwalk⟩

def HtPrimBreak (P : Params) (O : Oracles) (pkSeed : Hash32)
    (honWotsSk : Nat → Nat → Nat → List Hash16) (htWots : List (List Hash16)) : Prop :=
  NodeCollision O pkSeed ∨ OtkCollision O pkSeed ∨ ChainBreak P O pkSeed honWotsSk htWots ∨
    BackwardWotsBreak P O pkSeed honWotsSk htWots

def verifyHypertree (P : Params) (O : Oracles) (pkSeed : Hash32)
    (leafJ : Nat) (curRoot : Hash16)
    (htWots htAuth : List (List Hash16)) : Nat → Nat → Hash16
  | 0, _ => curRoot
  | rem + 1, layer =>
      let hl := P.hL layer
      let wl := P.wL layer
      let ll := P.LL layer
      let vl := P.VL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let v  := O.unrankV ll wl vl curRoot
      let tops := wotsVerifyTops O pkSeed layer tr lf wl v (htWots[layer]?.getD [])
      let leafNode := O.wotsOtk pkSeed layer tr lf tops
      let nextRoot := climbMerkle O pkSeed layer tr 0 lf leafNode (htAuth[layer]?.getD [])
      verifyHypertree P O pkSeed tr nextRoot htWots htAuth rem (layer + 1)

/-- Honest hypertree fixture: for every layer `l` and tree `tr`, defines honest child roots,
    honest WOTS secret starts, honest auth paths, and honest tree roots consistent with `O`. -/
structure HonestHt (P : Params) (O : Oracles) (pkSeed : Hash32) where
  wotsSk     : Nat → Nat → Nat → List Hash16
  authPath   : Nat → Nat → Nat → List Hash16
  treeRoot   : Nat → Nat → Hash16  -- layer l, tree tr -> root of that tree (treeRoot d 0 = vk.root)
  wotsSk_len : ∀ l tr lf, (wotsSk l tr lf).length = P.LL l
  auth_len   : ∀ l tr lf, (authPath l tr lf).length = P.hL l
  climb_ok   : ∀ l tr lf, lf < 2 ^ P.hL l →
    let honLeaf := O.wotsOtk pkSeed l tr lf (wotsHonestTops O pkSeed l tr lf (P.wL l) (wotsSk l tr lf))
    climbMerkle O pkSeed l tr 0 lf honLeaf (authPath l tr lf) = treeRoot l tr

/-- **Theorem 3B (Concrete Multi-Layer Hypertree Break Extractor):**
    Across ALL remaining `rem` layers starting at `layer`, if `verifyHypertree` on `(leafJ, curStar, htWots, htAuth)`
    reconstructs the honest top root `H.treeRoot (layer + rem - 1) ...` while EITHER `curStar ≠ curHon`
    OR some layer's WOTS/auth differs from honest signing data (assuming exact per-layer lengths!),
    then an explicit `HtPrimBreak` (`NODE` collision, `WOTS_OTK` collision, `CHAIN_STEP` collision,
    or `BackwardWotsBreak`) is extracted! -/
theorem verifyHypertree_extract_break (P : Params) (O : Oracles) (U : UnrankSpec P O)
    (pkSeed : Hash32) (H : HonestHt P O pkSeed) :
    ∀ (rem layer leafJ : Nat) (curHon curStar : Hash16)
      (htWots htAuth : List (List Hash16)),
      (∀ l, layer ≤ l → l < layer + rem → (htWots[l]?.getD []).length = P.LL l) →
      (∀ l, layer ≤ l → l < layer + rem → (htAuth[l]?.getD []).length = P.hL l) →
      (curStar ≠ curHon ∨
        ∃ l, layer ≤ l ∧ l < layer + rem ∧
          let idxL := leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0))
          let trL  := idxL / (2 ^ P.hL l)
          let lfL  := idxL % (2 ^ P.hL l)
          htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
          (l = layer ∧ htWots[l]?.getD [] ≠
            wotsSignElems O pkSeed l trL lfL (P.wL l)
              (O.unrankV (P.LL l) (P.wL l) (P.VL l) curHon) (H.wotsSk l trL lfL)) ∨
          (layer < l ∧ htWots[l]?.getD [] ≠
            wotsSignElems O pkSeed l trL lfL (P.wL l)
              (O.unrankV (P.LL l) (P.wL l) (P.VL l) (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) →
      -- Target: reconstructed top root equals honest top root
      verifyHypertree P O pkSeed leafJ curStar htWots htAuth rem layer =
        (if rem = 0 then curHon
         else H.treeRoot (layer + rem - 1)
                (leafJ / (2 ^ ((List.range rem).foldl (fun acc j => acc + P.hL (layer + j)) 0)))) →
      HtPrimBreak P O pkSeed H.wotsSk htWots := by
  intro rem
  induction rem with
  | zero =>
      intro layer leafJ curHon curStar htWots htAuth _ _ hdiff heq
      simp only [verifyHypertree, ite_true] at heq
      rcases hdiff with hne | ⟨l, hlo, hhi, _⟩
      · exact False.elim (hne heq)
      · omega
  | succ r ih =>
      intro layer leafJ curHon curStar htWots htAuth hwlen halen hdiff heq
      simp only [verifyHypertree] at heq
      let hl := P.hL layer
      let wl := P.wL layer
      let ll := P.LL layer
      let vl := P.VL layer
      let lf := leafJ % (2 ^ hl)
      let tr := leafJ / (2 ^ hl)
      let vStar := O.unrankV ll wl vl curStar
      let topsStar := wotsVerifyTops O pkSeed layer tr lf wl vStar (htWots[layer]?.getD [])
      let leafStar := O.wotsOtk pkSeed layer tr lf topsStar
      let nextStar := climbMerkle O pkSeed layer tr 0 lf leafStar (htAuth[layer]?.getD [])
      let honLeaf  := O.wotsOtk pkSeed layer tr lf (wotsHonestTops O pkSeed layer tr lf wl (H.wotsSk layer tr lf))
      let nextHon  := H.treeRoot layer tr
      by_cases hnext : nextStar = nextHon
      · -- Current layer reconstructed the exact honest `nextHon = H.treeRoot layer tr`!
        by_cases hcur_diff : curStar ≠ curHon ∨
            htAuth[layer]?.getD [] ≠ H.authPath layer tr lf ∨
            htWots[layer]?.getD [] ≠
              wotsSignElems O pkSeed layer tr lf wl (O.unrankV ll wl vl curHon) (H.wotsSk layer tr lf)
        · -- Divergence is right at THIS layer!
          by_cases hleaf_eq : leafStar = honLeaf
          · by_cases hauth_eq : htAuth[layer]?.getD [] = H.authPath layer tr lf
            · -- Both `leafStar = honLeaf` and `auth` match, so either `curStar ≠ curHon` or `wots` differs!
              by_cases hcur_eq : curStar = curHon
              · -- Same root `curStar = curHon`, differing `htWots[layer]`!
                have hwne : htWots[layer]?.getD [] ≠
                    wotsSignElems O pkSeed layer tr lf wl (O.unrankV ll wl vl curHon) (H.wotsSk layer tr lf) := by
                  rcases hcur_diff with h1 | h2 | h3
                  · exact False.elim (h1 hcur_eq)
                  · exact False.elim (h2 hauth_eq)
                  · exact h3
                have hleaf_eq' : O.wotsOtk pkSeed layer tr lf
                    (wotsVerifyTops O pkSeed layer tr lf wl (O.unrankV ll wl vl curHon) (htWots[layer]?.getD [])) =
                    honLeaf := by
                  dsimp only [leafStar, topsStar, vStar] at hleaf_eq
                  rw [hcur_eq] at hleaf_eq
                  exact hleaf_eq
                have hlen_s : (htWots[layer]?.getD []).length = (O.unrankV ll wl vl curHon).length := by
                  rw [U.len_ok]; exact hwlen layer (Nat.le_refl _) (by omega)
                have hlen_sk : (H.wotsSk layer tr lf).length = (O.unrankV ll wl vl curHon).length := by
                  rw [U.len_ok]; exact H.wotsSk_len layer tr lf
                rcases wots_same_root_diff_sig_break O pkSeed H.wotsSk layer tr lf wl
                  (O.unrankV ll wl vl curHon) (htWots[layer]?.getD []) hlen_s hlen_sk
                  (U.bnd_ok layer curHon) hwne hleaf_eq' P htWots rfl rfl with hotk | hch
                · exact Or.inr (Or.inl hotk)
                · exact Or.inr (Or.inr (Or.inl hch))
              · -- Distinct root `curStar ≠ curHon` yet `leafStar = honLeaf`!
                rcases wots_diff_root_break P O U pkSeed H.wotsSk layer tr lf curHon curStar
                  (htWots[layer]?.getD []) (H.wotsSk_len layer tr lf) hcur_eq hleaf_eq with hotk | ⟨c, hcL, hlt, hwalk⟩
                · exact Or.inr (Or.inl hotk)
                · right; right; right
                  have hcS : c < (O.unrankV ll wl vl curStar).length := by rw [U.len_ok]; exact hcL
                  have hcH : c < (O.unrankV ll wl vl curHon).length := by rw [U.len_ok]; exact hcL
                  have hvb : (O.unrankV ll wl vl curStar)[c]'hcS ≤ P.wL layer - 1 := U.bnd_ok layer curStar c hcS
                  refine ⟨layer, tr, lf, c, curHon,
                    (wl - 1) - (O.unrankV ll wl vl curStar)[c]'hcS, hcL, ?_, ?_⟩
                  · have hg : (O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) curHon)[c]?.getD 0 =
                        (O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) curHon)[c]'hcH := by
                      rw [List.getElem?_eq_getElem (l := O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) curHon) hcH]
                      rfl
                    rw [hg]
                    exact hlt
                  · have hsub : (P.wL layer - 1) - ((P.wL layer - 1) - (O.unrankV ll wl vl curStar)[c]'hcS) =
                                (O.unrankV ll wl vl curStar)[c]'hcS := by omega
                    dsimp only [wl]
                    rw [hsub]
                    exact hwalk
            · -- `auth` differs at this layer yet `climbMerkle = H.treeRoot layer tr` => `NodeCollision`!
              left
              have hcl_hon : climbMerkle O pkSeed layer tr 0 lf honLeaf (H.authPath layer tr lf) = H.treeRoot layer tr :=
                H.climb_ok layer tr lf (Nat.mod_lt _ (Nat.two_pow_pos _))
              have hlen_a : (htAuth[layer]?.getD []).length = (H.authPath layer tr lf).length := by
                rw [H.auth_len]; exact halen layer (Nat.le_refl _) (by omega)
              exact climbMerkle_extract_collision O pkSeed layer tr 0 lf leafStar honLeaf
                (htAuth[layer]?.getD []) (H.authPath layer tr lf) hlen_a (Or.inr hauth_eq)
                (hnext.trans hcl_hon.symm)
          · -- `leafStar ≠ honLeaf` yet `climbMerkle = H.treeRoot layer tr` => `NodeCollision`!
            left
            have hcl_hon : climbMerkle O pkSeed layer tr 0 lf honLeaf (H.authPath layer tr lf) = H.treeRoot layer tr :=
              H.climb_ok layer tr lf (Nat.mod_lt _ (Nat.two_pow_pos _))
            have hlen_a : (htAuth[layer]?.getD []).length = (H.authPath layer tr lf).length := by
              rw [H.auth_len]; exact halen layer (Nat.le_refl _) (by omega)
            exact climbMerkle_extract_collision O pkSeed layer tr 0 lf leafStar honLeaf
              (htAuth[layer]?.getD []) (H.authPath layer tr lf) hlen_a (Or.inl hleaf_eq)
              (hnext.trans hcl_hon.symm)
        · -- No divergence at `layer`, so divergence MUST lie in layers `layer + 1 .. layer + r`!
          have hrem_diff :
              ∃ l, layer + 1 ≤ l ∧ l < (layer + 1) + r ∧
                let idxL := tr / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0))
                let trL  := idxL / (2 ^ P.hL l)
                let lfL  := idxL % (2 ^ P.hL l)
                htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
                (l = layer + 1 ∧ htWots[l]?.getD [] ≠
                  wotsSignElems O pkSeed l trL lfL (P.wL l)
                    (O.unrankV (P.LL l) (P.wL l) (P.VL l) nextHon) (H.wotsSk l trL lfL)) ∨
                (layer + 1 < l ∧ htWots[l]?.getD [] ≠
                  wotsSignElems O pkSeed l trL lfL (P.wL l)
                    (O.unrankV (P.LL l) (P.wL l) (P.VL l) (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL)) := by
            rcases hdiff with hcur | ⟨l, hlo, hhi, hld⟩
            · exact False.elim (hcur_diff (Or.inl hcur))
            · by_cases hll : l = layer
              · subst hll
                simp only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at hld
                rcases hld with ha | ⟨_, hw⟩ | ⟨hlt_abs, _⟩
                · exact False.elim (hcur_diff (Or.inr (Or.inl ha)))
                · exact False.elim (hcur_diff (Or.inr (Or.inr hw)))
                · omega
              · refine ⟨l, by omega, by omega, ?_⟩
                -- Relate `leafJ / 2^(sum_{j=0}^{l-layer-1} h(layer+j))` to `tr / 2^(sum_{j=0}^{l-(layer+1)-1} h(layer+1+j))`!
                have hdiv_shift :
                    leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
                    tr / (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)) := by
                  have hsub1 : l - layer = 1 + (l - (layer + 1)) := by omega
                  have hfold_shift : ∀ m,
                      (List.range (1 + m)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                      P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0 := by
                    intro m
                    induction m with
                    | zero => simp
                    | succ t iht =>
                        have h1t : 1 + (t + 1) = (1 + t) + 1 := by omega
                        rw [h1t, List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
                        simp only [List.foldl_cons, List.foldl_nil]
                        have harg : layer + (1 + t) = (layer + 1) + t := by omega
                        rw [harg, iht]; omega
                  rw [hsub1, hfold_shift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
                rw [hdiv_shift] at hld
                rcases hld with ha | ⟨habs, _⟩ | ⟨_, hw⟩
                · exact Or.inl ha
                · omega
                · by_cases hl1 : l = layer + 1
                  · subst hl1
                    have hsub0 : layer + 1 - 1 = layer := by omega
                    rw [hsub0] at hw
                    refine Or.inr (Or.inl ⟨rfl, ?_⟩)
                    simpa only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] using hw
                  · exact Or.inr (Or.inr ⟨by omega, hw⟩)
          -- Apply induction hypothesis to remaining `r` layers starting at `layer + 1`!
          apply ih (layer + 1) tr nextHon nextStar htWots htAuth
            (fun l h1 h2 => hwlen l (by omega) (by omega))
            (fun l h1 h2 => halen l (by omega) (by omega))
            (Or.inr hrem_diff)
          -- Match top-root target equality
          cases r with
          | zero =>
              simp only [verifyHypertree, ite_true] at heq ⊢
              exact hnext
          | succ r' =>
              simp only [Nat.succ_ne_zero, ite_false] at heq ⊢
              have hidx_eq :
                  leafJ / (2 ^ ((List.range (r' + 1 + 1)).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
                  tr / (2 ^ ((List.range (r' + 1)).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)) := by
                have hfold_shift : ∀ m,
                    (List.range (1 + m)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                    P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0 := by
                  intro m; induction m with
                  | zero => simp
                  | succ t iht =>
                      have h1t : 1 + (t + 1) = (1 + t) + 1 := by omega
                      rw [h1t, List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
                      simp only [List.foldl_cons, List.foldl_nil]
                      have harg : layer + (1 + t) = (layer + 1) + t := by omega
                      rw [harg, iht]; omega
                have h1 : r' + 1 + 1 = 1 + (r' + 1) := by omega
                rw [h1, hfold_shift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
              have hlay : layer + (r' + 1 + 1) - 1 = (layer + 1) + (r' + 1) - 1 := by omega
              rw [hlay, hidx_eq] at heq
              exact heq
      · -- `nextStar ≠ nextHon`! Pass directly to IH with `Or.inl hnext`!
        apply ih (layer + 1) tr nextHon nextStar htWots htAuth
          (fun l h1 h2 => hwlen l (by omega) (by omega))
          (fun l h1 h2 => halen l (by omega) (by omega))
          (Or.inl hnext)
        cases r with
        | zero =>
            simp only [verifyHypertree, ite_true] at heq ⊢
            have hlay : layer + 1 - 1 = layer := by omega
            have hidx : leafJ / (2 ^ ((List.range 1).foldl (fun acc j => acc + P.hL (layer + j)) 0)) = tr := by
              simp [tr, hl]
            rw [hlay, hidx] at heq
            exact heq
        | succ r' =>
            simp only [Nat.succ_ne_zero, ite_false] at heq ⊢
            have hfold_shift : ∀ m,
                (List.range (1 + m)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
                P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0 := by
              intro m; induction m with
              | zero => simp
              | succ t iht =>
                  have h1t : 1 + (t + 1) = (1 + t) + 1 := by omega
                  rw [h1t, List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
                  simp only [List.foldl_cons, List.foldl_nil]
                  have harg : layer + (1 + t) = (layer + 1) + t := by omega
                  rw [harg, iht]; omega
            have h1 : r' + 1 + 1 = 1 + (r' + 1) := by omega
            have hlay : layer + (r' + 1 + 1) - 1 = (layer + 1) + (r' + 1) - 1 := by omega
            rw [hlay, h1, hfold_shift, Nat.pow_add, ← Nat.div_div_eq_div_mul] at heq
            exact heq

/-! ## Section 4: Concrete Decoupled-`K_J` + `H_COMMIT` `VerifySpec`, Completeness, & Transcript Classification -/

structure Signature where
  saltR    : Hash16
  leafJ    : Nat
  keyKJ    : Hash16           -- Decoupled 16B PRF key K_J (NOT root_PORS!)
  porsSk   : List Hash16      -- length k
  porsAuth : List Hash16      -- fixed length aMax (active prefix ++ zeros)
  htWots   : List (List Hash16)
  htAuth   : List (List Hash16)

/-- Concrete value-carrying PORS multiproof level step: consumes sibling hashes from `auth`
    in strictly ascending index order, returning `(next_pairs, remaining_auth, consumed_count)`. -/
def porsValStep (O : Oracles) (pkSeed : Hash32) (leafJ height : Nat) :
    List (Nat × Hash16) → List Hash16 → (List (Nat × Hash16) × List Hash16 × Nat)
  | [], auth => ([], auth, 0)
  | [(x, vx)], auth =>
      let sib := auth.headD 0
      let par := if x % 2 = 0 then O.node pkSeed 0xFF height leafJ (x / 2) vx sib
                 else O.node pkSeed 0xFF height leafJ (x / 2) sib vx
      ([(x / 2, par)], auth.tail, 1)
  | (x, vx) :: (y, vy) :: rest, auth =>
      if x % 2 = 0 ∧ y = x + 1 then
        let par := O.node pkSeed 0xFF height leafJ (x / 2) vx vy
        let (ps, rem, c) := porsValStep O pkSeed leafJ height rest auth
        ((x / 2, par) :: ps, rem, c)
      else
        let sib := auth.headD 0
        let par := if x % 2 = 0 then O.node pkSeed 0xFF height leafJ (x / 2) vx sib
                   else O.node pkSeed 0xFF height leafJ (x / 2) sib vx
        let (ps, rem, c) := porsValStep O pkSeed leafJ height ((y, vy) :: rest) auth.tail
        ((x / 2, par) :: ps, rem, c + 1)

def porsValClimb (O : Oracles) (pkSeed : Hash32) (leafJ : Nat) :
    Nat → Nat → List (Nat × Hash16) → List Hash16 → (Hash16 × Nat)
  | 0, _, pairs, _ => ((pairs.headD (0, 0)).2, 0)
  | rem + 1, height, pairs, auth =>
      let (nextPairs, nextAuth, c0) := porsValStep O pkSeed leafJ height pairs auth
      let (root, cRest) := porsValClimb O pkSeed leafJ rem (height + 1) nextPairs nextAuth
      (root, c0 + cRest)

def porsReconstructConcrete (P : Params) (O : Oracles) (pkSeed : Hash32)
    (leafJ : Nat) (S : List Nat) (porsSk porsAuth : List Hash16) : (Hash16 × Nat) :=
  let leafPairs := (List.range S.length).map fun i =>
    let idx := S[i]?.getD 0
    let sk  := porsSk[i]?.getD 0
    (idx, O.porsLeaf pkSeed leafJ idx sk)
  porsValClimb O pkSeed leafJ P.Hp 0 leafPairs porsAuth

/-- Concrete `porsValStep` divergence extractor (proved by structural induction on `p1`'s length!):
    if two executions on the same index list `xs` produce the same parent values while differing
    in input values OR consumed auth prefix, an explicit `NodeCollision` is extracted! -/
theorem porsValStep_extract_collision (O : Oracles) (pkSeed : Hash32) (leafJ height : Nat) :
    ∀ (n : Nat) (p1 p2 : List (Nat × Hash16)) (a1 a2 : List Hash16),
      p1.length ≤ n →
      p1.map Prod.fst = p2.map Prod.fst →
      (porsValStep O pkSeed leafJ height p1 a1).1 = (porsValStep O pkSeed leafJ height p2 a2).1 →
      (p1 ≠ p2 ∨ a1.take (porsValStep O pkSeed leafJ height p1 a1).2.2 ≠
                 a2.take (porsValStep O pkSeed leafJ height p2 a2).2.2) →
      (porsValStep O pkSeed leafJ height p1 a1).2.2 ≤ a1.length →
      (porsValStep O pkSeed leafJ height p2 a2).2.2 ≤ a2.length →
      NodeCollision O pkSeed
  | 0, [], [], a1, a2, _, _, _, hdiff, _, _ => by
      simp [porsValStep] at hdiff
  | 0, _ :: _, _, _, _, hlen, _, _, _, _, _ => by simp at hlen
  | 0, [], _ :: _, _, _, _, hidx, _, _, _, _ => by simp at hidx
  | n + 1, [], [], a1, a2, _, _, _, hdiff, _, _ => by
      simp [porsValStep] at hdiff
  | n + 1, [], _ :: _, _, _, _, hidx, _, _, _, _ => by simp at hidx
  | n + 1, _ :: _, [], _, _, _, hidx, _, _, _, _ => by simp at hidx
  | n + 1, [(x1, vx1)], [(x2, vx2)], a1, a2, _, hidx, hpar, hdiff, ha1, ha2 => by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hidx
      subst hidx
      simp only [porsValStep, List.cons.injEq, Prod.mk.injEq] at hpar ha1 ha2 hdiff
      cases a1 with
      | nil => simp at ha1
      | cons s1 t1 =>
          cases a2 with
          | nil => simp at ha2
          | cons s2 t2 =>
              simp only [List.headD_cons, List.take_succ_cons, List.take_zero] at hpar hdiff
              have hne_pair : vx1 ≠ vx2 ∨ s1 ≠ s2 := by
                rcases hdiff with h1 | h2
                · left; intro hv; apply h1; rw [hv]
                · right; intro hs; apply h2; rw [hs]
              by_cases heven : x1 % 2 = 0
              · simp only [heven, ite_true] at hpar
                exact ⟨0xFF, height, leafJ, x1 / 2, vx1, s1, vx2, s2, hne_pair, hpar.1.2⟩
              · simp only [heven, ite_false] at hpar
                exact ⟨0xFF, height, leafJ, x1 / 2, s1, vx1, s2, vx2, hne_pair.symm, hpar.1.2⟩
  | n + 1, [_], _ :: _ :: _, _, _, _, hidx, _, _, _, _ => by simp at hidx
  | n + 1, _ :: _ :: _, [_], _, _, _, hidx, _, _, _, _ => by simp at hidx
  | n + 1, (x1, vx1) :: (y1, vy1) :: r1', (x2, vx2) :: (y2, vy2) :: r2', a1, a2,
      hlen, hidx, hpar, hdiff, ha1, ha2 => by
      simp only [List.map_cons, List.cons.injEq] at hidx
      rcases hidx with ⟨rfl, rfl, hridx'⟩
      by_cases hpair : x1 % 2 = 0 ∧ y1 = x1 + 1
      · simp only [porsValStep, hpair, and_self, ite_true, List.cons.injEq, Prod.mk.injEq] at hpar ha1 ha2 hdiff
        by_cases hcur : vx1 = vx2 ∧ vy1 = vy2
        · have hsub_diff : r1' ≠ r2' ∨
              a1.take (porsValStep O pkSeed leafJ height r1' a1).2.2 ≠
              a2.take (porsValStep O pkSeed leafJ height r2' a2).2.2 := by
            rcases hdiff with hpne | hane
            · left; intro hreq; apply hpne; rw [hcur.1, hcur.2, hreq]
            · right; exact hane
          exact porsValStep_extract_collision O pkSeed leafJ height n r1' r2' a1 a2
            (by simp at hlen; omega) hridx' hpar.2 hsub_diff ha1 ha2
        · have hne : vx1 ≠ vx2 ∨ vy1 ≠ vy2 := by
            apply Classical.byContradiction
            intro hno; apply hcur
            exact ⟨Classical.byContradiction (fun h => hno (Or.inl h)),
                   Classical.byContradiction (fun h => hno (Or.inr h))⟩
          exact ⟨0xFF, height, leafJ, x1 / 2, vx1, vy1, vx2, vy2, hne, hpar.1.2⟩
      · simp only [porsValStep, hpair, ite_false, List.cons.injEq, Prod.mk.injEq] at hpar ha1 ha2 hdiff
        cases a1 with
        | nil => simp at ha1
        | cons s1 t1 =>
            cases a2 with
            | nil => simp at ha2
            | cons s2 t2 =>
                simp only [List.headD_cons, List.tail_cons, List.take_succ_cons] at hpar ha1 ha2 hdiff
                by_cases hcur : vx1 = vx2 ∧ s1 = s2
                · have hsub_diff : (y1, vy1) :: r1' ≠ (y1, vy2) :: r2' ∨
                      t1.take (porsValStep O pkSeed leafJ height ((y1, vy1) :: r1') t1).2.2 ≠
                      t2.take (porsValStep O pkSeed leafJ height ((y1, vy2) :: r2') t2).2.2 := by
                    rcases hdiff with hpne | hane
                    · left; intro hreq; apply hpne; rw [hcur.1]; exact congrArg (List.cons (x1, vx2)) hreq
                    · right; intro hteq; apply hane; rw [hcur.2, hteq]
                  exact porsValStep_extract_collision O pkSeed leafJ height n
                    ((y1, vy1) :: r1') ((y1, vy2) :: r2') t1 t2
                    (by simp at hlen; omega) (by simp [hridx']) hpar.2 hsub_diff
                    (by simp at ha1; omega) (by simp at ha2; omega)
                · have hne : vx1 ≠ vx2 ∨ s1 ≠ s2 := by
                    apply Classical.byContradiction
                    intro hno; apply hcur
                    exact ⟨Classical.byContradiction (fun h => hno (Or.inl h)),
                           Classical.byContradiction (fun h => hno (Or.inr h))⟩
                  by_cases heven : x1 % 2 = 0
                  · simp only [heven, ite_true] at hpar
                    exact ⟨0xFF, height, leafJ, x1 / 2, vx1, s1, vx2, s2, hne, hpar.1.2⟩
                  · simp only [heven, ite_false] at hpar
                    exact ⟨0xFF, height, leafJ, x1 / 2, s1, vx1, s2, vx2, hne.symm, hpar.1.2⟩

/-- `porsValStep` tracks `porsIndexStep` identically on both indices AND consumed auth count! -/
theorem porsValStep_eq_indexStep (O : Oracles) (pkSeed : Hash32) (leafJ height : Nat) :
    ∀ (n : Nat) (p : List (Nat × Hash16)) (a : List Hash16),
      p.length ≤ n →
      let r := porsValStep O pkSeed leafJ height p a
      r.1.map Prod.fst = (porsIndexStep (p.map Prod.fst)).1 ∧
      r.2.2 = (porsIndexStep (p.map Prod.fst)).2 ∧
      r.2.1 = a.drop r.2.2
  | 0, [], a, _ => by simp [porsValStep, porsIndexStep]
  | 0, _ :: _, _, hlen => by simp at hlen
  | n + 1, [], a, _ => by simp [porsValStep, porsIndexStep]
  | n + 1, [(x, vx)], a, _ => by
      simp [porsValStep, porsIndexStep, List.drop_one]
  | n + 1, (x, vx) :: (y, vy) :: rest, a, hlen => by
      by_cases hpair : x % 2 = 0 ∧ y = x + 1
      · simp only [porsValStep, porsIndexStep, List.map_cons, hpair, and_self, ite_true]
        rcases porsValStep_eq_indexStep O pkSeed leafJ height n rest a (by simp at hlen; omega) with ⟨h1, h2, h3⟩
        exact ⟨by simp [h1], h2, h3⟩
      · simp only [porsValStep, porsIndexStep, List.map_cons, hpair, ite_false]
        rcases porsValStep_eq_indexStep O pkSeed leafJ height n ((y, vy) :: rest) a.tail (by simp at hlen; omega) with ⟨h1, h2, h3⟩
        refine ⟨by simp [h1], by simp [h2], ?_⟩
        have hdt : ∀ (k : Nat) (xs : List Hash16), xs.tail.drop k = xs.drop (k + 1) := by
          intro k xs; cases xs <;> simp
        rw [h3, hdt]

/-- **Theorem 4A (Concrete `porsValClimb` Consumed Auth Count = `porsIndexClimb` ≤ `A_max`):** -/
theorem porsValClimb_consumed_eq (O : Oracles) (pkSeed : Hash32) (leafJ : Nat) :
    ∀ (rem height : Nat) (pairs : List (Nat × Hash16)) (auth : List Hash16),
      (porsValClimb O pkSeed leafJ rem height pairs auth).2 =
      (porsIndexClimb rem (pairs.map Prod.fst)).2
  | 0, _, _, _ => rfl
  | rem + 1, height, pairs, auth => by
      simp only [porsValClimb, porsIndexClimb]
      rcases porsValStep_eq_indexStep O pkSeed leafJ height pairs.length pairs auth (Nat.le_refl _) with ⟨h1, h2, _⟩
      rw [h2, porsValClimb_consumed_eq O pkSeed leafJ rem (height + 1), h1]

/-- **Theorem 4B (Concrete `porsValClimb` Divergence Extractor):**
    If two runs of `porsValClimb` on the same index list (reducing to a single top root node,
    as proved by `concrete_pors_amax_ceiling`) produce the same root while differing in EITHER
    initial leaf values OR consumed auth prefix, an explicit `NodeCollision` is extracted! -/
theorem porsValClimb_extract_collision (O : Oracles) (pkSeed : Hash32) (leafJ : Nat) :
    ∀ (rem height : Nat) (p1 p2 : List (Nat × Hash16)) (a1 a2 : List Hash16),
      p1.map Prod.fst = p2.map Prod.fst →
      (porsIndexClimb rem (p1.map Prod.fst)).1.length = 1 →
      (porsValClimb O pkSeed leafJ rem height p1 a1).1 =
      (porsValClimb O pkSeed leafJ rem height p2 a2).1 →
      (p1 ≠ p2 ∨ a1.take (porsValClimb O pkSeed leafJ rem height p1 a1).2 ≠
                 a2.take (porsValClimb O pkSeed leafJ rem height p2 a2).2) →
      (porsValClimb O pkSeed leafJ rem height p1 a1).2 ≤ a1.length →
      (porsValClimb O pkSeed leafJ rem height p2 a2).2 ≤ a2.length →
      NodeCollision O pkSeed
  | 0, _, p1, p2, a1, a2, hidx, htop1, hroot, hdiff, _, _ => by
      simp only [porsValClimb, porsIndexClimb, List.length_map, List.take_zero] at htop1 hroot hdiff
      have hne : p1 ≠ p2 := by
        rcases hdiff with h1 | h2
        · exact h1
        · exact False.elim (h2 rfl)
      cases p1 with
      | nil => simp at htop1
      | cons q1 r1 =>
          cases r1 with
          | cons _ _ => simp at htop1
          | nil =>
              cases p2 with
              | nil => simp at hidx
              | cons q2 r2 =>
                  cases r2 with
                  | cons _ _ => simp at hidx
                  | nil =>
                      rcases q1 with ⟨x1, v1⟩; rcases q2 with ⟨x2, v2⟩
                      simp at hidx hroot
                      exact False.elim (hne (by rw [hidx, hroot]))
  | rem + 1, height, p1, p2, a1, a2, hidx, htop1, hroot, hdiff, ha1, ha2 => by
      simp only [porsValClimb] at hroot hdiff ha1 ha2
      simp only [porsIndexClimb] at htop1
      rcases porsValStep_eq_indexStep O pkSeed leafJ height p1.length p1 a1 (Nat.le_refl _) with ⟨h1_idx, h1_cnt, h1_rem⟩
      rcases porsValStep_eq_indexStep O pkSeed leafJ height p2.length p2 a2 (Nat.le_refl _) with ⟨h2_idx, h2_cnt, h2_rem⟩
      let s1 := porsValStep O pkSeed leafJ height p1 a1
      let s2 := porsValStep O pkSeed leafJ height p2 a2
      have hs_idx : s1.1.map Prod.fst = s2.1.map Prod.fst := by rw [h1_idx, h2_idx, hidx]
      have htop_next : (porsIndexClimb rem (s1.1.map Prod.fst)).1.length = 1 := by
        rw [h1_idx]; exact htop1
      have hlen_rem1 : s1.2.1.length = a1.length - s1.2.2 := by rw [h1_rem, List.length_drop]
      have hlen_rem2 : s2.2.1.length = a2.length - s2.2.2 := by rw [h2_rem, List.length_drop]
      have ha1' : s1.2.2 + (porsValClimb O pkSeed leafJ rem (height + 1) s1.1 s1.2.1).2 ≤ a1.length := ha1
      have ha2' : s2.2.2 + (porsValClimb O pkSeed leafJ rem (height + 1) s2.1 s2.2.1).2 ≤ a2.length := ha2
      by_cases hpar_eq : s1.1 = s2.1
      · by_cases hcur_diff : p1 ≠ p2 ∨ a1.take s1.2.2 ≠ a2.take s2.2.2
        · exact porsValStep_extract_collision O pkSeed leafJ height p1.length p1 p2 a1 a2
            (Nat.le_refl _) hidx hpar_eq hcur_diff
            (Nat.le_trans (Nat.le_add_right _ _) ha1')
            (Nat.le_trans (Nat.le_add_right _ _) ha2')
        · have hp_eq : p1 = p2 := Classical.byContradiction (fun h => hcur_diff (Or.inl h))
          have ha_pre : a1.take s1.2.2 = a2.take s2.2.2 := Classical.byContradiction (fun h => hcur_diff (Or.inr h))
          have htake_add : ∀ (c d : Nat) (xs : List Hash16), xs.take (c + d) = xs.take c ++ (xs.drop c).take d := by
            intro c d xs
            induction c generalizing xs with
            | zero => simp
            | succ t iht =>
                cases xs with
                | nil => simp
                | cons z zs =>
                    have h1 : (t + 1) + d = (t + d) + 1 := by omega
                    rw [h1, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons, List.cons_append, iht]
          have hrem_ne : s1.2.1.take (porsValClimb O pkSeed leafJ rem (height + 1) s1.1 s1.2.1).2 ≠
                         s2.2.1.take (porsValClimb O pkSeed leafJ rem (height + 1) s2.1 s2.2.1).2 := by
            intro hreq
            rcases hdiff with hpne | hane
            · exact hpne hp_eq
            · apply hane
              rw [htake_add, htake_add, ha_pre, ← h1_rem, ← h2_rem, hreq]
          exact porsValClimb_extract_collision O pkSeed leafJ rem (height + 1) s1.1 s2.1 s1.2.1 s2.2.1
            hs_idx htop_next hroot (Or.inr hrem_ne) (by omega) (by omega)
      · exact porsValClimb_extract_collision O pkSeed leafJ rem (height + 1) s1.1 s2.1 s1.2.1 s2.2.1
          hs_idx htop_next hroot (Or.inl hpar_eq) (by omega) (by omega)

def allZeros : List Hash16 → Prop
  | [] => True
  | x :: xs => x = 0 ∧ allZeros xs

theorem allZeros_unique : ∀ (xs ys : List Hash16), xs.length = ys.length → allZeros xs → allZeros ys → xs = ys
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, hlen, hx, hy => by
      rw [hx.1, hy.1, allZeros_unique xs ys (Nat.succ.inj hlen) hx.2 hy.2]

/-- Explicit `PORS_LEAF` collision witness: two distinct 16B leaf secrets hash to the same leaf node. -/
def PorsLeafCollision (O : Oracles) (pkSeed : Hash32) : Prop :=
  ∃ leafJ idx sk1 sk2, sk1 ≠ sk2 ∧ O.porsLeaf pkSeed leafJ idx sk1 = O.porsLeaf pkSeed leafJ idx sk2

/-- **Theorem 4C (Concrete Same-Subset PORS Forgery / Padding Extractor):**
    If two fixed-length PORS openings `(sk1, auth1) ≠ (sk2, auth2)` for the SAME valid subset `S`
    (reducing to 1 top root via `concrete_pors_amax_ceiling`) both satisfy length `k` / `aMax`,
    canonical zero-padding (`allZeros (auth.drop m)`), and reconstruct the SAME PORS root,
    then an explicit `PorsLeafCollision` OR `NodeCollision` is extracted! -/
theorem pors_same_subset_extract_collision (P : Params) (O : Oracles) (pkSeed : Hash32)
    (leafJ : Nat) (S : List Nat) (sk1 sk2 a1 a2 : List Hash16)
    (hSlen : S.length = P.k)
    (hsk1 : sk1.length = P.k) (hsk2 : sk2.length = P.k)
    (ha1 : a1.length = P.aMax) (ha2 : a2.length = P.aMax)
    (htop1 : (porsIndexClimb P.Hp S).1.length = 1)
    (hm1 : (porsReconstructConcrete P O pkSeed leafJ S sk1 a1).2 ≤ P.aMax)
    (hz1 : allZeros (a1.drop (porsReconstructConcrete P O pkSeed leafJ S sk1 a1).2))
    (hz2 : allZeros (a2.drop (porsReconstructConcrete P O pkSeed leafJ S sk2 a2).2))
    (hroot : (porsReconstructConcrete P O pkSeed leafJ S sk1 a1).1 =
             (porsReconstructConcrete P O pkSeed leafJ S sk2 a2).1)
    (hdiff : sk1 ≠ sk2 ∨ a1 ≠ a2) :
    PorsLeafCollision O pkSeed ∨ NodeCollision O pkSeed := by
  let p1 := (List.range S.length).map fun i => (S[i]?.getD 0, O.porsLeaf pkSeed leafJ (S[i]?.getD 0) (sk1[i]?.getD 0))
  let p2 := (List.range S.length).map fun i => (S[i]?.getD 0, O.porsLeaf pkSeed leafJ (S[i]?.getD 0) (sk2[i]?.getD 0))
  have hp1_fst : p1.map Prod.fst = S := by
    apply List.ext_getElem (by simp [p1])
    intro i hi1 hi2
    simp only [p1, List.getElem_map, List.getElem_range]
    simp [List.getElem?_eq_getElem hi2]
  have hp2_fst : p2.map Prod.fst = S := by
    apply List.ext_getElem (by simp [p2])
    intro i hi1 hi2
    simp only [p2, List.getElem_map, List.getElem_range]
    simp [List.getElem?_eq_getElem hi2]
  have hm_eq : (porsValClimb O pkSeed leafJ P.Hp 0 p1 a1).2 =
               (porsValClimb O pkSeed leafJ P.Hp 0 p2 a2).2 := by
    rw [porsValClimb_consumed_eq, porsValClimb_consumed_eq, hp1_fst, hp2_fst]
  have hm1' : (porsValClimb O pkSeed leafJ P.Hp 0 p1 a1).2 ≤ P.aMax := hm1
  have hm2' : (porsValClimb O pkSeed leafJ P.Hp 0 p2 a2).2 ≤ P.aMax := by rw [← hm_eq]; exact hm1'
  by_cases hp_eq : p1 = p2
  · by_cases hsk_eq : sk1 = sk2
    · have ha_ne : a1 ≠ a2 := by rcases hdiff with h1 | h2; exact False.elim (h1 hsk_eq); exact h2
      have ha_pre_ne : a1.take (porsValClimb O pkSeed leafJ P.Hp 0 p1 a1).2 ≠
                       a2.take (porsValClimb O pkSeed leafJ P.Hp 0 p2 a2).2 := by
        intro hpre
        apply ha_ne
        have hdrop_eq : a1.drop (porsValClimb O pkSeed leafJ P.Hp 0 p1 a1).2 =
                        a2.drop (porsValClimb O pkSeed leafJ P.Hp 0 p2 a2).2 := by
          apply allZeros_unique _ _ _ hz1 hz2
          unfold porsReconstructConcrete
          rw [List.length_drop, List.length_drop, ha1, ha2]
          exact congrArg (P.aMax - ·) hm_eq
        have hsplit1 : a1 = a1.take (porsValClimb O pkSeed leafJ P.Hp 0 p1 a1).2 ++
                            a1.drop (porsValClimb O pkSeed leafJ P.Hp 0 p1 a1).2 :=
          (List.take_append_drop _ a1).symm
        have hsplit2 : a2 = a2.take (porsValClimb O pkSeed leafJ P.Hp 0 p2 a2).2 ++
                            a2.drop (porsValClimb O pkSeed leafJ P.Hp 0 p2 a2).2 :=
          (List.take_append_drop _ a2).symm
        rw [hsplit1, hsplit2, hdrop_eq]
        exact congrArg (· ++ _) hpre
      right
      exact porsValClimb_extract_collision O pkSeed leafJ P.Hp 0 p1 p2 a1 a2
        (hp1_fst.trans hp2_fst.symm) (by rw [hp1_fst]; exact htop1) hroot (Or.inr ha_pre_ne)
        (by rw [ha1]; exact hm1') (by rw [ha2]; exact hm2')
    · left
      have hex : ∃ (i : Nat) (h : i < S.length), sk1[i]?.getD 0 ≠ sk2[i]?.getD 0 := by
        apply Classical.byContradiction
        intro hno; apply hsk_eq
        apply List.ext_getElem (by omega)
        intro i hi1 hi2
        apply Classical.byContradiction
        intro hne_i
        apply hno
        refine ⟨i, by omega, ?_⟩
        simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some]
        exact hne_i
      rcases hex with ⟨i, hi, hne_sk⟩
      have hpair_eq := congrArg (fun l => l[i]?.getD (0, 0)) hp_eq
      simp only [p1, p2, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, Prod.mk.injEq] at hpair_eq
      exact ⟨leafJ, S[i]?.getD 0, sk1[i]?.getD 0, sk2[i]?.getD 0, hne_sk, hpair_eq.2⟩
  · right
    exact porsValClimb_extract_collision O pkSeed leafJ P.Hp 0 p1 p2 a1 a2
      (hp1_fst.trans hp2_fst.symm) (by rw [hp1_fst]; exact htop1) hroot (Or.inl hp_eq)
      (by rw [ha1]; exact hm1') (by rw [ha2]; exact hm2')

/-- **Concrete `VerifySpec` (enforcing per-layer exact WOTS/auth lengths, canonical zero-padding,
    decoupled `K_J` + `H_COMMIT`, and concrete `porsReconstructConcrete` + `verifyHypertree`!).** -/
structure VerifySpec (P : Params) (O : Oracles)
    (pkSeed : Hash32) (root : Hash16) (msg : Nat) (sig : Signature) : Prop where
  j_range      : sig.leafJ < 2 ^ P.b
  pors_sk_len  : sig.porsSk.length = P.k
  pors_au_len  : sig.porsAuth.length = P.aMax
  ht_wots_len  : sig.htWots.length = P.d
  ht_auth_len  : sig.htAuth.length = P.d
  layer_w_len  : ∀ l, l < P.d → (sig.htWots[l]?.getD []).length = P.LL l
  layer_a_len  : ∀ l, l < P.d → (sig.htAuth[l]?.getD []).length = P.hL l
  pors_and_ht  :
    let mu  := O.hMsg pkSeed sig.saltR sig.leafJ root msg
    let S   := O.hSubset pkSeed sig.keyKJ sig.leafJ mu
    let res := porsReconstructConcrete P O pkSeed sig.leafJ S sig.porsSk sig.porsAuth
    let leafCommit := O.hCommit pkSeed sig.leafJ sig.keyKJ res.1
    S.length = P.k ∧
    StrictlyAsc S ∧
    AllLt (2 ^ P.Hp) S ∧
    res.2 ≤ P.aMax ∧
    allZeros (sig.porsAuth.drop res.2) ∧
    verifyHypertree P O pkSeed sig.leafJ leafCommit sig.htWots sig.htAuth P.d 0 = root

/-- Honest PORS fixture: for every leaf `J` and every valid sorted `k`-subset `S`, the honest
    opening (`S.map (honPorsSk J)`, `auth J S`) is fixed-length, canonically zero-padded, and
    reconstructs `honPorsRoot J`. This is a hypothesis about honest signing, not proved here. -/
structure HonestPors (P : Params) (O : Oracles) (pkSeed : Hash32)
    (honPorsRoot : Nat → Hash16) (honPorsSk : Nat → Nat → Hash16) where
  auth    : Nat → List Nat → List Hash16
  open_ok : ∀ J S, S.length = P.k → StrictlyAsc S → AllLt (2 ^ P.Hp) S →
    (auth J S).length = P.aMax ∧
    (porsReconstructConcrete P O pkSeed J S (S.map (honPorsSk J)) (auth J S)).1 = honPorsRoot J ∧
    allZeros ((auth J S).drop
      (porsReconstructConcrete P O pkSeed J S (S.map (honPorsSk J)) (auth J S)).2)

/-! ## Section 5: Transcript classification of verifying forgeries (WITH `VerifySpec`) -/

structure SignRecord where
  msg      : Nat
  saltR    : Hash16
  leafJ    : Nat
  keyKJ    : Hash16
  mu       : Hash32
  subset   : List Nat
  porsRoot : Hash16
  sig      : Signature

/-- Explicit concrete primitive breaks (every constructor carries an explicit, verifiable break!). -/
inductive ConcreteBreak (P : Params) (O : Oracles) (pkSeed : Hash32) (root : Hash16)
    (H : HonestHt P O pkSeed)
    (honKeyKJ : Nat → Hash16)
    (honPorsRoot : Nat → Hash16)
    (honPorsSk : Nat → Nat → Hash16)
    (transcript : List SignRecord)
    (mStar : Nat) (sigStar : Signature) : Prop where
  /-- (1) The forged 256-bit digest equals one recorded digest on a different header. -/
  | msgEtcr (rec : SignRecord)
      (hmem  : rec ∈ transcript)
      (hmu   : O.hMsg pkSeed sigStar.saltR sigStar.leafJ root mStar = rec.mu)
      (hdiff : mStar ≠ rec.msg ∨ sigStar.saltR ≠ rec.saltR ∨ sigStar.leafJ ≠ rec.leafJ)

  /-- (2) Hypertree primitive break (`NODE` collision, `WOTS_OTK` collision,
      `CHAIN_STEP` collision, or `BackwardWotsBreak`), extracted concretely by `verifyHypertree_extract_break`! -/
  | htBreak (hb : HtPrimBreak P O pkSeed H.wotsSk sigStar.htWots)

  /-- (3) `H_COMMIT` `DM-SPR` collision: `(K_J*, root_PORS*) ≠ (honKeyKJ J*, honPorsRoot J*)`
      yet `H_COMMIT` produces the identical 128-bit Layer-0 commitment! -/
  | commitCollision (rootStar : Hash16)
      (hne : sigStar.keyKJ ≠ honKeyKJ sigStar.leafJ ∨ rootStar ≠ honPorsRoot sigStar.leafJ)
      (heq : O.hCommit pkSeed sigStar.leafJ sigStar.keyKJ rootStar =
             O.hCommit pkSeed sigStar.leafJ (honKeyKJ sigStar.leafJ) (honPorsRoot sigStar.leafJ))

  /-- (4) PORS unopened-leaf preimage / tree break (`SM-PRE` on `PORS_LEAF` or `DM-SPR` on `NODE`),
      OR an explicit `PorsLeafCollision` / `NodeCollision` extracted by `pors_same_subset_extract_collision`
      in the identical-header SUF-CMA case! -/
  | porsBreak
      (hbad :
        (∃ (i idx : Nat),
            (O.hSubset pkSeed sigStar.keyKJ sigStar.leafJ
              (O.hMsg pkSeed sigStar.saltR sigStar.leafJ root mStar))[i]? = some idx ∧
            (∀ rec ∈ transcript, rec.leafJ = sigStar.leafJ → idx ∉ rec.subset) ∧
            -- The forged signature itself carries the honest secret of a never-opened leaf:
            sigStar.porsSk[i]? = some (honPorsSk sigStar.leafJ idx))
        ∨ PorsLeafCollision O pkSeed
        ∨ NodeCollision O pkSeed)

  /-- (5) Non-interleaved Independent-Key `MT-r-TSR` break on `H_SUBSET` with decoupled uniform `K_J`! -/
  | mtRTsrBreak
      (hvisited : ∃ rec ∈ transcript, rec.leafJ = sigStar.leafJ)
      (hfreshMu : ∀ rec ∈ transcript,
          O.hMsg pkSeed sigStar.saltR sigStar.leafJ root mStar ≠ rec.mu)
      (hcovered : ∀ idx ∈ O.hSubset pkSeed (honKeyKJ sigStar.leafJ) sigStar.leafJ
                            (O.hMsg pkSeed sigStar.saltR sigStar.leafJ root mStar),
          ∃ rec ∈ transcript, rec.leafJ = sigStar.leafJ ∧ idx ∈ rec.subset)

/-- Honest transcript invariant linking `SignRecord` to `H`, `honKeyKJ`, `honPorsRoot`, and `O`
    It does NOT require each record to satisfy `VerifySpec` (no subset-length, sibling-count, or
    canonical-secret condition on records); it requires only the listed consistency facts. -/
def ValidTranscript (P : Params) (O : Oracles) (pkSeed : Hash32) (root : Hash16)
    (H : HonestHt P O pkSeed) (honKeyKJ honPorsRoot : Nat → Hash16)
    (transcript : List SignRecord) : Prop :=
  ∀ rec ∈ transcript,
    rec.keyKJ = honKeyKJ rec.leafJ ∧
    rec.sig.keyKJ = honKeyKJ rec.leafJ ∧
    rec.sig.saltR = rec.saltR ∧
    rec.sig.leafJ = rec.leafJ ∧
    rec.leafJ < 2 ^ P.b ∧
    StrictlyAsc rec.subset ∧
    AllLt (2 ^ P.Hp) rec.subset ∧
    rec.sig.porsSk.length = P.k ∧
    rec.sig.porsAuth.length = P.aMax ∧
    rec.sig.htWots.length = P.d ∧
    rec.sig.htAuth.length = P.d ∧
    rec.porsRoot = honPorsRoot rec.leafJ ∧
    rec.mu = O.hMsg pkSeed rec.saltR rec.leafJ root rec.msg ∧
    rec.subset = O.hSubset pkSeed rec.keyKJ rec.leafJ rec.mu ∧
    (porsIndexClimb P.Hp rec.subset).1.length = 1 ∧
    (porsReconstructConcrete P O pkSeed rec.leafJ rec.subset rec.sig.porsSk rec.sig.porsAuth).1 = honPorsRoot rec.leafJ ∧
    allZeros (rec.sig.porsAuth.drop (porsReconstructConcrete P O pkSeed rec.leafJ rec.subset rec.sig.porsSk rec.sig.porsAuth).2) ∧
    (∀ l, l < P.d →
      let idxL := rec.leafJ / (2 ^ ((List.range l).foldl (fun acc j => acc + P.hL j) 0))
      let trL  := idxL / (2 ^ P.hL l)
      let lfL  := idxL % (2 ^ P.hL l)
      rec.sig.htAuth[l]?.getD [] = H.authPath l trL lfL ∧
      (l = 0 → rec.sig.htWots[l]?.getD [] =
        wotsSignElems O pkSeed l trL lfL (P.wL l)
          (O.unrankV (P.LL l) (P.wL l) (P.VL l)
            (O.hCommit pkSeed rec.leafJ (honKeyKJ rec.leafJ) (honPorsRoot rec.leafJ)))
          (H.wotsSk l trL lfL)) ∧
      (0 < l → rec.sig.htWots[l]?.getD [] =
        wotsSignElems O pkSeed l trL lfL (P.wL l)
          (O.unrankV (P.LL l) (P.wL l) (P.VL l) (H.treeRoot (l - 1) idxL))
          (H.wotsSk l trL lfL)))

/-- **Theorem 4 (Transcript classification of a verifying forgery; fresh-header and identical-header cases):**
    Assuming `VerifySpec P O pkSeed root mStar sigStar` holds, `P.k ≥ 1`, `P.d ≥ 1`, `root = H.treeRoot (P.d - 1) 0`,
    and `(mStar, sigStar) ≠ (rec.msg, rec.sig)` for every record in a `ValidTranscript`,
    the forgery concretely yields `ConcreteBreak` (extracting an explicit `H_MSG` eTCR break,
    explicit `HtPrimBreak` via `verifyHypertree_extract_break`, explicit `H_COMMIT` collision,
    explicit `PORS` break, or explicit decoupled-`K_J` `MT-r-TSR` break)! -/
theorem dpors_suf_cma_transcript_classification
    (P : Params) (O : Oracles) (U : UnrankSpec P O)
    (pkSeed : Hash32) (root : Hash16)
    (H : HonestHt P O pkSeed)
    (honKeyKJ honPorsRoot : Nat → Hash16) (honPorsSk : Nat → Nat → Hash16)
    (HP : HonestPors P O pkSeed honPorsRoot honPorsSk)
    (transcript : List SignRecord)
    (mStar : Nat) (sigStar : Signature)
    (hd1 : 1 ≤ P.d)
    (hk1 : 1 ≤ P.k)
    (hRoot : ∀ leafJ, leafJ < 2 ^ P.b →
        H.treeRoot (P.d - 1) (leafJ / (2 ^ ((List.range P.d).foldl (fun acc j => acc + P.hL j) 0))) = root)
    (hValidTr : ValidTranscript P O pkSeed root H honKeyKJ honPorsRoot transcript)
    (hVer : VerifySpec P O pkSeed root mStar sigStar)
    (hForge : ∀ rec ∈ transcript, mStar ≠ rec.msg ∨ sigStar ≠ rec.sig) :
    ConcreteBreak P O pkSeed root H honKeyKJ honPorsRoot honPorsSk transcript mStar sigStar := by
  rcases hVer.pors_and_ht with ⟨hSlen, hSAsc, hSLt, hRmLe, hZeroStar, hHtRoot⟩
  let muStar := O.hMsg pkSeed sigStar.saltR sigStar.leafJ root mStar
  let Sstar  := O.hSubset pkSeed sigStar.keyKJ sigStar.leafJ muStar
  let rootStar := (porsReconstructConcrete P O pkSeed sigStar.leafJ Sstar sigStar.porsSk sigStar.porsAuth).1
  let commitStar := O.hCommit pkSeed sigStar.leafJ sigStar.keyKJ rootStar
  let commitHon  := O.hCommit pkSeed sigStar.leafJ (honKeyKJ sigStar.leafJ) (honPorsRoot sigStar.leafJ)
  -- Step 1: Does `commitStar = commitHon`? If not, `verifyHypertree_extract_break` extracts an explicit `HtPrimBreak`!
  by_cases hCommEq : commitStar = commitHon
  · -- Step 2: Does `(sigStar.keyKJ, rootStar) = (honKeyKJ J*, honPorsRoot J*)`? If not, explicit `H_COMMIT` collision!
    by_cases hKrEq : sigStar.keyKJ = honKeyKJ sigStar.leafJ ∧ rootStar = honPorsRoot sigStar.leafJ
    · rcases hKrEq with ⟨hKJ, hPR⟩
      -- Step 3: Split on fresh header vs identical header!
      by_cases hSameHdr : ∃ rec ∈ transcript,
          mStar = rec.msg ∧ sigStar.saltR = rec.saltR ∧ sigStar.leafJ = rec.leafJ
      · -- IDENTICAL-HEADER SUF-CMA CASE!
        rcases hSameHdr with ⟨rec, hmem, hmEq, hrEq, hjEq⟩
        rcases hValidTr rec hmem with
          ⟨hrecKJ, hsigKJ, hsigR, hsigJ, _, _, _, hrecSkLen, hrecAuLen, hrecWlen, hrecAlen,
           hrecPR, hrecMu, hrecSub, hrecTop1, hrecRoot, hrecZeros, hrecHt⟩
        have hSigNe : sigStar ≠ rec.sig := by
          rcases hForge rec hmem with h1 | h2
          · exact False.elim (h1 hmEq)
          · exact h2
        have hKJ_rec : sigStar.keyKJ = rec.sig.keyKJ := by rw [hKJ, hjEq, hsigKJ]
        by_cases hPorsDiff : sigStar.porsSk ≠ rec.sig.porsSk ∨ sigStar.porsAuth ≠ rec.sig.porsAuth
        · -- Extract EXPLICIT `PorsLeafCollision ∨ NodeCollision` using `pors_same_subset_extract_collision` + `allZeros_unique`!
          have hS_eq : Sstar = rec.subset := by
            dsimp only [Sstar, muStar]
            rw [hrecSub, hrecMu, hrecKJ, hmEq, hrEq, hKJ, hjEq]
          have hTop1Star : (porsIndexClimb P.Hp Sstar).1.length = 1 := by rw [hS_eq]; exact hrecTop1
          have hSameRoot :
              (porsReconstructConcrete P O pkSeed sigStar.leafJ Sstar sigStar.porsSk sigStar.porsAuth).1 =
              (porsReconstructConcrete P O pkSeed sigStar.leafJ Sstar rec.sig.porsSk rec.sig.porsAuth).1 := by
            have h1 : (porsReconstructConcrete P O pkSeed sigStar.leafJ Sstar sigStar.porsSk sigStar.porsAuth).1 =
                      honPorsRoot sigStar.leafJ := hPR
            rw [h1, hjEq, hS_eq, hrecRoot]
          have hZerosRec : allZeros (rec.sig.porsAuth.drop
              (porsReconstructConcrete P O pkSeed sigStar.leafJ Sstar rec.sig.porsSk rec.sig.porsAuth).2) := by
            rw [hjEq, hS_eq]; exact hrecZeros
          apply ConcreteBreak.porsBreak
          right
          exact pors_same_subset_extract_collision P O pkSeed sigStar.leafJ Sstar
            sigStar.porsSk rec.sig.porsSk sigStar.porsAuth rec.sig.porsAuth
            hSlen hVer.pors_sk_len hrecSkLen hVer.pors_au_len hrecAuLen
            hTop1Star hRmLe hZeroStar hZerosRec hSameRoot hPorsDiff
        · -- `porsSk` and `porsAuth` match `rec.sig`, so `htWots ≠ rec.sig.htWots` or `htAuth ≠ rec.sig.htAuth`!
          have hPorsEq : sigStar.porsSk = rec.sig.porsSk ∧ sigStar.porsAuth = rec.sig.porsAuth :=
            ⟨Classical.byContradiction (fun h => hPorsDiff (Or.inl h)),
             Classical.byContradiction (fun h => hPorsDiff (Or.inr h))⟩
          have hHtNe : sigStar.htWots ≠ rec.sig.htWots ∨ sigStar.htAuth ≠ rec.sig.htAuth := by
            apply Classical.byContradiction
            intro hno; apply hSigNe
            have hw : sigStar.htWots = rec.sig.htWots := Classical.byContradiction (fun h => hno (Or.inl h))
            have ha : sigStar.htAuth = rec.sig.htAuth := Classical.byContradiction (fun h => hno (Or.inr h))
            have hsr : sigStar.saltR = rec.sig.saltR := hrEq.trans hsigR.symm
            have hsj : sigStar.leafJ = rec.sig.leafJ := hjEq.trans hsigJ.symm
            cases sigStar; cases hrecSig : rec.sig
            rw [hrecSig] at hsr hsj hKJ_rec hPorsEq hw ha
            simp only at hsr hsj hKJ_rec hPorsEq hw ha
            rw [hsr, hsj, hKJ_rec, hPorsEq.1, hPorsEq.2, hw, ha]
          -- Extract differing layer `l < P.d` and invoke concrete `verifyHypertree_extract_break`!
          have hLayerDiff : ∃ l, 0 ≤ l ∧ l < 0 + P.d ∧
              let idxL := sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))
              let trL  := idxL / (2 ^ P.hL l)
              let lfL  := idxL % (2 ^ P.hL l)
              sigStar.htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
              (l = 0 ∧ sigStar.htWots[l]?.getD [] ≠
                wotsSignElems O pkSeed l trL lfL (P.wL l)
                  (O.unrankV (P.LL l) (P.wL l) (P.VL l) commitHon) (H.wotsSk l trL lfL)) ∨
              (0 < l ∧ sigStar.htWots[l]?.getD [] ≠
                wotsSignElems O pkSeed l trL lfL (P.wL l)
                  (O.unrankV (P.LL l) (P.wL l) (P.VL l) (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL)) := by
            apply Classical.byContradiction
            intro hAllHon
            -- Show `sigStar.htWots = rec.sig.htWots` AND `sigStar.htAuth = rec.sig.htAuth` by extensionality!
            have hw_eq : sigStar.htWots = rec.sig.htWots := by
              apply List.ext_getElem (by rw [hVer.ht_wots_len, hrecWlen])
              intro l hl1 hl2
              have hld : l < P.d := by rw [← hVer.ht_wots_len]; exact hl1
              have hnotl : ¬(
                  let idxL := sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))
                  let trL  := idxL / (2 ^ P.hL l)
                  let lfL  := idxL % (2 ^ P.hL l)
                  sigStar.htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
                  (l = 0 ∧ sigStar.htWots[l]?.getD [] ≠
                    wotsSignElems O pkSeed l trL lfL (P.wL l)
                      (O.unrankV (P.LL l) (P.wL l) (P.VL l) commitHon) (H.wotsSk l trL lfL)) ∨
                  (0 < l ∧ sigStar.htWots[l]?.getD [] ≠
                    wotsSignElems O pkSeed l trL lfL (P.wL l)
                      (O.unrankV (P.LL l) (P.wL l) (P.VL l) (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) :=
                fun h => hAllHon ⟨l, Nat.zero_le l, by omega, h⟩
              rcases hrecHt l hld with ⟨_, hw0, hwpos⟩
              have hget1 : sigStar.htWots[l]?.getD [] = sigStar.htWots[l]'hl1 := by simp [List.getElem?_eq_getElem hl1]
              have hget2 : rec.sig.htWots[l]?.getD [] = rec.sig.htWots[l]'hl2 := by simp [List.getElem?_eq_getElem hl2]
              have hidx_eq :
                  sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0)) =
                  rec.leafJ / (2 ^ ((List.range l).foldl (fun acc j => acc + P.hL j) 0)) := by
                have h0 : l - 0 = l := Nat.sub_zero l
                have hfun : (fun acc j => acc + P.hL (0 + j)) = (fun acc j => acc + P.hL j) := by
                  funext acc j; rw [Nat.zero_add]
                rw [hjEq, h0, hfun]
              by_cases hl0 : l = 0
              · have hs_eq : sigStar.htWots[l]?.getD [] =
                    wotsSignElems O pkSeed l
                      ((sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) / (2 ^ P.hL l))
                      ((sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) % (2 ^ P.hL l))
                      (P.wL l) (O.unrankV (P.LL l) (P.wL l) (P.VL l) commitHon)
                      (H.wotsSk l
                        ((sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) / (2 ^ P.hL l))
                        ((sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) % (2 ^ P.hL l))) :=
                  Classical.byContradiction (fun hne => hnotl (Or.inr (Or.inl ⟨hl0, hne⟩)))
                rw [hget1] at hs_eq; rw [hget2] at hw0
                rw [hs_eq, hw0 hl0, hidx_eq]
                dsimp only [commitHon]; rw [hjEq]
              · have hs_eq : sigStar.htWots[l]?.getD [] =
                    wotsSignElems O pkSeed l
                      ((sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) / (2 ^ P.hL l))
                      ((sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) % (2 ^ P.hL l))
                      (P.wL l)
                      (O.unrankV (P.LL l) (P.wL l) (P.VL l)
                        (H.treeRoot (l - 1) (sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0)))))
                      (H.wotsSk l
                        ((sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) / (2 ^ P.hL l))
                        ((sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) % (2 ^ P.hL l))) :=
                  Classical.byContradiction (fun hne => hnotl (Or.inr (Or.inr ⟨by omega, hne⟩)))
                rw [hget1] at hs_eq; rw [hget2] at hwpos
                rw [hs_eq, hwpos (by omega), hidx_eq]
            have ha_eq : sigStar.htAuth = rec.sig.htAuth := by
              apply List.ext_getElem (by rw [hVer.ht_auth_len, hrecAlen])
              intro l hl1 hl2
              have hld : l < P.d := by rw [← hVer.ht_auth_len]; exact hl1
              have hnotl : ¬(
                  let idxL := sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))
                  let trL  := idxL / (2 ^ P.hL l)
                  let lfL  := idxL % (2 ^ P.hL l)
                  sigStar.htAuth[l]?.getD [] ≠ H.authPath l trL lfL ∨
                  (l = 0 ∧ sigStar.htWots[l]?.getD [] ≠
                    wotsSignElems O pkSeed l trL lfL (P.wL l)
                      (O.unrankV (P.LL l) (P.wL l) (P.VL l) commitHon) (H.wotsSk l trL lfL)) ∨
                  (0 < l ∧ sigStar.htWots[l]?.getD [] ≠
                    wotsSignElems O pkSeed l trL lfL (P.wL l)
                      (O.unrankV (P.LL l) (P.wL l) (P.VL l) (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) :=
                fun h => hAllHon ⟨l, Nat.zero_le l, by omega, h⟩
              rcases hrecHt l hld with ⟨ha_hon, _, _⟩
              have hget1 : sigStar.htAuth[l]?.getD [] = sigStar.htAuth[l]'hl1 := by simp [List.getElem?_eq_getElem hl1]
              have hget2 : rec.sig.htAuth[l]?.getD [] = rec.sig.htAuth[l]'hl2 := by simp [List.getElem?_eq_getElem hl2]
              have hs_eq : sigStar.htAuth[l]?.getD [] =
                  H.authPath l
                    ((sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) / (2 ^ P.hL l))
                    ((sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0))) % (2 ^ P.hL l)) :=
                Classical.byContradiction (fun hne => hnotl (Or.inl hne))
              have hidx_eq :
                  sigStar.leafJ / (2 ^ ((List.range (l - 0)).foldl (fun acc j => acc + P.hL (0 + j)) 0)) =
                  rec.leafJ / (2 ^ ((List.range l).foldl (fun acc j => acc + P.hL j) 0)) := by
                have h0 : l - 0 = l := Nat.sub_zero l
                have hfun : (fun acc j => acc + P.hL (0 + j)) = (fun acc j => acc + P.hL j) := by
                  funext acc j; rw [Nat.zero_add]
                rw [hjEq, h0, hfun]
              rw [hget1] at hs_eq; rw [hget2] at ha_hon
              rw [hs_eq, ha_hon, hidx_eq]
            -- Contradict `hHtNe`!
            rcases hHtNe with h1 | h2
            · exact h1 hw_eq
            · exact h2 ha_eq
          apply ConcreteBreak.htBreak
          apply verifyHypertree_extract_break P O U pkSeed H P.d 0 sigStar.leafJ commitHon commitStar
            sigStar.htWots sigStar.htAuth
            (fun l _ hl => hVer.layer_w_len l (by omega))
            (fun l _ hl => hVer.layer_a_len l (by omega))
            (Or.inr hLayerDiff)
          have hd0 : P.d ≠ 0 := by omega
          simp only [hd0, ite_false, Nat.zero_add]
          rw [hRoot sigStar.leafJ hVer.j_range]
          exact hHtRoot
      · -- FRESH-HEADER CASE (`(mStar, saltR, leafJ)` distinct from all honest records!)
        have hFreshHdr : ∀ rec ∈ transcript,
            mStar ≠ rec.msg ∨ sigStar.saltR ≠ rec.saltR ∨ sigStar.leafJ ≠ rec.leafJ := by
          intro rec hmem
          apply Classical.byContradiction
          intro hno
          apply hSameHdr
          exact ⟨rec, hmem,
            Classical.byContradiction (fun h => hno (Or.inl h)),
            Classical.byContradiction (fun h => hno (Or.inr (Or.inl h))),
            Classical.byContradiction (fun h => hno (Or.inr (Or.inr h)))⟩
        by_cases hMuColl : ∃ rec ∈ transcript, muStar = rec.mu
        · rcases hMuColl with ⟨rec, hmem, hmu⟩
          exact ConcreteBreak.msgEtcr rec hmem hmu (hFreshHdr rec hmem)
        · have hFreshMu : ∀ rec ∈ transcript, muStar ≠ rec.mu := fun rec hmem heq => hMuColl ⟨rec, hmem, heq⟩
          have hSnonEmpty : O.hSubset pkSeed (honKeyKJ sigStar.leafJ) sigStar.leafJ muStar ≠ [] := by
            intro hnil
            have h0 : (O.hSubset pkSeed sigStar.keyKJ sigStar.leafJ muStar).length = 0 := by
              rw [hKJ, hnil]; rfl
            have hPk : (O.hSubset pkSeed sigStar.keyKJ sigStar.leafJ muStar).length = P.k := hSlen
            omega
          by_cases hCov : ∀ idx ∈ O.hSubset pkSeed (honKeyKJ sigStar.leafJ) sigStar.leafJ muStar,
              ∃ rec ∈ transcript, rec.leafJ = sigStar.leafJ ∧ idx ∈ rec.subset
          · cases hSeq : O.hSubset pkSeed (honKeyKJ sigStar.leafJ) sigStar.leafJ muStar with
            | nil => exact False.elim (hSnonEmpty hSeq)
            | cons idx0 rest =>
                have hmem0 : idx0 ∈ O.hSubset pkSeed (honKeyKJ sigStar.leafJ) sigStar.leafJ muStar := by
                  rw [hSeq]; exact List.mem_cons_self ..
                rcases hCov idx0 hmem0 with ⟨rec0, hrec0, hJ0, _⟩
                exact ConcreteBreak.mtRTsrBreak ⟨rec0, hrec0, hJ0⟩ hFreshMu hCov
          · apply ConcreteBreak.porsBreak
            have hSeqK : O.hSubset pkSeed (honKeyKJ sigStar.leafJ) sigStar.leafJ muStar = Sstar := by
              dsimp only [Sstar]; rw [hKJ]
            rw [hSeqK] at hCov
            have hUn : ∃ idx ∈ Sstar,
                ∀ rec ∈ transcript, rec.leafJ = sigStar.leafJ → idx ∉ rec.subset := by
              apply Classical.byContradiction
              intro hNo; apply hCov
              intro idx hidx
              apply Classical.byContradiction
              intro hNoRec
              exact hNo ⟨idx, hidx, fun rec hmem hJ hin => hNoRec ⟨rec, hmem, hJ, hin⟩⟩
            rcases hUn with ⟨idx, hidxMem, hidxUn⟩
            have hSlen' : Sstar.length = P.k := hSlen
            have hSne : Sstar ≠ [] := by
              intro h; rw [h] at hSlen'; simp at hSlen'; omega
            rcases HP.open_ok sigStar.leafJ Sstar hSlen' hSAsc hSLt with ⟨haLen, hrootH, hzH⟩
            by_cases hsame : sigStar.porsSk = Sstar.map (honPorsSk sigStar.leafJ)
            · -- The forgery's own `porsSk` equals the honest secrets, including a never-opened leaf.
              left
              rcases List.mem_iff_getElem.mp hidxMem with ⟨i, hi, hget⟩
              refine ⟨i, idx, ?_, hidxUn, ?_⟩
              · exact (List.getElem?_eq_getElem hi).trans (congrArg some hget)
              · rw [hsame, List.getElem?_map, List.getElem?_eq_getElem hi, hget]; rfl
            · -- Otherwise it opens the same root with different leaf secrets: explicit collision.
              right
              have htop1 : (porsIndexClimb P.Hp Sstar).1.length = 1 :=
                (concrete_pors_amax_ceiling P.Hp P.Hp Sstar (Nat.le_refl _)
                  (allLt_of_strictlyAsc_len _ _ hSAsc hSLt) hSne hSAsc hSLt).1
              exact pors_same_subset_extract_collision P O pkSeed sigStar.leafJ Sstar
                sigStar.porsSk (Sstar.map (honPorsSk sigStar.leafJ))
                sigStar.porsAuth (HP.auth sigStar.leafJ Sstar)
                hSlen' hVer.pors_sk_len (by rw [List.length_map]; exact hSlen')
                hVer.pors_au_len haLen htop1 hRmLe hZeroStar hzH
                (hPR.trans hrootH.symm) (Or.inl hsame)
    · have hne : sigStar.keyKJ ≠ honKeyKJ sigStar.leafJ ∨ rootStar ≠ honPorsRoot sigStar.leafJ := by
        apply Classical.byContradiction
        intro hno; apply hKrEq
        exact ⟨Classical.byContradiction (fun h => hno (Or.inl h)),
               Classical.byContradiction (fun h => hno (Or.inr h))⟩
      exact ConcreteBreak.commitCollision rootStar hne hCommEq
  · apply ConcreteBreak.htBreak
    apply verifyHypertree_extract_break P O U pkSeed H P.d 0 sigStar.leafJ commitHon commitStar
      sigStar.htWots sigStar.htAuth
      (fun l _ hl => hVer.layer_w_len l (by omega))
      (fun l _ hl => hVer.layer_a_len l (by omega))
      (Or.inl hCommEq)
    have hd0 : P.d ≠ 0 := by omega
    simp only [hd0, ite_false, Nat.zero_add]
    rw [hRoot sigStar.leafJ hVer.j_range]
    exact hHtRoot

/-- **Theorem 5 (Concrete Multi-Layer Honest Hypertree Completeness — 0% Abort):**
    Honest WOTS-CS* signatures and honest Merkle auth paths across all `rem` layers reconstruct
    the exact honest top root `H.treeRoot (layer + rem - 1) ...` deterministically. -/
theorem honest_hypertree_complete (P : Params) (O : Oracles) (U : UnrankSpec P O)
    (pkSeed : Hash32) (H : HonestHt P O pkSeed) :
    ∀ (rem layer leafJ : Nat) (curHon : Hash16)
      (htWots htAuth : List (List Hash16)),
      (∀ l, layer ≤ l → l < layer + rem →
        let idxL := leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0))
        let trL  := idxL / (2 ^ P.hL l)
        let lfL  := idxL % (2 ^ P.hL l)
        htAuth[l]?.getD [] = H.authPath l trL lfL ∧
        (l = layer → htWots[l]?.getD [] =
          wotsSignElems O pkSeed l trL lfL (P.wL l)
            (O.unrankV (P.LL l) (P.wL l) (P.VL l) curHon) (H.wotsSk l trL lfL)) ∧
        (layer < l → htWots[l]?.getD [] =
          wotsSignElems O pkSeed l trL lfL (P.wL l)
            (O.unrankV (P.LL l) (P.wL l) (P.VL l) (H.treeRoot (l - 1) idxL)) (H.wotsSk l trL lfL))) →
      verifyHypertree P O pkSeed leafJ curHon htWots htAuth rem layer =
        (if rem = 0 then curHon
         else H.treeRoot (layer + rem - 1)
                (leafJ / (2 ^ ((List.range rem).foldl (fun acc j => acc + P.hL (layer + j)) 0)))) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _; simp [verifyHypertree]
  | succ r ih =>
      intro layer leafJ curHon htWots htAuth hhon
      simp only [verifyHypertree]
      rcases hhon layer (Nat.le_refl _) (by omega) with ⟨ha0, hw0, _⟩
      have hw_cur : htWots[layer]?.getD [] =
          wotsSignElems O pkSeed layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer)) (P.wL layer)
            (O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) curHon)
            (H.wotsSk layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer))) := by
        simpa only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] using hw0 rfl
      have ha_cur : htAuth[layer]?.getD [] =
          H.authPath layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer)) := by
        simpa only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] using ha0
      rw [hw_cur, ha_cur]
      have hlen_v : (O.unrankV (P.LL layer) (P.wL layer) (P.VL layer) curHon).length =
          (H.wotsSk layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer))).length := by
        rw [U.len_ok, H.wotsSk_len]
      rw [wots_cs_layer_complete O pkSeed layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer))
            (P.wL layer) _ _ hlen_v (U.bnd_ok layer curHon)]
      rw [H.climb_ok layer (leafJ / (2 ^ P.hL layer)) (leafJ % (2 ^ P.hL layer))
            (Nat.mod_lt _ (Nat.two_pow_pos _))]
      have hsub := ih (layer + 1) (leafJ / (2 ^ P.hL layer))
        (H.treeRoot layer (leafJ / (2 ^ P.hL layer))) htWots htAuth
      have hfold_shift : ∀ m,
          (List.range (1 + m)).foldl (fun acc j => acc + P.hL (layer + j)) 0 =
          P.hL layer + (List.range m).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0 := by
        intro m; induction m with
        | zero => simp
        | succ t iht =>
            have h1t : 1 + (t + 1) = (1 + t) + 1 := by omega
            rw [h1t, List.range_succ, List.foldl_append, List.range_succ, List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]
            have harg : layer + (1 + t) = (layer + 1) + t := by omega
            rw [harg, iht]; omega
      have hres : verifyHypertree P O pkSeed (leafJ / (2 ^ P.hL layer))
          (H.treeRoot layer (leafJ / (2 ^ P.hL layer))) htWots htAuth r (layer + 1) =
          (if r = 0 then H.treeRoot layer (leafJ / (2 ^ P.hL layer))
           else H.treeRoot ((layer + 1) + r - 1)
                  ((leafJ / (2 ^ P.hL layer)) /
                    (2 ^ ((List.range r).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)))) := by
        apply hsub
        intro l hlo hhi
        have hdiv :
            leafJ / (2 ^ ((List.range (l - layer)).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
            (leafJ / (2 ^ P.hL layer)) /
              (2 ^ ((List.range (l - (layer + 1))).foldl (fun acc j => acc + P.hL ((layer + 1) + j)) 0)) := by
          have hs1 : l - layer = 1 + (l - (layer + 1)) := by omega
          rw [hs1, hfold_shift, Nat.pow_add, ← Nat.div_div_eq_div_mul]
        rcases hhon l (by omega) (by omega) with ⟨hal, _, hwl⟩
        rw [hdiv] at hal hwl
        refine ⟨hal, ?_, ?_⟩
        · intro hl1
          subst hl1
          simp only [Nat.sub_self, List.range_zero, List.foldl_nil, Nat.pow_zero, Nat.div_one] at hwl ⊢
          have hsub0 : layer + 1 - 1 = layer := by omega
          rw [hsub0] at hwl
          exact hwl (by omega)
        · intro hlgt
          exact hwl (by omega)
      rw [hres]
      cases r with
      | zero =>
          simp only [ite_true, Nat.succ_ne_zero, ite_false]
          have hlay : layer + 1 - 1 = layer := by omega
          have hidx : leafJ / (2 ^ ((List.range 1).foldl (fun acc j => acc + P.hL (layer + j)) 0)) =
              leafJ / (2 ^ P.hL layer) := by simp
          rw [hlay, hidx]
      | succ r' =>
          simp only [Nat.succ_ne_zero, ite_false]
          have h1 : r' + 1 + 1 = 1 + (r' + 1) := by omega
          have hlay : layer + (r' + 1 + 1) - 1 = (layer + 1) + (r' + 1) - 1 := by omega
          rw [hlay, h1, hfold_shift, Nat.pow_add, ← Nat.div_div_eq_div_mul]

/-- **Corollary 5B (fresh-message case of the transcript classification):** -/
theorem dpors_euf_cma_transcript_classification
    (P : Params) (O : Oracles) (U : UnrankSpec P O)
    (pkSeed : Hash32) (root : Hash16)
    (H : HonestHt P O pkSeed)
    (honKeyKJ honPorsRoot : Nat → Hash16) (honPorsSk : Nat → Nat → Hash16)
    (HP : HonestPors P O pkSeed honPorsRoot honPorsSk)
    (transcript : List SignRecord)
    (mStar : Nat) (sigStar : Signature)
    (hd1 : 1 ≤ P.d) (hk1 : 1 ≤ P.k)
    (hRoot : ∀ leafJ, leafJ < 2 ^ P.b →
        H.treeRoot (P.d - 1) (leafJ / (2 ^ ((List.range P.d).foldl (fun acc j => acc + P.hL j) 0))) = root)
    (hValidTr : ValidTranscript P O pkSeed root H honKeyKJ honPorsRoot transcript)
    (hVer : VerifySpec P O pkSeed root mStar sigStar)
    (hFreshMsg : ∀ rec ∈ transcript, mStar ≠ rec.msg) :
    ConcreteBreak P O pkSeed root H honKeyKJ honPorsRoot honPorsSk transcript mStar sigStar :=
  dpors_suf_cma_transcript_classification P O U pkSeed root H honKeyKJ honPorsRoot honPorsSk HP transcript mStar sigStar
    hd1 hk1 hRoot hValidTr hVer (fun rec hmem => Or.inl (hFreshMsg rec hmem))

#print axioms wots_cs_antichain
#print axioms wots_cs_no_forward_forge
#print axioms pors_union_len_le
#print axioms porsIndexStep_props
#print axioms porsIndexStep_asc_bound
#print axioms concrete_pors_amax_ceiling
#print axioms walkChain_add
#print axioms wots_cs_layer_complete
#print axioms climbMerkle_extract_collision
#print axioms wots_same_root_diff_sig_break
#print axioms wots_diff_root_break
#print axioms verifyHypertree_extract_break
#print axioms porsValStep_extract_collision
#print axioms porsValStep_eq_indexStep
#print axioms porsValClimb_consumed_eq
#print axioms porsValClimb_extract_collision
#print axioms pors_same_subset_extract_collision
#print axioms allZeros_unique
#print axioms honest_hypertree_complete
#print axioms dpors_suf_cma_transcript_classification
#print axioms dpors_euf_cma_transcript_classification
#print axioms csUnrank_props
#print axioms csUnrank_inj
#print axioms csWays_w64_ok
#print axioms csWays_w80_ok
#print axioms csWays_w128_ok
#print axioms csWays_w160_ok
#print axioms csWays_w1024_ok
#print axioms unrankSpec_of_csUnrank
#print axioms unrankSpec_dpors42s_inhabited
#print axioms backwardWotsBreak_strict
#print axioms porsIndexClimb_asc_bound
#print axioms concrete_pors_root_index

end DporsPure
