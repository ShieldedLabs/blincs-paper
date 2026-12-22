import BlincsCns

/- An ordered partition by a WOTS mask in the verifier. The position in
   each remaining list is local. The channel stored there stays global. -/
namespace Blincs.Buckets
open SlincsV2S1

def select {α : Type} (pm : Nat) (wanted : Bool) : Nat → List α → List α
  | _, [] => []
  | i, a::as =>
    let rest := select pm wanted (i+1) as
    if pm.testBit i = wanted then a::rest else rest

def tagged {α : Type} (v : Nat) : List α → List Nat → List α
  | a::as,d::ds => if d = v then a::tagged v as ds else tagged v as ds
  | _,_ => []

def Bits (pm i v : Nat) (ds : List Nat) : Prop :=
  ∀ j, i ≤ j → j < i+ds.length →
    (pm.testBit j = true ↔ j ∈ (unmergeBucketAt v i ds).1)

theorem mem_ge (i v j : Nat) (ds : List Nat)
    (h : j ∈ (unmergeBucketAt v i ds).1) : i ≤ j := by
  induction ds generalizing i with
  | nil => simp [unmergeBucketAt] at h
  | cons d ds ih =>
    by_cases e : d=v
    · simp only [unmergeBucketAt,ite_eq_left e,List.mem_cons] at h
      rcases h with rfl|mem
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (ih _ mem)
    · simp only [unmergeBucketAt,ite_eq_right e] at h
      exact Nat.le_trans (Nat.le_succ _) (ih _ h)

theorem peel {pm i v d : Nat} {ds : List Nat} (h : Bits pm i v (d::ds)) :
    pm.testBit i = decide (d=v) ∧ Bits pm (i+1) v ds := by
  constructor
  · have a := h i (by omega) (by simp)
    have ne : i ∉ (unmergeBucketAt v (i+1) ds).1 := fun m => by
      have := mem_ge _ _ _ _ m
      omega
    by_cases e : d=v
    · simp only [unmergeBucketAt,e,ite_true,List.mem_cons,true_or,iff_true] at a
      rw [a,decide_eq_true e]
    · simp only [unmergeBucketAt,ite_eq_right e,ne,iff_false,Bool.not_eq_true] at a
      rw [a,decide_eq_false e]
  · intro j lo hi
    have a := h j (by omega) (by simp;omega)
    by_cases e : d=v
    · simpa only [unmergeBucketAt,ite_eq_left e,List.mem_cons,show j ≠ i by omega,false_or] using a
    · simpa only [unmergeBucketAt,ite_eq_right e] using a

theorem selected {α : Type} (xs : List α) (ds : List Nat) (v pm i : Nat)
    (hit : Bits pm i v ds) (len : xs.length = ds.length) :
    select pm true i xs = tagged v xs ds := by
  induction xs generalizing ds i with
  | nil => simp [tagged,select]
  | cons a xs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      obtain ⟨h,t⟩ := peel hit
      simp only [select,tagged,h,decide_eq_true_eq,ih ds _ t (by simpa using len)]

theorem omitted {α : Type} (xs : List α) (ds : List Nat) (v pm i w : Nat)
    (hit : Bits pm i v ds) (len : xs.length = ds.length) (ne : w ≠ v) :
    tagged w (select pm false i xs) (unmergeBucketAt v i ds).2 = tagged w xs ds := by
  induction xs generalizing ds i with
  | nil => simp [tagged,select]
  | cons a xs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      obtain ⟨h,t⟩ := peel hit
      have g := ih ds _ t (by simpa using len)
      by_cases e : d=v
      · simp only [select,h,decide_eq_true e,Bool.true_eq_false,ite_false,
          unmergeBucketAt,ite_eq_left e,tagged,ite_eq_right (show d ≠ w from e ▸ Ne.symm ne),g]
      · simp only [select,h,decide_eq_false e,ite_true,unmergeBucketAt,ite_eq_right e,tagged,g]

theorem lengths {α : Type} (xs : List α) (pm i : Nat) :
    (select pm true i xs).length + (select pm false i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have := ih (i+1)
    cases e : pm.testBit i <;> simp [select,e] <;> omega

theorem tagged_length {α : Type} (xs : List α) (ds : List Nat) (v : Nat)
    (len : xs.length = ds.length) : (tagged v xs ds).length = ds.count v := by
  induction xs generalizing ds with
  | nil => have h : ds = [] := List.eq_nil_of_length_eq_zero len.symm; simp [h,tagged]
  | cons a xs ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      simp only [tagged,List.count_cons,beq_iff_eq]
      split <;> simp only [List.length_cons,ih _ (by simpa using len),Nat.add_zero]

theorem selected_sublist {α : Type} (pm : Nat) (t : Bool) (i : Nat) (xs : List α) :
    (select pm t i xs).Sublist xs := by
  induction xs generalizing i with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [select]
    split
    · exact List.Sublist.cons_cons x (ih _)
    · exact List.Sublist.cons x (ih _)

def positionMask (n m r : Nat) := Cns.mask (cnsUnrankDesc n m r) % 2^64

def layer (v n m r : Nat) (rem : List Nat) :=
  mergeBucketAt v 0 n (cnsUnrankDesc n m r).reverse rem

structure Stage (v n m pm : Nat) (ds rem : List Nat) : Prop where
  len : ds.length = n
  count : ds.count v = m
  minimum : ∀ d ∈ ds, v ≤ d
  bits : Bits pm 0 v ds
  next : (unmergeBucketAt v 0 ds).2 = rem

theorem digit_bound {n : Nat} {ps : List Nat} (h : StrictDesc n ps) (i : Nat) (hi : i ∈ ps) :
    i < n := by
  induction h with
  | nil => cases hi
  | cons a _ ih =>
    rcases List.mem_cons.mp hi with rfl|mem
    · exact a
    · exact Nat.lt_trans (ih mem) a

theorem stage (v n m r : Nat) (rem : List Nat) (hn : n ≤ 64) (hr : r < choose n m)
    (hl : m + rem.length = n) (hs : ∀ d ∈ rem, v < d) :
    Stage v n m (positionMask n m r) (layer v n m r rem) rem := by
  obtain ⟨desc,len,_⟩ := cnsUnrankDesc_spec m n r hr
  have p := mergeBucketAt_props v n 0 (cnsUnrankDesc n m r).reverse rem
    (strictDesc_reverse desc)
    (by intro i h; rw [Nat.zero_add]; exact digit_bound desc i (List.mem_reverse.mp h))
    (by simpa only [List.length_reverse,len]) hs
  rcases p with ⟨length,_,values,count,back⟩
  refine ⟨length,?_,fun d h => (values d h).1,?_,?_⟩
  · rw [layer,count,List.length_reverse,len]
  · intro i _ h
    rw [layer,length] at h
    rw [layer,back,positionMask,Nat.testBit_mod_two_pow,decide_eq_true (show i < 64 by omega),
      Bool.true_and,List.mem_reverse,Cns.mask_ok]
  · rw [layer,back]

theorem Stage.cut {α : Type} {v n m pm : Nat} {ds rem : List Nat}
    (s : Stage v n m pm ds rem) (xs : List α) (len : xs.length = n) :
    select pm true 0 xs = tagged v xs ds ∧
    (select pm true 0 xs).length = m ∧ (select pm false 0 xs).length = n-m ∧
    ∀ w, w ≠ v → tagged w (select pm false 0 xs) rem = tagged w xs ds := by
  have l := len.trans s.len.symm
  have g := selected xs ds v pm 0 s.bits l
  have a := lengths xs pm 0
  have t : (select pm true 0 xs).length = m := by rw [g,tagged_length xs ds v l,s.count]
  refine ⟨g,t,by omega,?_⟩
  intro w h
  rw [← s.next]
  exact omitted xs ds v pm 0 w s.bits l h

theorem tagged_all {α : Type} (v : Nat) (xs : List α) :
    tagged v xs (List.replicate xs.length v) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.length_cons,List.replicate_succ,tagged,ite_eq_left rfl,ih]

def rank0 (d : Nat) := d % 2^57
def pm0 (d : Nat) := positionMask 64 23 (rank0 d)
def rank1 (d : Nat) := d / 2^57 % 2^35
def pm1 (d : Nat) := positionMask 41 14 (rank1 d)
def rank2 (d : Nat) := d / 2^92 % 2^24
def pm2 (d : Nat) := positionMask 27 12 (rank2 d)
def rank3 (d : Nat) := d / 2^116 % 2^12
def pm3 (d : Nat) := positionMask 15 9 (rank3 d)

def ds4 := List.replicate 6 4
def ds3 (d : Nat) := layer 3 15 9 (rank3 d) ds4
def ds2 (d : Nat) := layer 2 27 12 (rank2 d) (ds3 d)
def ds1 (d : Nat) := layer 1 41 14 (rank1 d) (ds2 d)
def ds0 (d : Nat) := layer 0 64 23 (rank0 d) (ds1 d)

theorem all_digits (d : Nat) : ds0 d = wotsMtUnrank d := rfl

theorem stage3 (d : Nat) : Stage 3 15 9 (pm3 d) (ds3 d) ds4 := by
  apply stage _ _ _ _ _ (by decide)
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) s1_slice_capacities.2.2.2.1
  · decide
  · intro a h
    simp [ds4] at h; omega

theorem stage2 (d : Nat) : Stage 2 27 12 (pm2 d) (ds2 d) (ds3 d) := by
  apply stage _ _ _ _ _ (by decide)
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) s1_slice_capacities.2.2.1
  · rw [(stage3 d).len]
  · intro a h
    exact (stage3 d).minimum a h

theorem stage1 (d : Nat) : Stage 1 41 14 (pm1 d) (ds1 d) (ds2 d) := by
  apply stage _ _ _ _ _ (by decide)
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) s1_slice_capacities.2.1
  · rw [(stage2 d).len]
  · intro a h
    exact (stage2 d).minimum a h

theorem stage0 (d : Nat) : Stage 0 64 23 (pm0 d) (ds0 d) (ds1 d) := by
  apply stage _ _ _ _ _ (by decide)
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) s1_slice_capacities.1
  · rw [(stage1 d).len]
  · intro a h
    exact (stage1 d).minimum a h

variable {α : Type}

def yes (pm : Nat) (xs : List α) := select pm true 0 xs
def no (pm : Nat) (xs : List α) := select pm false 0 xs

def order (m1 m2 m3 : Nat) (x1 : List α) : List α :=
  let x2 := no m1 x1
  let x3 := no m2 x2
  no m3 x3 ++ yes m3 x3 ++ yes m2 x2 ++ yes m1 x1

def byValue (xs : List α) (ds : List Nat) :=
  tagged 4 xs ds ++ tagged 3 xs ds ++ tagged 2 xs ds ++ tagged 1 xs ds

structure Fits (m1 m2 m3 : Nat) (x1 : List α) : Prop where
  start : x1.length = 41
  first : (yes m1 x1).length = 14
  second : (yes m2 (no m1 x1)).length = 12
  third : (yes m3 (no m2 (no m1 x1))).length = 9

theorem Fits.rest {m1 m2 m3 : Nat} {x1 : List α} (f : Fits m1 m2 m3 x1) :
    (no m1 x1).length = 27 ∧ (no m2 (no m1 x1)).length = 15 ∧
    (no m3 (no m2 (no m1 x1))).length = 6 := by
  have both (m : Nat) (xs : List α) : (yes m xs).length + (no m xs).length = xs.length :=
    lengths _ _ _
  have := both m1 x1
  have := both m2 (no m1 x1)
  have := both m3 (no m2 (no m1 x1))
  rcases f with ⟨_,_,_,_⟩
  omega

/-- Stable partition on a shrinking array gives the full list of active
    chains in decreasing order of digit, stable within each group. -/
theorem order_ok (xs : List α) (d : Nat) (len : xs.length = 64) :
    (no (pm0 d) xs).length = 41 ∧
    Fits (pm1 d) (pm2 d) (pm3 d) (no (pm0 d) xs) ∧
    order (pm1 d) (pm2 d) (pm3 d) (no (pm0 d) xs) = byValue xs (wotsMtUnrank d) := by
  obtain ⟨_,_,l0,t0⟩ := (stage0 d).cut xs len
  obtain ⟨s1,a1,l1,t1⟩ := (stage1 d).cut _ l0
  obtain ⟨s2,a2,l2,t2⟩ := (stage2 d).cut _ l1
  obtain ⟨s3,a3,l3,t3⟩ := (stage3 d).cut _ l2
  refine ⟨l0,⟨l0,a1,a2,a3⟩,?_⟩
  have e := tagged_all 4 (select (pm3 d) false 0
    (select (pm2 d) false 0 (select (pm1 d) false 0 (select (pm0 d) false 0 xs))))
  rw [l3] at e
  change tagged 4 _ ds4 = _ at e
  dsimp only [order,yes,no,byValue]
  rw [← all_digits,s1,s2,s3,← e,t3 4 (by decide),t2 4 (by decide),t1 4 (by decide),
    t0 4 (by decide),t2 3 (by decide),t1 3 (by decide),t0 3 (by decide),
    t1 2 (by decide),t0 2 (by decide),t0 1 (by decide)]

end Blincs.Buckets
#print axioms Blincs.Buckets.all_digits
#print axioms Blincs.Buckets.stage0
#print axioms Blincs.Buckets.stage1
#print axioms Blincs.Buckets.stage2
#print axioms Blincs.Buckets.stage3
#print axioms Blincs.Buckets.Fits.rest
#print axioms Blincs.Buckets.order_ok
#print axioms Blincs.Buckets.selected_sublist
#print axioms Blincs.Buckets.digit_bound
#print axioms Blincs.Buckets.stage
#print axioms Blincs.Buckets.Stage.cut
#print axioms Blincs.Buckets.tagged_all
#print axioms Blincs.Buckets.mem_ge
#print axioms Blincs.Buckets.peel
#print axioms Blincs.Buckets.selected
#print axioms Blincs.Buckets.omitted
#print axioms Blincs.Buckets.lengths
#print axioms Blincs.Buckets.tagged_length
