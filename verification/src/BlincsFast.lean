import SlincsV2Wire

/- A table computed by Pascal's recurrence in polynomial time, and proofs
   permitting its use in the native signer and verifier. -/
namespace Blincs.Fast
open SlincsV2S1 SlincsV2EndToEnd SlincsV2Prob Sample Capped

def next (r : Array Nat) : Array Nat :=
  (Array.range 65).map fun j => if j = 0 then 1 else r[j-1]?.getD 0 + r[j]?.getD 0

def row : Nat → Array Nat
  | 0 => #[1]
  | n+1 => next (row n)

theorem row_ok (n j : Nat) (h : j < 65) : (row n)[j]?.getD 0 = choose n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [Array.getElem?_eq_none (by simp [row])]
      rfl
  | succ n ih =>
    rw [row, next, Array.getElem?_eq_getElem (by simpa using h), Array.getElem_map,Array.getElem_range]
    cases j with
    | zero => rfl
    | succ j =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Option.getD_some, choose]
      rw [ih j (by omega), ih (j+1) h]

def table := (Array.range 65).map row

def binom (n k : Nat) : Nat :=
  if n < 65 ∧ k < 65 then (table[n]?.getD #[])[k]?.getD 0 else choose n k

theorem binom_ok (n k : Nat) : binom n k = choose n k := by
  unfold binom
  split
  · rename_i h
    unfold table
    rw [Array.getElem?_eq_getElem (i := n) (by simpa using h.1), Array.getElem_map, Array.getElem_range]
    exact row_ok n k h.2
  · rfl

def find : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | x + 1, m, r => if binom (x+1) m ≤ r then x+1 else find x m r

theorem find_ok (x m r : Nat) : find x m r = cnsFindDigit x m r := by
  induction x with
  | zero => rfl
  | succ x ih => simp only [find,cnsFindDigit,binom_ok,ih]

def unrank : Nat → Nat → Nat → List Nat
  | _, 0, _ => []
  | 0, _ + 1, _ => []
  | top + 1, j + 1, r =>
    let d := find top (j+1) r
    d :: unrank d j (r - binom d (j+1))

theorem unrank_ok (n k r : Nat) : unrank n k r = cnsUnrankDesc n k r := by
  induction k generalizing n r with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [unrank,cnsUnrankDesc,find_ok,binom_ok,ih]

def digits (b : Node) : List Nat :=
  let d := bytes16ToNat b
  let p3 := (unrank 15 9 ((d / 2^116) % 2^12)).reverse
  let p2 := (unrank 27 12 ((d / 2^92) % 2^24)).reverse
  let p1 := (unrank 41 14 ((d / 2^57) % 2^35)).reverse
  let p0 := (unrank 64 23 (d % 2^57)).reverse
  let v3 := mergeBucketAt 3 0 15 p3 (List.replicate 6 4)
  let v2 := mergeBucketAt 2 0 27 p2 v3
  let v1 := mergeBucketAt 1 0 41 p1 v2
  mergeBucketAt 0 0 64 p0 v1

theorem digits_ok : digits = wotsMtBytes := by
  funext b
  simp only [digits, unrank_ok]
  rfl

def replace (s : Prim Msg) (f : Node → List Nat) (e : f = s.wotsVerSteps) : Prim Msg :=
  {s with wotsVerSteps := f
          wotsVer_len := by rw [e]; exact s.wotsVer_len
          wotsVer_lt := by subst f; exact s.wotsVer_lt
          wotsVer_sum := by rw [e]; exact s.wotsVer_sum
          wotsVer_inj := by rw [e]; exact s.wotsVer_inj}

theorem replace_ok (s : Prim Msg) (f : Node → List Nat) (e : f = s.wotsVerSteps) :
    replace s f e = s := by subst f; rfl
end Blincs.Fast
#print axioms Blincs.Fast.row_ok
#print axioms Blincs.Fast.binom_ok
#print axioms Blincs.Fast.find_ok
#print axioms Blincs.Fast.unrank_ok
#print axioms Blincs.Fast.digits_ok
#print axioms Blincs.Fast.replace_ok
