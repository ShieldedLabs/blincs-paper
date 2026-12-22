import HaxMutable
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets
open SlincsV2S1

theorem bits_lookup (pm i v : Nat) (ds : List Nat) (j d : Nat) (h : Bits pm i v ds)
    (e : ds[j]? = some d) : pm.testBit (i+j) = decide (d=v) := by
  induction ds generalizing i j with
  | nil => simp at e
  | cons x xs ih =>
    obtain ⟨a,b⟩ := peel h
    cases j with
    | zero =>
      have eq : x = d := Option.some.inj e
      rwa [Nat.add_zero,←eq]
    | succ j =>
      rw [show i+(j+1)=i+1+j by omega]
      exact ih _ _ b e

theorem tagged_lower (ds : List Nat) (v i j : Nat)
    (h : j ∈ tagged v (List.range' i ds.length) ds) : i ≤ j := by
  induction ds generalizing i with
  | nil => simp [tagged] at h
  | cons d ds ih =>
    rw [List.length_cons,List.range'_succ,tagged] at h
    by_cases e : d=v
    · rw [ite_eq_left e,List.mem_cons] at h
      rcases h with rfl|t
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (ih _ t)
    · rw [ite_eq_right e] at h
      exact Nat.le_trans (Nat.le_succ _) (ih _ h)

theorem tagged_lookup (ds : List Nat) (v i j d : Nat) (e : ds[j]? = some d) :
    i+j ∈ tagged v (List.range' i ds.length) ds ↔ d=v := by
  induction ds generalizing i j with
  | nil => simp at e
  | cons x xs ih =>
    rw [List.length_cons,List.range'_succ,tagged]
    cases j with
    | zero =>
      have eq : x = d := Option.some.inj e
      have ne : i ∉ tagged v (List.range' (i+1) xs.length) xs :=
        fun h => by have := tagged_lower _ _ _ _ h; omega
      rw [Nat.add_zero,eq]
      by_cases g : d=v <;> simp [g,ne]
    | succ j =>
      have same := ih (i+1) j e
      rw [show i+(j+1)=i+1+j by omega]
      by_cases hit : x=v
      · rw [ite_eq_left hit,List.mem_cons,or_iff_right (by omega),same]
      · rw [ite_eq_right hit,same]

theorem paint_length (v : U8) (xs ds : List U8) : (paint v xs ds).length = ds.length := by
  induction xs generalizing ds with
  | nil => rfl
  | cons x xs ih => rw [paint,ih,List.length_set]

theorem paint_get (v : U8) (xs ds : List U8) (j : Nat) (h : j < ds.length) :
    (paint v xs ds)[j]? = if j ∈ xs.map UScalar.val then some v else ds[j]? := by
  induction xs generalizing ds with
  | nil => simp [paint]
  | cons x xs ih =>
    rw [paint,ih _ (by rw [List.length_set];exact h),List.map_cons]
    by_cases hit : x.val = j
    · simp [hit,List.getElem?_set_self h]
    · simp [List.getElem?_set_ne hit,Ne.symm hit]

end Blincs.Direct
#print axioms Blincs.Direct.bits_lookup
#print axioms Blincs.Direct.tagged_lower
#print axioms Blincs.Direct.tagged_lookup
#print axioms Blincs.Direct.paint_length
#print axioms Blincs.Direct.paint_get
