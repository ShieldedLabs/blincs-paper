import HaxMasks
import BlincsBuckets
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

abbrev Buf (n : Usize) := Std.Array U8 n
def Stored {n : Usize} (a : Buf n) (xs : List U8) : Prop :=
  a.val.take xs.length = xs

theorem empty_stored {n : Usize} (a : Buf n) : Stored a [] := by simp [Stored]

theorem update_at {n : Usize} (a : Buf n) (i : Usize) (x : U8) (h : i.val < n.val) :
    ∃ b, Array.update a i x = ok b ∧ b.val = a.val.set i.val x := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp only [Array.update,Array.getElem?_Usize_eq,List.getElem?_eq_getElem hl]
  refine ⟨_,rfl,?_⟩
  erw [Array.from_val]

theorem fetch_at {n : Usize} (a : Buf n) (i : Usize) (x : U8)
    (h : a.val[i.val]? = some x) : Array.index_usize a i = ok x := by
  simp only [Array.index_usize,Array.getElem?_Usize_eq,h]

theorem append_stored {n : Usize} (a b : Buf n) (xs : List U8) (x : U8)
    (h : Stored a xs) (lt : xs.length < n.val) (e : b.val = a.val.set xs.length x) :
    Stored b xs ∧ Stored b (xs ++ [x]) := by
  have l : xs.length < (a.val.set xs.length x).length := by
    rw [List.length_set,a.property];exact lt
  unfold Stored at *
  rw [e,List.length_append,List.length_cons,List.length_nil,
    List.take_succ_eq_append_getElem l,List.getElem_set_self,List.take_set_of_le (Nat.le_refl _),h]
  exact ⟨rfl,rfl⟩

theorem write_prefix {n : Usize} (a : Buf n) (xs : List U8) (x : U8)
    (h : Stored a xs) (lt : xs.length < n.val) :
    ∃ b, Array.update a (us xs.length) x = ok b ∧ Stored b xs ∧ Stored b (xs ++ [x]) := by
  have v : (us xs.length).val = xs.length := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt (Nat.le_of_lt n.bv.isLt))
  obtain ⟨b,hb,he⟩ := update_at a (us xs.length) x (by omega)
  rw [v] at he
  exact ⟨b,hb,append_stored a b xs x h lt he⟩

theorem new_buf (n : Usize) (a : U8) :
    core.array.repeat n core.U8.Insts.CoreCloneClone a = ok (Array.repeat n a) := by
  have h := core.array.repeat_spec n core.U8.Insts.CoreCloneClone
    (fun y => triple_iff_exists_ok.mpr ⟨y,rfl,rfl⟩) a
  obtain ⟨v,hv,rfl⟩ := triple_iff_exists_ok.mp h
  exact hv

theorem n8 (i : Usize) (h : i.val < 256) :
    core.U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i =
      ok (core.result.Result.Ok (un8 i.val)) := by
  have v0 : (UScalar.cast .Usize core.num.U8.MIN).val = 0 := by
    rw [UScalar.cast_val_eq];rfl
  have v1 : (UScalar.cast .Usize core.num.U8.MAX).val = 255 := by
    rw [UScalar.cast_val_eq];exact Nat.mod_eq_of_lt (small (by decide))
  simp only [core.U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,lift,bind_ok]
  split
  · rename_i hh
    change (UScalar.cast .Usize core.num.U8.MAX).val < i.val at hh
    omega
  · split
    · rename_i hh
      change i.val < (UScalar.cast .Usize core.num.U8.MIN).val at hh
      omega
    · rw [checked_cast]

end Blincs.Direct
#print axioms Blincs.Direct.empty_stored
#print axioms Blincs.Direct.update_at
#print axioms Blincs.Direct.fetch_at
#print axioms Blincs.Direct.append_stored
#print axioms Blincs.Direct.write_prefix
#print axioms Blincs.Direct.new_buf
#print axioms Blincs.Direct.n8
