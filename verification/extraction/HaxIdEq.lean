import HaxEquality
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open blake3_servil_core

abbrev IdBlock := Buf 48#usize

noncomputable def viewFrom {n : Usize} (a : Buf n) (lo : Usize) :=
  core.Array.Insts.CoreOpsIndexIndex.index
    (core.Slice.Insts.CoreOpsIndexIndex
      (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8))
    a ⟨lo⟩

theorem view_from {n : Usize} (a : Buf n) (lo : Usize) (h : lo.val ≤ n.val) :
    ∃ s, viewFrom a lo = ok s ∧ s.val = a.val.drop lo.val := by
  have l : lo ≤ a.to_slice.len := h.trans (le_of_eq (slice_len a).symm)
  have g : lo.val ≤ a.to_slice.len.val ∧ a.to_slice.len.val ≤ a.to_slice.length := ⟨l,le_rfl⟩
  simp only [viewFrom,core.Array.Insts.CoreOpsIndexIndex.index,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length,ite_eq_left l,rust_primitives.slice.slice_slice,
    Slice.subslice,ite_eq_left g,bind_ok,core.option.Option.Some]
  refine ⟨_,rfl,?_⟩
  have u : a.to_slice.len.val = n.val := slice_len a
  erw [Slice.from_val,slice_val,List.slice,u,List.take_of_length_le
    (by rw [List.length_drop,a.property])]

theorem split_bytes (a b : List U8) :
    (decide (a.take 32 = b.take 32) && decide (a.drop 32 = b.drop 32)) = decide (a = b) := by
  have eq : (a.take 32 = b.take 32 ∧ a.drop 32 = b.drop 32) ↔ a = b := by
    constructor
    · rintro ⟨h,t⟩
      calc a = a.take 32 ++ a.drop 32 := (List.take_append_drop _ _).symm
           _ = b.take 32 ++ b.drop 32 := by rw [h,t]
           _ = b := List.take_append_drop _ _
    · rintro rfl;exact ⟨rfl,rfl⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using eq

theorem ct_eq_48_correct (a b : IdBlock) :
    ct_eq_48 a b = ok (decide (a.val = b.val)) := by
  obtain ⟨af,haf,vaf⟩ := view_to a 32#usize (by simp)
  obtain ⟨bf,hbf,vbf⟩ := view_to b 32#usize (by simp)
  obtain ⟨at',hat,vat⟩ := view_from a 32#usize (by simp)
  obtain ⟨bt,hbt,vbt⟩ := view_from b 32#usize (by simp)
  let f : Input := Array.repeat 32#usize 0#u8
  let t : ShortBlock := Array.repeat 16#usize 0#u8
  have laf : af.val.length = (32#usize).val := by rw [vaf,List.length_take,a.property];simp
  have lbf : bf.val.length = (32#usize).val := by rw [vbf,List.length_take,b.property];simp
  have lat : at'.val.length = (16#usize).val := by rw [vat,List.length_drop,a.property];simp
  have lbt : bt.val.length = (16#usize).val := by rw [vbt,List.length_drop,b.property];simp
  unfold viewTo at haf hbf
  unfold viewFrom at hat hbt
  simp only [ct_eq_48,new_buf,core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,
    Array.to_slice_mut,Aeneas.Std.uncurry,bind_ok,haf,hbf,hat,hbt,
    Hash.from_bytes,Hash.Insts.CoreCmpPartialEqArrayU832.eq,ct_eq_16_correct]
  erw [copy_ok f.to_slice af (by rw [slice_val,f.property,laf]),bind_ok,
    copy_ok f.to_slice bf (by rw [slice_val,f.property,lbf]),bind_ok,
    copy_ok t.to_slice at' (by rw [slice_val,t.property,lat]),bind_ok,
    copy_ok t.to_slice bt (by rw [slice_val,t.property,lbt]),bind_ok]
  erw [Array.from_slice_val _ _ laf,Array.from_slice_val _ _ lbf,
       Array.from_slice_val _ _ lat,Array.from_slice_val _ _ lbt,vaf,vbf,vat,vbt]
  exact congrArg RustM.ok (split_bytes a.val b.val)

end Blincs.Direct
#print axioms Blincs.Direct.view_from
#print axioms Blincs.Direct.split_bytes
#print axioms Blincs.Direct.ct_eq_48_correct
