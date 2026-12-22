import HaxMemory
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

noncomputable def viewTo {n : Usize} (a : Buf n) (hi : Usize) :=
  core.Array.Insts.CoreOpsIndexIndex.index
    (core.Slice.Insts.CoreOpsIndexIndex
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8))
    a ⟨hi⟩

noncomputable def viewMut {n : Usize} (a : Buf n) (lo hi : Usize) :=
  core.Array.Insts.CoreOpsIndexIndexMut.index_mut
    (core.Slice.Insts.CoreOpsIndexIndexMut
      (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8))
    a ⟨lo,hi⟩

theorem slice_val {n : Usize} (a : Buf n) : a.to_slice.val = a.val := by
  rw [Array.to_slice,Slice.from_val]

theorem slice_len {n : Usize} (a : Buf n) : a.to_slice.length = n.val := by
  change a.to_slice.val.length = _
  rw [slice_val,a.property]

theorem copy_ok (s r : Slice U8) (h : s.val.length = r.val.length) :
    core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s r = ok r := by
  obtain ⟨v,hv,rfl⟩ := triple_iff_exists_ok.mp (core.slice.Slice.U8.copy_from_slice_spec s r h)
  exact hv

theorem view_mut {n : Usize} (a : Buf n) (lo hi : Usize) (l : lo.val ≤ hi.val) (h : hi.val ≤ n.val) :
    ∃ s back, viewMut a lo hi = ok (s,back) ∧ s.val.length = hi.val-lo.val ∧
      ∀ r : Slice U8, (back r).val = a.val.setSlice! lo.val r.val := by
  have g : lo.val ≤ hi.val ∧ hi.val ≤ a.to_slice.length := ⟨l,by rw [slice_len];exact h⟩
  simp only [viewMut,core.Array.Insts.CoreOpsIndexIndexMut.index_mut,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,bind_ok,
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_slice_mut,Slice.subslice,ite_eq_left g]
  refine ⟨_,_,rfl,?_,?_⟩
  · erw [Slice.from_val,slice_val,List.slice,List.length_take,List.length_drop,a.property]
    omega
  · intro r
    erw [Array.from_slice_val _ _ (by rw [Slice.from_val,List.length_setSlice!,slice_val,a.property]),
      Slice.from_val,slice_val]

theorem view_to {n : Usize} (a : Buf n) (hi : Usize) (h : hi.val ≤ n.val) :
    ∃ s, viewTo a hi = ok s ∧ s.val = a.val.take hi.val := by
  have l : hi ≤ a.to_slice.len := h.trans (le_of_eq (slice_len a).symm)
  have g : (0#usize).val ≤ hi.val ∧ hi.val ≤ a.to_slice.length := ⟨Nat.zero_le _,by rw [slice_len];exact h⟩
  simp only [viewTo,core.Array.Insts.CoreOpsIndexIndex.index,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length,ite_eq_left l,rust_primitives.slice.slice_slice,
    Slice.subslice,ite_eq_left g,bind_ok,core.option.Option.Some]
  refine ⟨_,rfl,?_⟩
  erw [Slice.from_val,slice_val,List.slice,show (0#usize).val = 0 by rfl,List.drop_zero,Nat.sub_zero]

end Blincs.Direct
#print axioms Blincs.Direct.slice_val
#print axioms Blincs.Direct.slice_len
#print axioms Blincs.Direct.copy_ok
#print axioms Blincs.Direct.view_mut
#print axioms Blincs.Direct.view_to
