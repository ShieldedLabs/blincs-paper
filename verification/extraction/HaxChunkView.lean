import HaxChunkScan
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


noncomputable def front {X : Type} {n : Usize} (a : Std.Array X n) (hi : Usize) :=
  core.Array.Insts.CoreOpsIndexIndex.index
    (core.Slice.Insts.CoreOpsIndexIndex
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice X))
    a ⟨hi⟩

theorem view_len {X : Type} {n : Usize} (a : Std.Array X n) : a.to_slice.length = n.val := by
  change a.to_slice.val.length = _
  rw [arr_val,a.property]

theorem front_ok {X : Type} {n : Usize} (a : Std.Array X n) (hi : Usize) (h : hi.val ≤ n.val) :
    ∃ s, front a hi = ok s ∧ s.val = a.val.take hi.val := by
  have l : hi ≤ a.to_slice.len := h.trans (le_of_eq (view_len a).symm)
  have g : (0#usize).val ≤ hi.val ∧ hi.val ≤ a.to_slice.length := ⟨Nat.zero_le _,by rw [view_len];exact h⟩
  simp only [front,core.Array.Insts.CoreOpsIndexIndex.index,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,core.Slice.Insts.CoreOpsIndexIndex.index,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get,
    rust_primitives.slice.slice_length,ite_eq_left l,rust_primitives.slice.slice_slice,
    Slice.subslice,ite_eq_left g,bind_ok,core.option.Option.Some]
  refine ⟨_,rfl,?_⟩
  erw [Slice.from_val,arr_val,List.slice,show (0#usize).val = 0 by rfl,List.drop_zero,Nat.sub_zero]

noncomputable def frontMut (a : Roots) (hi : Usize) :=
  core.Array.Insts.CoreOpsIndexIndexMut.index_mut
    (core.Slice.Insts.CoreOpsIndexIndexMut
      (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice ShortBlock)) a ⟨hi⟩

theorem front_mut (a : Roots) (hi : Usize) (h : hi.val ≤ 16) :
    ∃ s back, frontMut a hi = ok (s,back) ∧ s.val.length = hi.val ∧
      ∀ r : Slice ShortBlock, r.val.length = hi.val → (back r).val.take hi.val = r.val := by
  have g : (0#usize).val ≤ hi.val ∧ hi.val ≤ a.to_slice.length :=
    ⟨Nat.zero_le _,by rw [view_len];exact h⟩
  simp only [frontMut,core.Array.Insts.CoreOpsIndexIndexMut.index_mut,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,bind_ok,
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_slice_mut,Slice.subslice,ite_eq_left g]
  refine ⟨_,_,rfl,?_,?_⟩
  · erw [Slice.from_val,arr_val,List.slice,List.length_take,List.length_drop,a.property]
    change min (hi.val-0) (16-0) = _;omega
  · intro r l
    erw [Array.from_slice_val _ _ (by rw [Slice.from_val,List.length_setSlice!,arr_val,a.property]),
      Slice.from_val,arr_val]
    change (a.val.setSlice! 0 r.val).take hi.val = _
    have le : r.val.length ≤ a.val.length - 0 := by rw [l,a.property];exact h
    rw [List.setSlice!,min_eq_left le,List.take_length,List.take_zero,List.nil_append,← l,
      List.take_left]

end Blincs.Direct
#print axioms Blincs.Direct.view_len
#print axioms Blincs.Direct.front_ok
#print axioms Blincs.Direct.front_mut
