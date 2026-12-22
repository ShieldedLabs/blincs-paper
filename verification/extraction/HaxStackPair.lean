import HaxStackIter
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes

theorem export_n : blincs_verify.__internal.N = 16#usize := by
  rw [blincs_verify.__internal.N,blincs_verify.N]

theorem engine_compress_at_n_correct (p : Seed) (x : Slice U8) (t : U64) (h : x.val.length ≤ 64) :
    HashEngine.compress_at_n (engineFor p) x t =
      ok (BlincsViews.first16 (inputOf (short p (nativeBytes x.val) t.val))) := by
  have e : HashEngine.compress_at_n (engineFor p) x t =
      blincs_verify.compress_at_n (keyed p) x t := by
    simp only [HashEngine.compress_at_n,export_n,bind_ok,blincs_verify.compress_at_n,
      blincs_verify.N,HashEngine.compress_at,engineFor,blake3_servil_core.throughput.TreeHasher.compress_at,
      ite_eq_left h,blake3_servil_core.Hash.as_bytes]
  rw [e,compress_ok _ _ _ h];rfl

theorem prefix_mut {n : Usize} (a : Buf n) (hi : Usize) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)) a ⟨hi⟩ =
    viewMut a 0#usize hi := by
  simp only [viewMut,core.Array.Insts.CoreOpsIndexIndexMut.index_mut,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,bind_ok,
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut]

theorem suffix_mut {n : Usize} (a : Buf n) (lo : Usize) :
    core.Array.Insts.CoreOpsIndexIndexMut.index_mut
      (core.Slice.Insts.CoreOpsIndexIndexMut
        (core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8)) a ⟨lo⟩ =
    viewMut a lo n := by
  have h : a.to_slice.len = n := UScalar.eq_of_val_eq (slice_len a)
  simp only [viewMut,core.Array.Insts.CoreOpsIndexIndexMut.index_mut,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,bind_ok,
    core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_length,h]

def joinBlocks (x y : ShortBlock) : Input :=
  Array.make 32#usize (x.val ++ y.val) (by rw [List.length_append,x.property,y.property];rfl)

theorem pair_views (a : Input) (x y : ShortBlock) :
    ∃ s f t g, viewMut a 0#usize 16#usize = ok (s,f) ∧
      core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s x.to_slice = ok x.to_slice ∧
      viewMut (f x.to_slice) 16#usize 32#usize = ok (t,g) ∧
      core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy t y.to_slice = ok y.to_slice ∧
      g y.to_slice = joinBlocks x y := by
  obtain ⟨s,f,ef,l,w⟩ := segment a 0#usize 16#usize [] x.val rfl
    (by rw [x.property];simp) (by simp) (empty_stored _)
  have old : Stored (f x.to_slice) x.val := by simpa using w x.to_slice (slice_val _)
  obtain ⟨t,g,eg,m,z⟩ := segment (f x.to_slice) 16#usize 32#usize x.val y.val x.property
    (by rw [x.property,y.property];simp) (by simp) old
  refine ⟨s,f,t,g,ef,copy_ok _ _ (by rw [l,slice_val]),eg,copy_ok _ _ (by rw [m,slice_val]),?_⟩
  apply Aeneas.Std.Array.ext
  rw [joinBlocks,Array.make_val]
  exact (z y.to_slice (slice_val _)).complete (by rw [List.length_append,x.property,y.property];simp)

def mergeBlocks (p : Seed) (x y : ShortBlock) (t : U64) :=
  BlincsViews.first16 (inputOf (short p (nativeBytes (x.val ++ y.val)) t.val))

theorem engine_parent (p : Seed) (x y : ShortBlock) (t : U64) :
    HashEngine.compress_at_n (engineFor p) (joinBlocks x y).to_slice t =
      ok (mergeBlocks p x y t) := by
  rw [engine_compress_at_n_correct _ _ _ (by rw [slice_val,(joinBlocks x y).property];simp),
      slice_val,joinBlocks,Array.make_val]
  rfl

theorem merge_bytes (p : Seed) (x y : ShortBlock) (t : U64) :
    nodeOf (mergeBlocks p x y t) =
      (halves (short p ((nodeOf x).val ++ (nodeOf y).val) t.val)).1 := by
  rw [mergeBlocks,first_half,native_append];rfl

end Blincs.Direct
#print axioms Blincs.Direct.export_n
#print axioms Blincs.Direct.engine_compress_at_n_correct
#print axioms Blincs.Direct.prefix_mut
#print axioms Blincs.Direct.suffix_mut
#print axioms Blincs.Direct.pair_views
#print axioms Blincs.Direct.engine_parent
#print axioms Blincs.Direct.merge_bytes
