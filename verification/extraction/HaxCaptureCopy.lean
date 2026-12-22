import HaxCaptureWire
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time
open ControlFlow

noncomputable def bytesMut (s : Slice U8) (lo hi : Usize) :=
  core.Slice.Insts.CoreOpsIndexIndexMut.index_mut
    (core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice U8) s ⟨lo,hi⟩

theorem bytes_mut_ok (a : Slice U8) (lo hi : Usize) (l : lo.val ≤ hi.val)
    (h : hi.val ≤ a.val.length) :
    ∃ s back, bytesMut a lo hi = ok (s,back) ∧ s.val.length = hi.val-lo.val ∧
      ∀ r : Slice U8, (back r).val = a.val.setSlice! lo.val r.val := by
  have g : lo.val ≤ hi.val ∧ hi.val ≤ a.length := ⟨l,h⟩
  simp only [bytesMut,core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
    core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
    rust_primitives.slice.slice_slice_mut,Slice.subslice,ite_eq_left g,bind_ok]
  refine ⟨_,_,rfl,?_,?_⟩
  · erw [Slice.from_val,List.slice,List.length_take,List.length_drop];omega
  · intro r;erw [Slice.from_val]

noncomputable def copy16 (a : Slice U8) (c : Usize) (x : ShortBlock) : RustM (Slice U8) := do
  let lo ← c * 16#usize
  let nxt ← c + 1#usize
  let hi ← nxt * 16#usize
  let (s,b) ← bytesMut a lo hi
  let r ← core.array.Array.as_slice x
  let v ← core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s r
  ok (b v)

theorem copy16_ok (a : Slice U8) (c : Usize) (x : ShortBlock)
    (hc : c.val < 2^27) (fit : (c.val+1)*16 ≤ a.val.length) :
    ∃ v, copy16 a c x = ok v ∧ v.val = a.val.setSlice! (c.val*16) x.val := by
  have h1 : c.val+(1#usize).val < 2^32 := by simp;omega
  have h2 : c.val*(16#usize).val < 2^32 := by simp;omega
  let nx := us (c.val+(1#usize).val)
  have e : nx.val = c.val+1 := usval _ h1
  have h3 : nx.val*(16#usize).val < 2^32 := by simp;omega
  have lo : (us (c.val*(16#usize).val)).val = c.val*16 := usval _ h2
  have hi : (us (nx.val*(16#usize).val)).val = (c.val+1)*16 := by rw [usval _ h3,e];rfl
  obtain ⟨s,b,k,len,back⟩ := bytes_mut_ok a (us (c.val*(16#usize).val))
    (us (nx.val*(16#usize).val)) (by omega) (by omega)
  have size : s.val.length = x.to_slice.val.length := by
    rw [len,lo,hi,slice_val,x.property];simp;omega
  refine ⟨b x.to_slice,?_,by rw [back,lo,slice_val]⟩
  simp only [copy16,times _ _ h2,bind_ok,plus _ _ h1]
  erw [times nx _ h3,bind_ok,k,bind_ok]
  simp only [Aeneas.Std.uncurry,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
    bind_ok,copy_ok s x.to_slice size]

end Blincs.Direct
#print axioms Blincs.Direct.bytes_mut_ok
#print axioms Blincs.Direct.copy16_ok
