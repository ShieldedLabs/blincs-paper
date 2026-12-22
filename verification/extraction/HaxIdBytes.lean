import HaxKeyEngine
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 200000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params

theorem from_bytes_correct (x : IdBlock) :
    SignetId.from_bytes x = ok ⟨x⟩ := by
  simp only [SignetId.from_bytes,ensure_init_correct,bind_ok]

theorem as_bytes_correct (id : SignetId) :
    id.as_bytes = ok id.bytes := by rfl

theorem p_correct (id : SignetId) :
    ∃ p, id.p = ok p ∧ p.val = id.bytes.val.take 32 := by
  obtain ⟨s,e,v⟩ := view_to id.bytes 32#usize (by simp)
  have l : s.val.length = (32#usize).val := by rw [v,List.length_take,id.bytes.property];simp
  refine ⟨Array.make _ _ l,?_,by rw [Array.make_val,v];rfl⟩
  unfold viewTo at e
  simp only [SignetId.p,export_len,bind_ok,e,
    core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from,
    l,↓reduceDIte,core.result.Result.unwrap]

theorem root_correct (id : SignetId) :
    ∃ r, id.root = ok r ∧ r.val = id.bytes.val.drop 32 := by
  obtain ⟨s,e,v⟩ := view_from id.bytes 32#usize (by simp)
  have l : s.val.length = (16#usize).val := by rw [v,List.length_drop,id.bytes.property];simp
  refine ⟨Array.make _ _ l,?_,by rw [Array.make_val,v];rfl⟩
  unfold viewFrom at e
  simp only [SignetId.root,export_len,bind_ok,e,
    core.SharedAArray.Insts.CoreConvertTryFromSharedASliceTryFromSliceError.try_from,
    l,↓reduceDIte,core.result.Result.unwrap]

theorem id_decode (x : IdBlock) :
    ∃ id p r, SignetId.from_bytes x = ok id ∧ id.as_bytes = ok x ∧
      id.p = ok p ∧ id.root = ok r ∧
      concreteDecVK (nativeBytes x.val) = some (bytesOf p,nodeOf r) := by
  obtain ⟨p,ep,vp⟩ := p_correct ⟨x⟩
  obtain ⟨r,er,vr⟩ := root_correct ⟨x⟩
  refine ⟨_,_,_,from_bytes_correct x,as_bytes_correct _,ep,er,?_⟩
  rw [← concrete_vk_rt (bytesOf p,nodeOf r)]
  congr 1
  change nativeBytes x.val = nativeBytes p.val ++ nativeBytes r.val
  rw [vp,vr,← native_append,List.take_append_drop]

noncomputable def joinId (p : Input) (r : ShortBlock) (a : IdBlock) : RustM SignetId := do
  let (s,f) ← viewMut a 0#usize 32#usize
  let u ← core.array.Array.as_slice p
  let y ← core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy s u
  let b := f y
  let (t,g) ← viewMut b 32#usize b.to_slice.len
  let v ← core.array.Array.as_slice r
  let z ← core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy t v
  ok ⟨g z⟩

theorem from_parts_correct (p : Input) (r : ShortBlock) :
    ∃ id, SignetId.from_parts p r = ok id ∧
      nativeBytes id.bytes.val = concreteEncVK (bytesOf p,nodeOf r) := by
  let a := Array.repeat 48#usize 0#u8
  have e : SignetId.from_parts p r = joinId p r a := by
    simp only [SignetId.from_parts,ensure_init_correct,new_buf,bind_ok,export_len,joinId,a,
      viewMut,core.Array.Insts.CoreOpsIndexIndexMut.index_mut,core.array.Array.as_mut_slice,
      rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,
      core.Slice.Insts.CoreOpsIndexIndexMut.index_mut,
      core.ops.range.RangeUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
      core.ops.range.RangeToUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
      core.ops.range.RangeFromUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.get_unchecked_mut,
      rust_primitives.slice.slice_length]
  obtain ⟨s,f,ef,l,w⟩ := segment a 0#usize 32#usize [] p.val rfl
    (by rw [p.property];simp) (by simp) (empty_stored _)
  let b := f p.to_slice
  have old : Stored b p.val := by simpa using w p.to_slice (slice_val _)
  have len : b.to_slice.len.val = (48#usize).val := slice_len b
  obtain ⟨t,g,eg,m,z⟩ := segment b 32#usize b.to_slice.len p.val r.val p.property
    (by rw [p.property,r.property,len];simp) (le_of_eq len) old
  have full := (z r.to_slice (slice_val _)).complete
    (by rw [List.length_append,p.property,r.property];simp)
  refine ⟨⟨g r.to_slice⟩,?_,?_⟩
  · simp only [e,joinId,ef,bind_ok,Aeneas.Std.uncurry,core.array.Array.as_slice,
      rust_primitives.slice.array_as_slice,copy_ok s p.to_slice (by rw [l,slice_val])]
    erw [eg,bind_ok]
    change (do
        let z ← core.slice.Slice.copy_from_slice core.U8.Insts.CoreMarkerCopy t r.to_slice
        ok (SignetId.mk (g z))) = ok (SignetId.mk (g r.to_slice))
    erw [copy_ok t r.to_slice (by rw [m,slice_val]),bind_ok]
  · change nativeBytes (g r.to_slice).val = _
    rw [full,native_append];rfl

theorem key_id (k : Key) :
    ∃ id, SignetId.from_parts (inputOf k.publicSeed) (shortOf (Cache.top k)) = ok id ∧
      nativeBytes id.bytes.val = keyGen k := by
  obtain ⟨id,e,v⟩ := from_parts_correct (inputOf k.publicSeed) (shortOf (Cache.top k))
  exact ⟨id,e,by rw [v,input_value,short_value];rfl⟩

end Blincs.Direct
#print axioms Blincs.Direct.from_bytes_correct
#print axioms Blincs.Direct.as_bytes_correct
#print axioms Blincs.Direct.p_correct
#print axioms Blincs.Direct.root_correct
#print axioms Blincs.Direct.id_decode
#print axioms Blincs.Direct.from_parts_correct
#print axioms Blincs.Direct.key_id
