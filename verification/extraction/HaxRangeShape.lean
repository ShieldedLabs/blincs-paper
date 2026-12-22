import HaxRangePack
import RustCoreRange
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput

theorem checked_fits {α : Type} (xs : List α) (h : xs.length ≤ Usize.max) :
    ∃ s, checked xs = ok s ∧ s.val = xs := by
  rw [checked,dite_eq_left h]
  exact ⟨_,rfl,Slice.from_val ..⟩

theorem flat_mut (x : Slice ShortBlock) (bound : x.val.length * 16 ≤ Usize.max) :
    ∃ s, core.slice.SliceArray.as_flattened_mut x = ok (s,restoreNodes x) ∧
      s.val = wire16 x.val := by
  obtain ⟨s,e,v⟩ := checked_fits (wire16 x.val) (by rw [wire16_len];exact bound)
  refine ⟨s,?_,v⟩
  unfold wire16 at e
  simp only [core.slice.SliceArray.as_flattened_mut,core.slice.SliceArray.as_flattened,e,bind_ok]

theorem chunk_mut (s : Slice U8) (n : Nat) (len : s.val.length = n*32) :
    ∃ (pairs : Slice Input) (rem : Slice U8),
      core.slice.Slice.as_chunks_mut 32#usize s = ok ((pairs,rem),restoreBytes s) ∧
      pairs.val.length = n ∧ rem.val = [] ∧ core.slice.Slice.is_empty rem = ok true := by
  have h : 0 < (32#usize).val := by simp
  have l : (chunks 32#usize s h).length = n := by rw [chunks,List.length_ofFn,len];simp
  obtain ⟨b,e,d⟩ := checked_fits (chunks 32#usize s h) (by rw [l];have := s.property;omega)
  obtain ⟨rem,z,u⟩ := checked_ok ([] : List U8) (by simp)
  refine ⟨b,rem,?_,by rw [d,l],u,?_⟩
  · have dr : s.val.drop (s.val.length/(32#usize).val*(32#usize).val) = [] :=
      List.drop_of_length_le (by rw [len];simp)
    simp only [core.slice.Slice.as_chunks_mut,core.slice.Slice.as_chunks,dite_eq_left h,dr,e,z,bind_ok]
  · have emp : rem.len = 0#usize := UScalar.eq_of_val_eq (by
      change rem.val.length = 0
      rw [u];rfl)
    simp only [core.slice.Slice.is_empty,core.slice.Slice.len,rust_primitives.slice.slice_length,
      bind_ok,emp,decide_true]

theorem write_pairs (x : Slice ShortBlock) (s : Slice U8) (pairs : Slice Input) (rem : Slice U8)
    (bytes : s.val.length = pairs.val.length*32)
    (nodes : x.val.length = pairs.val.length*2) (tail : rem.val = []) :
    (restoreNodes x (restoreBytes s (pairs,rem))).val = expandPairs pairs.val := by
  have h : 0 < (16#usize).val := by simp
  have step : (restoreBytes s (pairs,rem)).val = wire16 (expandPairs pairs.val) := by
    have eql : (wire32 pairs.val).length = s.val.length := by
      rw [wire32_len,bytes]
    rw [expand_wire]
    unfold wire32 at *
    simp only [restoreBytes,dite_eq_left eql,Slice.from_val,tail,List.append_nil]
  have all := chunks16_get _ _ step h
  have l : (chunks 16#usize (restoreBytes s (pairs,rem)) h).length = x.val.length := by
    rw [all,expand_len,nodes]
  rw [restoreNodes,dite_eq_left h,dite_eq_left l,Slice.from_val,all]

theorem new_core_correct (k : Input) (d : CompactDispatch) :
    HashEngine.new_core k d = ok (engineFor (bytesOf k)) := by
  simp only [HashEngine.new_core,TreeHasher.new,bind_ok,TreeHasher.on_this_core,engineFor]

theorem fill_modes (sk : SecretKey) (t : U64) (out : Slice ShortBlock) :
    sk.fill_dual_prf_core t out = sk.fill_dual_prf t out := by
  simp only [SecretKey.fill_dual_prf_core,SecretKey.fill_dual_prf,new_core_correct,new_correct,
    core.slice.Slice.len,rust_primitives.slice.slice_length,bind_ok,
    ← apply_ite RustM.ok]

end Blincs.Direct
#print axioms Blincs.Direct.checked_fits
#print axioms Blincs.Direct.flat_mut
#print axioms Blincs.Direct.chunk_mut
#print axioms Blincs.Direct.write_pairs
#print axioms Blincs.Direct.new_core_correct
#print axioms Blincs.Direct.fill_modes
