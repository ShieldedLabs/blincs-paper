import HaxChunkScatter
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


theorem chunk_stage (u : WotsChunk) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (base : Usize) (hb : base.val = u.base) (step : Nat) (hs : step < 4)
    (g x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots) :
    ∃ r y a b q, verify_wots_chunk16_loop0.body (keyed u.p) u.a.l u.a.t u.a.b v base
        (stepRange step) g x t idx o = ok (cont (stepRange (step+1),r,y,a,b,q)) ∧
      RestoredLanes u step g (u.lanes step 16) r := by
  have iv : (un8 step).val = step := num_val _ _ (show step < 256 by omega)
  have diff : 4#u8 - un8 step = ok (un8 (4-step)) := by
    rw [checked_sub _ _ (by rw [iv];exact hs.le),iv];rfl
  have hvv : (un8 (4-step)).val = 4-(un8 step).val := by
    rw [iv];exact num_val _ _ (show 4-step < 256 by omega)
  obtain ⟨y,a,b,m,e,hm,ga⟩ := gather_chunk u v hv base hb _ _ (by rw [iv];exact hs) hvv g x t idx
  rw [iv] at ga hm
  obtain ⟨r,q,call,res⟩ := chunk_batch u step g _ y a b o m ga hm (lanes_len _ _ _)
  have nt := step_more step hs
  unfold nextStep at nt
  refine ⟨r,y,a,b,q,?_,res⟩
  simp only [verify_wots_chunk16_loop0.body,nt,bind_ok,Aeneas.Std.uncurry,WOTS_STEPS,diff,
    core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
    core.slice.Slice.iter,rust_primitives.sequence.seq_from_slice,
    core.iter.traits.iterator.Iterator.enumerate.default,core.iter.adapters.enumerate.Enumerate.new]
  erw [bind_ok,bind_ok,e,bind_ok]
  simp only [Aeneas.Std.uncurry]
  have post := congrArg (fun z => Aeneas.Std.bind z (fun w =>
      ok (cont (stepRange (step+1),w.1,y,a,b,w.2) :
        ControlFlow _ (Roots × Roots × Counters16 × ShortBlock × Roots)))) call
  simp only [bind_ok] at post
  rw [← post]
  unfold chunkBatch
  split
  · simp only [hashFront,front,frontMut,Aeneas.Std.bind_assoc,bind_ok,Aeneas.Std.uncurry]
    rfl
  · erw [bind_ok]

end Blincs.Direct
#print axioms Blincs.Direct.chunk_stage
