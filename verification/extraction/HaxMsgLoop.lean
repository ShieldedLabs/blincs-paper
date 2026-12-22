import HaxMsgChunks
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
open blake3_servil_core.incremental


theorem hasher_nil (a : Hasher) : a.add [] = a := by
  simp [Hasher.add]

theorem hasher_append (a : Hasher) (x y : List U8) :
    (a.add x).add y = a.add (x++y) := by simp [Hasher.add]

/-- Both hash histories gain exactly the same slice. The final shorter
    chunk and the empty slice are covered by the same induction. -/
theorem recheck_loop (it : ChunkIter) (step : 0 < it.cs.val) (a b : Hasher) :
    Sink.push_loop it a b = ok (a.add it.elements.val,b.add it.elements.val) := by
  by_cases zero : it.elements.val.length = 0
  · have finish := chunks_stop it zero
    have empty := List.eq_nil_of_length_eq_zero zero
    unfold Sink.push_loop
    rw [loop.eq_def]
    simp only [Aeneas.Std.uncurry,Sink.push_loop.body,finish,empty,hasher_nil,bind_ok]
  · obtain ⟨x,t,nt,ht,eq,dec,_⟩ := chunks_more it step (by omega)
    have recstep := recheck_loop t ht (a.add x.val) (b.add x.val)
    rw [hasher_append,hasher_append,eq] at recstep
    have body : Sink.push_loop.body it a b = ok (cont (t,a.add x.val,b.add x.val)) := by
      simp only [Sink.push_loop.body,nt,bind_ok,Aeneas.Std.uncurry,Hasher.update,id]
    unfold Sink.push_loop
    rw [loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [body,bind_ok]
    exact recstep
termination_by it.elements.val.length

theorem recheck_chunks (s : Slice U8) :
    core.slice.Slice.chunks s RECHECK_CHUNK_LIMIT = ok ⟨RECHECK_CHUNK_LIMIT,s⟩ := by
  have h : RECHECK_CHUNK_LIMIT ≠ 0#usize := by
    rw [RECHECK_CHUNK_LIMIT]
    exact UScalar.ne_of_val_ne (by simp)
  simp only [core.slice.Slice.chunks,h,ite_false,bind_ok,core.slice.iter.Chunks.new]

theorem recheck_bytes (s : Slice U8) (a b : Hasher) :
    Sink.push_loop ⟨RECHECK_CHUNK_LIMIT,s⟩ a b =
      ok (a.add s.val,b.add s.val) := by
  exact recheck_loop _ (by rw [RECHECK_CHUNK_LIMIT];simp) a b

end Blincs.Direct
#print axioms Blincs.Direct.hasher_nil
#print axioms Blincs.Direct.hasher_append
#print axioms Blincs.Direct.recheck_loop
#print axioms Blincs.Direct.recheck_chunks
#print axioms Blincs.Direct.recheck_bytes
