import HaxLayerLoop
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

theorem word_buf (n : Usize) (a : U64) :
    core.array.repeat n core.U64.Insts.CoreCloneClone a = ok (Array.repeat n a) := by
  have h := core.array.repeat_spec n core.U64.Insts.CoreCloneClone
    (fun y => triple_iff_exists_ok.mpr ⟨y,rfl,rfl⟩) a
  obtain ⟨v,hv,rfl⟩ := triple_iff_exists_ok.mp h
  exact hv

/-- Four successful 256-byte reads produce the paper WOTS key. If any read
    fails, the reader's error and updated state are returned immediately. -/
theorem stream_wots_layer_correct (M : Type) (f : InputReader S E) (w : WotsFrame)
    (s : S) (res : Except (E × S) S) (read : Requests f s w.frames res) :
    stream_wots_layer M f (keyed w.p) w.a.l w.a.t w.a.b w.digest s =
      ok (streamOutcome M (shortOf w.key) res) := by
  obtain ⟨v,unrank,hv⟩ := wots_mt_unrank_correct w.digest
  let m : Intermediate := Array.repeat 4#usize emptyNode
  let g : Roots := Array.repeat 16#usize emptyNode
  let t : Counters16 := Array.repeat 16#usize 0#u64
  let c : Ctr4 := Array.repeat 4#usize 0#u64
  let it : NodesIt := ⟨m.to_slice,0#usize⟩
  have data : pending it = m.val := arr_val _
  have len : it.count.val+m.val.length = 4 := by rw [m.property];rfl
  have start : Filled w it (fun e => e) := by
    intro a h
    change pending a = (List.ofFn w.middle).drop 0 at h
    rw [List.drop_zero] at h;exact h
  have ready : Requests f s (w.frames.drop it.count.val) res := by
    change Requests f s (w.frames.drop 0) res;rw [List.drop_zero];exact read
  have good := layer_loop M f w v hv m it (fun e => e) m.val data len start s res ready
    g g t emptyNode g c
  simp only [stream_wots_layer,unrank,new_buf,repeat_nodes,word_buf,bind_ok,
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,
    Aeneas.Std.uncurry,core.slice.Slice.iter_mut,rust_primitives.sequence.seq_from_slice_mut,
    BlincsNodes.enumerate,core.iter.adapters.enumerate.Enumerate.new]
  exact good

theorem layer_bytes (w : WotsFrame) (tail : List U8) :
    stream_wots_layer Unit streamReader (keyed w.p) w.a.l w.a.t w.a.b w.digest (w.wire ++ tail) =
      ok (core.result.Result.Ok (shortOf w.key),tail) := by
  have read := request_bytes w.frames tail
  rw [frame_join] at read
  exact stream_wots_layer_correct Unit streamReader w _ _ read

end Blincs.Direct
#print axioms Blincs.Direct.word_buf
#print axioms Blincs.Direct.stream_wots_layer_correct
#print axioms Blincs.Direct.layer_bytes
