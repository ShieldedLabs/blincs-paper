import HaxLayerResult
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

theorem read_piece (w : WotsFrame) (f : InputReader S E) (j : Fin 4) (g : Roots)
    (s s' : S) (h : Supplies f s (w.payload j) s') :
    ∃ flat a, core.slice.SliceArray.as_flattened_mut g.to_slice = ok (flat,restoreNodes g.to_slice) ∧
      f.call_mut s flat = ok (core.result.Result.Ok (),s',a) ∧
      g.from_slice (restoreNodes g.to_slice a) = w.group j := by
  obtain ⟨flat,c,b⟩ := flat_mut g.to_slice (by rw [arr_val,g.property];have := space;simp;omega)
  have eq : flat.val.length = (w.payload j).length := by
    rw [b,wire16_len,arr_val,g.property,frame_size];rfl
  obtain ⟨a,e,q⟩ := h flat eq
  exact ⟨flat,a,c,e,frame_restore _ _ _ q⟩

theorem layer_step (M : Type) (f : InputReader S E) (w : WotsFrame) (v : Dig)
    (hv : v.val.map UScalar.val = wotsMtBytes (nodeOf w.digest)) (m : Intermediate)
    (it next : NodesIt) (b : NodesIt → NodesIt) (nb : NodesBack) (x0 : ShortBlock)
    (j : Fin 4) (hi : it.count.val = j.val)
    (nt : BlincsNodes.next it = ok (core.option.Option.Some (it.count,x0),next,nb))
    (s s' : S) (h : Supplies f s (w.payload j) s') (g x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots) (c : Ctr4) :
    ∃ r y a b' q d, stream_wots_layer_loop.body M f m.from_slice (fun y => y) (fun y => y.iter)
        (keyed w.p) w.a.l w.a.t w.a.b v it b s g x t idx o c =
      ok (cont (next,storeNode b nb it.count (w.middle j),s',r,y,a,b',q,d)) := by
  obtain ⟨flat,z,cf,rd,back⟩ := read_piece w f j g s s' h
  obtain ⟨r,y,a,b',q,d,call⟩ := layer_chunk w v hv j it.count hi x t idx o c
  refine ⟨r,y,a,b',q,d,?_⟩
  simp only [stream_wots_layer_loop.body,nt,bind_ok,Aeneas.Std.uncurry,core.option.Option.Some,
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,
    cf,rd,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,back,call]
  rfl

theorem layer_stop (M : Type) (f : InputReader S E) (w : WotsFrame) (v : Dig) (m : Intermediate)
    (it : NodesIt) (b : NodesIt → NodesIt) (s : S)
    (fin : pending it = []) (stored : pending (b it) = List.ofFn w.middle)
    (g x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots) (c : Ctr4) :
    stream_wots_layer_loop.body M f m.from_slice (fun y => y) (fun y => y.iter)
        (keyed w.p) w.a.l w.a.t w.a.b v it b s g x t idx o c = ok (done (core.result.Result.Ok (shortOf w.key),s)) := by
  obtain ⟨flat,e,ctr,cp⟩ := layer_last_call w m (b it).iter stored
  simp only [stream_wots_layer_loop.body,nodes_done it fin,bind_ok,Aeneas.Std.uncurry,
    core.option.Option.None,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,e,ctr,cp]

end Blincs.Direct
#print axioms Blincs.Direct.read_piece
#print axioms Blincs.Direct.layer_step
#print axioms Blincs.Direct.layer_stop
