import HaxLayerStep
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

def streamOutcome (M : Type) (out : ShortBlock) (z : Except (E × S) S) :
    core.result.Result ShortBlock (StreamVerifyError E M) × S :=
  match z with
  | .ok t => (core.result.Result.Ok out,t)
  | .error (e,t) => (core.result.Result.Err (StreamVerifyError.Reader e),t)

theorem layer_fault (M : Type) (f : InputReader S E) (w : WotsFrame) (v : Dig) (m : Intermediate)
    (it next : NodesIt) (b : NodesIt → NodesIt) (nb : NodesBack) (x0 : ShortBlock)
    (nt : BlincsNodes.next it = ok (core.option.Option.Some (it.count,x0),next,nb))
    (s s' : S) (e : E) (h : ReadFault f s 256 e s') (g x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots) (c : Ctr4) :
    stream_wots_layer_loop.body M f m.from_slice (fun y => y) (fun y => y.iter)
        (keyed w.p) w.a.l w.a.t w.a.b v it b s g x t idx o c =
      ok (done (core.result.Result.Err (StreamVerifyError.Reader e),s')) := by
  obtain ⟨flat,cf,bf⟩ := flat_mut g.to_slice (by rw [arr_val,g.property];have := space;simp;omega)
  obtain ⟨z,rd⟩ := h flat (by rw [bf,wire16_len,arr_val,g.property];rfl)
  simp only [stream_wots_layer_loop.body,nt,bind_ok,Aeneas.Std.uncurry,core.option.Option.Some,
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,cf,rd]
  simp only [core.result.Result.map_err,
    P.Insts.CoreOpsFunctionFnOnceTupleRStreamVerifyError.call_once,
    StreamVerifyError.Reader.constructor,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from,bind_ok]

theorem layer_drop {X : Type} (x : Fin 4 → X) (i : Fin 4) :
    (List.ofFn x).drop i.val = x i :: (List.ofFn x).drop (i.val+1) := by
  rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn];exact i.isLt),List.getElem_ofFn]

def Filled (w : WotsFrame) (it : NodesIt) (b : NodesIt → NodesIt) :=
  ∀ v, pending v = (List.ofFn w.middle).drop it.count.val →
    pending (b v) = List.ofFn w.middle

theorem layer_filled (w : WotsFrame) (it next : NodesIt) (b : NodesIt → NodesIt) (nb : NodesBack)
    (j : Fin 4) (hi : it.count.val = j.val) (n : next.count.val = it.count.val+1)
    (back : ∀ t v, (pending t).length + 1 ≤ 16 →
      pending (nb t (core.option.Option.Some (it.count,v))) = v :: pending t)
    (filled : Filled w it b) :
    Filled w next (storeNode b nb it.count (w.middle j)) := by
  intro v h
  have l : (pending v).length+1 ≤ 16 := by rw [h,List.length_drop,List.length_ofFn];omega
  apply filled
  rw [back v _ l,h,n,hi,layer_drop]

end Blincs.Direct
#print axioms Blincs.Direct.layer_fault
#print axioms Blincs.Direct.layer_drop
#print axioms Blincs.Direct.layer_filled
