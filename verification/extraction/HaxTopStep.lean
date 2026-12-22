import HaxTopLayer
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
variable {U M : Type}
open Capped

def observe (res : Except (E × S) S) (k : S → RustM (Verdict E M)) : RustM (Verdict E M) :=
  match res with
  | .error (e,_) => ok (core.result.Result.Err (.Reader e))
  | .ok u => k u

def verdict (E M : Type) (b : Bool) : Verdict E M :=
  if b then core.result.Result.Ok () else core.result.Result.Err .InvalidImprint

theorem final_match (a b : Node) :
    ct_eq_16 (shortOf a) (shortOf b) = ok (decide (a = b)) := by
  have eq : (shortOf a).val = (shortOf b).val ↔ a = b := by
    refine ⟨fun h => ?_,by rintro rfl;rfl⟩
    have z := congrArg nodeOf (Aeneas.Std.Array.ext _ _ h)
    rw [short_value,short_value] at z
    exact z
  simp only [ct_eq_16_correct,eq]

theorem final_layer (M : Type) (f : InputReader S E) (p : Seed) (c : LayerTable)
    (r m : Node) (s : S) (it : SharedIt Usize) (h : unvisited it = []) :
    lastLayers M f (keyed p) c.trees c.leaves (shortOf r) 0 it (shortOf m) s =
      ok (verdict E M (decide (m = r))) := by
  obtain ⟨t,nt⟩ := shared_done it h
  rw [lastLayers]
  simp only [nt,bind_ok,Aeneas.Std.uncurry,final_match,verdict]
  split <;> rfl

theorem next_layer (M : Type) (f : InputReader S E) (p : Seed) (c : LayerTable)
    (sig : Imprint) (wf : sig.wellFormed) (r m : Node) (n : Nat)
    (it t : SharedIt Usize) (i : Fin 3) (height : Usize) (hh : height.val = htHeight i)
    (idx : it.count.val = i.val)
    (nt : sharedNext Usize it = ok (some (it.count,height),t))
    (s : S) (res : Except (E × S) S) (read : Requests f s (layerReads sig i) res) :
    lastLayers M f (keyed p) c.trees c.leaves (shortOf r) (n+1) it (shortOf m) s =
      observe res fun u => lastLayers M f (keyed p) c.trees c.leaves (shortOf r)
        n t (shortOf (verifyHtLayer suite p c.j.val i m sig)) u := by
  obtain ⟨a,b⟩ := layer_read c i it.count idx
  rw [lastLayers]
  simp only [nt,bind_ok,Aeneas.Std.uncurry,n8 it.count (by omega),idx,
    core.result.Result.expect,a,b]
  rcases request_split read with ⟨u,w,z⟩|⟨e,u,bad,rfl⟩
  · have x := wots_request M f p c sig i m s _ w
    have y := path_request M f p c sig wf i m height hh u res z
    cases res with
    | ok dst =>
      simp only [x,streamOutcome,bind_ok,Aeneas.Std.uncurry,proceed_ok,y,observe]
    | error q =>
      rcases q with ⟨e,dst⟩
      simp only [x,streamOutcome,bind_ok,Aeneas.Std.uncurry,proceed_ok,y,proceed_err,observe]
  · simp only [wots_request M f p c sig i m s _ bad,streamOutcome,bind_ok,
      Aeneas.Std.uncurry,proceed_err,observe]

end Blincs.Direct
#print axioms Blincs.Direct.final_match
#print axioms Blincs.Direct.final_layer
#print axioms Blincs.Direct.next_layer
