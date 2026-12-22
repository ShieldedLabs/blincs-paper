import HaxTopStep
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

def stageHeight : Fin 3 → Usize
  | ⟨0,_⟩ => H_L0
  | ⟨1,_⟩ => H_L1
  | ⟨2,_⟩ => H_L2

theorem stage_height (i : Fin 3) : (stageHeight i).val = htHeight i := by
  rcases i with ⟨i,h⟩
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl <;> simp [stageHeight,H_L0,H_L1,H_L2,htHeight]

def upperRoot (p : Seed) (j : Nat) (sig : Imprint) (m : Node) (stages : List (Fin 3)) :=
  stages.foldl (fun v i => verifyHtLayer suite p j i v sig) m

theorem layers_loop (M : Type) (f : InputReader S E) (p : Seed) (c : LayerTable)
    (sig : Imprint) (wf : sig.wellFormed) (r m : Node) (it : SharedIt Usize)
    (stages : List (Fin 3)) (h : unvisited it = stages.map stageHeight)
    (order : stages.map Fin.val = List.range' it.count.val stages.length)
    (s : S) (res : Except (E × S) S)
    (read : Requests f s (stages.flatMap (layerReads sig)) res) :
    lastLayers M f (keyed p) c.trees c.leaves (shortOf r) stages.length it (shortOf m) s =
      observe res fun _ => ok (verdict E M (decide (upperRoot p c.j.val sig m stages = r))) := by
  induction stages generalizing m it s with
  | nil =>
    cases read
    exact final_layer M f p c r m s it h
  | cons i stages ih =>
    rw [List.length_cons,List.map_cons,List.range'_succ,List.cons.injEq] at order
    have idx := order.1.symm
    obtain ⟨t,nt,more,next⟩ := shared_more it (stageHeight i) (stages.map stageHeight) h (by omega)
    rw [List.flatMap_cons] at read
    rw [List.length_cons]
    rcases request_split read with ⟨u,first,rest⟩|⟨e,u,bad,rfl⟩
    · rw [next_layer M f p c sig wf r m stages.length it t i _ (stage_height i) idx nt s _ first]
      exact ih _ t more (by rw [next];exact order.2) u rest
    · rw [next_layer M f p c sig wf r m stages.length it t i _ (stage_height i) idx nt s _ bad]
      rfl

def treeReads (sig : Imprint) := [0,1,2].flatMap (layerReads sig)

theorem run_layers (M : Type) (f : InputReader S E) (p : Seed) (c : LayerTable)
    (sig : Imprint) (wf : sig.wellFormed) (r m : Node)
    (s : S) (res : Except (E × S) S) (read : Requests f s (treeReads sig) res) :
    beginLayers M f (keyed p) c.trees c.leaves (shortOf r) (shortOf m) s =
      observe res fun _ => ok (verdict E M (decide (upperRoot p c.j.val sig m [0,1,2] = r))) := by
  let a := Array.make 3#usize [H_L0,H_L1,H_L2] (by rfl)
  let it := sharedIt a.to_slice
  have start : unvisited it = [0,1,2].map stageHeight := by
    change a.to_slice.val = _
    rw [arr_val]
    unfold a
    rw [Array.make_val]
    rfl
  have good := layers_loop M f p c sig wf r m it [0,1,2] start (by rfl) s res read
  simp only [beginLayers,core.array.Array.as_slice,rust_primitives.slice.array_as_slice,bind_ok,
    core.slice.Slice.iter,rust_primitives.sequence.seq_from_slice,
    core.iter.traits.iterator.Iterator.enumerate.default,core.iter.adapters.enumerate.Enumerate.new]
  erw [bind_ok,bind_ok]
  exact good

end Blincs.Direct
#print axioms Blincs.Direct.stage_height
#print axioms Blincs.Direct.layers_loop
#print axioms Blincs.Direct.run_layers
