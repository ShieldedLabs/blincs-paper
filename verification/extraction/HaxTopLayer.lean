import HaxTopAddr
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

abbrev Imprint := Sig128 Node Seed
def layerBlocks (sig : Imprint) (i : Fin 3) (j : Fin 64) := shortOf (sig.wotsSig i j)
def layerProof (sig : Imprint) (i : Fin 3) := (sig.htAuth i).map shortOf
def wotsReads (sig : Imprint) (i : Fin 3) :=
  List.ofFn fun j : Fin 4 => wire16 (List.ofFn fun k : Fin 16 => layerBlocks sig i (frameIx j k))
def layerReads (sig : Imprint) (i : Fin 3) :=
  wotsReads sig i ++ nodeReads (layerProof sig i)
def treeFrame (c : LayerTable) (p : Seed) (sig : Imprint) (i : Fin 3) (m : Node) : WotsFrame :=
  ⟨c.addr i,p,shortOf m,layerBlocks sig i⟩

theorem layer_payload (c : LayerTable) (p : Seed) (sig : Imprint) (i : Fin 3) (m : Node) :
    (treeFrame c p sig i m).frames = wotsReads sig i := by
  unfold WotsFrame.frames wotsReads
  refine congrArg List.ofFn ?_
  funext j
  rw [WotsFrame.payload,WotsFrame.group,Array.make_val]
  rfl

theorem layer_key (c : LayerTable) (p : Seed) (sig : Imprint) (i : Fin 3) (m : Node) :
    (treeFrame c p sig i m).key =
      verifyWotsPk suite p i (htTree c.j.val i) (htLeaf c.j.val i) m (sig.wotsSig i) := by
  obtain ⟨l,t,b⟩ := layer_addr c i
  simp only [treeFrame,WotsFrame.key,l,t,b,short_value,Function.comp_def,layerBlocks]

theorem layer_root (c : LayerTable) (p : Seed) (sig : Imprint) (i : Fin 3) (m : Node) :
    merkleEval (suite.htNode p (c.addr i).l.val (c.addr i).t.val) 0 (c.addr i).b.val
      (nodeOf (shortOf (treeFrame c p sig i m).key)) ((layerProof sig i).map nodeOf) =
    verifyHtLayer suite p c.j.val i m sig := by
  obtain ⟨l,t,b⟩ := layer_addr c i
  have v : (c.addr i).l.val = i.val := congrArg Fin.val l
  rw [short_value,layer_key,v,t,b,verifyHtLayer]
  simp only [layerProof,List.map_map,Function.comp_def,short_value]
  erw [List.map_id]

theorem wots_request (M : Type) (f : InputReader S E) (p : Seed)
    (c : LayerTable) (sig : Imprint) (i : Fin 3) (m : Node)
    (s : S) (res : Except (E × S) S) (read : Requests f s (wotsReads sig i) res) :
    stream_wots_layer M f (keyed p) (un8 i.val) (c.addr i).t (c.addr i).b (shortOf m) s =
      ok (streamOutcome M (shortOf (treeFrame c p sig i m).key) res) :=
  stream_wots_layer_correct M f (treeFrame c p sig i m) s res (by rw [layer_payload];exact read)

theorem path_request (M : Type) (f : InputReader S E) (p : Seed)
    (c : LayerTable) (sig : Imprint) (wf : sig.wellFormed) (i : Fin 3) (m : Node)
    (height : Usize) (hh : height.val = htHeight i)
    (s : S) (res : Except (E × S) S) (read : Requests f s (nodeReads (layerProof sig i)) res) :
    stream_ht_path M f (keyed p) (un8 i.val) (c.addr i).t (c.addr i).b height
      (shortOf (treeFrame c p sig i m).key) s =
      ok (streamOutcome M (shortOf (verifyHtLayer suite p c.j.val i m sig)) res) := by
  have heightOk : height.val ≤ 14 := hh.trans_le (layer_height i)
  have z := requests_path M f p (c.addr i) height heightOk (shortOf (treeFrame c p sig i m).key)
    (layerProof sig i) (by rw [layerProof,List.length_map,wf.2,hh]) s res read
  dsimp only at z
  rw [layer_root] at z
  exact z

end Blincs.Direct
#print axioms Blincs.Direct.layer_payload
#print axioms Blincs.Direct.layer_key
#print axioms Blincs.Direct.layer_root
#print axioms Blincs.Direct.wots_request
#print axioms Blincs.Direct.path_request
