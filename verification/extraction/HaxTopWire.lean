import HaxTopRun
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

theorem wots_wire (sig : Imprint) (i : Fin 3) :
    (wotsReads sig i).flatten = (concatFinBytes (sig.wotsSig i)).map rustByte := by
  obtain ⟨c,_,_⟩ := make_table 0#u32 (by decide)
  rw [← layer_payload c sig.rand sig i (sig.forsSk 0),frame_join,
    WotsFrame.wire,wire16,List.flatMap_def,List.map_ofFn,concatFinBytes,List.map_flatten,List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply,treeFrame,layerBlocks,shortOf,Array.make_val]

theorem path_wire (sig : Imprint) (i : Fin 3) :
    (nodeReads (layerProof sig i)).flatten =
      ((sig.htAuth i).map Subtype.val).flatten.map rustByte := by
  simp only [nodeReads,layerProof,List.map_flatten,List.map_map,Function.comp_def,shortOf,Array.make_val]

theorem fors_wire (sig : Imprint) (wf : sig.wellFormed) :
    (forsReads sig).flatten = (forsEncoding sig).map rustByte := by
  rw [← frame_fors_reads sig.rand sig.rand sig wf]
  exact paper_fors_wire ..

/-- The requests, in order, cover exactly the paper serialization. -/
theorem signature_wire (sig : Imprint) (wf : sig.wellFormed) :
    (signatureReads sig).flatten = (concreteEncSig sig).map rustByte := by
  rw [signatureReads,List.flatten_cons,List.flatten_append,fors_wire sig wf]
  simp only [treeReads,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    layerReads,List.flatten_append,wots_wire,path_wire,inputOf,Array.make_val,
    concreteEncSig,List.map_append,List.append_assoc]
  rfl

theorem wots_schedule (sig : Imprint) (i : Fin 3) :
    (wotsReads sig i).map List.length = List.replicate 4 256 := by
  have lens : ∀ j : Fin 4,
      (wire16 (List.ofFn fun k : Fin 16 => layerBlocks sig i (frameIx j k))).length = 256 := by
    intro j;rw [wire16_len,List.length_ofFn]
  rw [wotsReads,List.map_ofFn]
  simp only [Function.comp_def,lens]
  rfl

theorem layer_schedule (sig : Imprint) (wf : sig.wellFormed) (i : Fin 3) :
    (layerReads sig i).map List.length =
      List.replicate 4 256 ++ List.replicate (htHeight i) 16 := by
  rw [layerReads,List.map_append,wots_schedule,nodeReads,node_lengths,layerProof,List.length_map,wf.2]

theorem signature_schedule (sig : Imprint) (wf : sig.wellFormed) :
    (signatureReads sig).map List.length = Stream.schedule := by
  rw [signatureReads,List.map_cons,(inputOf sig.rand).property,List.map_append,
    ← frame_fors_reads sig.rand sig.rand sig wf,fors_schedule]
  simp only [treeReads,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,
    layer_schedule sig wf,Stream.schedule,List.append_assoc]
  rfl

theorem signature_read_count (sig : Imprint) (wf : sig.wellFormed) :
    (signatureReads sig).length = 235 ∧ (signatureReads sig).flatten.length = 6656 := by
  have h := Stream.schedule_size
  rw [← signature_schedule sig wf,List.length_map,← List.length_flatten] at h
  exact h

end Blincs.Direct
#print axioms Blincs.Direct.wots_wire
#print axioms Blincs.Direct.path_wire
#print axioms Blincs.Direct.fors_wire
#print axioms Blincs.Direct.signature_wire
#print axioms Blincs.Direct.wots_schedule
#print axioms Blincs.Direct.layer_schedule
#print axioms Blincs.Direct.signature_schedule
#print axioms Blincs.Direct.signature_read_count
