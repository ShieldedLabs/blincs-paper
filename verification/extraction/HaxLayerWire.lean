import HaxRequests
import HaxChunk
import RustStreamLayer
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

structure WotsFrame where
  a : WotsAt
  p : Seed
  digest : ShortBlock
  blocks : Fin 64 → ShortBlock

def frameIx (j : Fin 4) (i : Fin 16) : Fin 64 := ⟨16*j.val+i.val,by omega⟩
def WotsFrame.part (w : WotsFrame) (j : Fin 4) : WotsChunk := ⟨w.a,w.p,nodeOf w.digest,j⟩
def WotsFrame.group (w : WotsFrame) (j : Fin 4) : Roots :=
  Array.make 16#usize (List.ofFn fun i => w.blocks (frameIx j i))
    (by rw [List.length_ofFn];rfl)
def WotsFrame.payload (w : WotsFrame) (j : Fin 4) := wire16 (w.group j).val
def WotsFrame.frames (w : WotsFrame) := List.ofFn w.payload
def WotsFrame.wire (w : WotsFrame) := wire16 (List.ofFn w.blocks)

theorem frame_size (w : WotsFrame) (j : Fin 4) : (w.payload j).length = 256 := by
  rw [WotsFrame.payload,wire16_len,(w.group j).property];rfl

theorem layer_size_bytes (w : WotsFrame) : w.wire.length = 1024 := by
  rw [WotsFrame.wire,wire16_len,List.length_ofFn]

theorem split_frame (w : WotsFrame) :
    (List.ofFn fun j => (w.group j).val).flatten = List.ofFn w.blocks := by
  simp only [WotsFrame.group,Array.make_val]
  rfl

theorem frame_join (w : WotsFrame) : w.frames.flatten = w.wire := by
  rw [WotsFrame.wire,← split_frame,wire16,
    List.flatten_eq_flatMap (L := List.ofFn fun j => (w.group j).val),List.flatMap_assoc,
    List.flatMap_def,List.map_ofFn]
  rfl

theorem frame_slot (w : WotsFrame) (j : Fin 4) (i : Fin 16) :
    nodes16 (w.group j) i = w.blocks (frameIx j i) := by
  have eq := nodes_at (w.group j) i
  rw [WotsFrame.group,Array.make_val,List.getElem?_ofFn,dite_eq_left i.isLt,Option.some.injEq] at eq
  exact eq.symm

theorem frame_restore (g desired : Roots) (s : Slice U8) (h : s.val = wire16 desired.val) :
    g.from_slice (restoreNodes g.to_slice s) = desired := by
  have hp : 0 < (16#usize).val := by decide
  have eq := chunks16_get _ s h hp
  have l : (chunks 16#usize s hp).length = g.to_slice.val.length := by
    rw [eq,arr_val,g.property,desired.property]
  apply Aeneas.Std.Array.ext
  have ok : (restoreNodes g.to_slice s).val = desired.val := by
    rw [restoreNodes,dite_eq_left hp,dite_eq_left l,Slice.from_val,eq]
  rw [Array.from_slice_val _ _ (by rw [ok,desired.property]),ok]

end Blincs.Direct
#print axioms Blincs.Direct.frame_size
#print axioms Blincs.Direct.layer_size_bytes
#print axioms Blincs.Direct.split_frame
#print axioms Blincs.Direct.frame_join
#print axioms Blincs.Direct.frame_slot
#print axioms Blincs.Direct.frame_restore
