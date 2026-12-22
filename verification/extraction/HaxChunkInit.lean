import RustChunk
import HaxCaptureRead
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


abbrev Counters16 := Std.Array U64 16#usize

/-- One of the four 256-byte chunks at a WOTS layer. -/
structure WotsChunk where
  a : WotsAt
  p : Seed
  msg : Node
  j : Fin 4

def WotsChunk.base (u : WotsChunk) := u.j.val*16
def WotsChunk.chain (u : WotsChunk) (i : Fin 16) : Fin 64 :=
  ⟨u.base+i.val,by unfold WotsChunk.base;omega⟩
def WotsChunk.ctr (u : WotsChunk) (s : Nat) (i : Fin 16) :=
  un64 (u.a.addr (u.chain i).val s)
def WotsChunk.cut (u : WotsChunk) (i : Fin 16) := cutPointOf suite u.msg (u.chain i)
def WotsChunk.lanes (u : WotsChunk) (s n : Nat) :=
  ((List.finRange 16).take n).filter (fun i => decide (u.cut i ≤ s))

theorem lanes_len (u : WotsChunk) (s n : Nat) : (u.lanes s n).length ≤ n := by
  unfold WotsChunk.lanes
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take];omega)

theorem lanes_more (u : WotsChunk) (s : Nat) (i : Fin 16) :
    u.lanes s (i.val+1) = if u.cut i ≤ s then u.lanes s i.val ++ [i] else u.lanes s i.val := by
  have h : i.val < (List.finRange 16).length := by simp
  unfold WotsChunk.lanes
  rw [List.take_succ_eq_append_getElem h,List.filter_append,List.getElem_finRange]
  split <;> simp [*]

theorem lanes_mem (u : WotsChunk) (s : Nat) (i : Fin 16) :
    i ∈ u.lanes s 16 ↔ u.cut i ≤ s := by
  have l : (List.finRange 16).length = 16 := List.length_finRange
  unfold WotsChunk.lanes
  rw [List.take_of_length_le (Nat.le_of_eq l)]
  simp

theorem nodes_at (g : Roots) (i : Fin 16) : g.val[i.val]? = some (nodes16 g i) :=
  List.getElem?_eq_getElem (by rw [g.property];exact i.isLt)

theorem write_cell {X : Type} {n : Usize} (a : Std.Array X n) (i : Usize) (x : X)
    (h : i.val < n.val) :
    ∃ b, Array.update a i x = ok b ∧ b.val = a.val.set i.val x := by
  have hl : i.val < a.val.length := by rw [a.property]; exact h
  simp only [Array.update,Array.getElem?_Usize_eq,List.getElem?_eq_getElem hl]
  refine ⟨_,rfl,?_⟩
  erw [Array.from_val]

theorem read_cell {X : Type} {n : Usize} (a : Std.Array X n) (i : Usize) (x : X)
    (h : a.val[i.val]? = some x) : Array.index_usize a i = ok x := by
  simp only [Array.index_usize,Array.getElem?_Usize_eq,h]

/-- Exact contents of the three populated prefixes, with unused slots unrestricted. -/
def Gathered (u : WotsChunk) (s : Nat) (g : Roots) (lanes : List (Fin 16))
    (x : Roots) (t : Counters16) (idx : ShortBlock) :=
  ∀ (k : Nat) (i : Fin 16), lanes[k]? = some i →
    x.val[k]? = some (nodes16 g i) ∧ t.val[k]? = some (u.ctr s i) ∧
      idx.val[k]? = some (un8 i.val)

end Blincs.Direct
#print axioms Blincs.Direct.lanes_len
#print axioms Blincs.Direct.lanes_more
#print axioms Blincs.Direct.lanes_mem
#print axioms Blincs.Direct.nodes_at
#print axioms Blincs.Direct.write_cell
#print axioms Blincs.Direct.read_cell
