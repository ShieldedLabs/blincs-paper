import HaxQuadCounter
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open BlincsViews SlincsV2Prob Sample SlincsV2S1 blake3_servil_core throughput

def quadLane (p : Seed) (j : Nat) (x : Fin 16 → ShortBlock) (i : Fin 4) : ShortBlock :=
  first16 ((keyed p).block (group4 x i).val (laneCtr j i.val))

def firstGroup (p : Seed) (j : Nat) (x : Fin 16 → ShortBlock) : List ShortBlock :=
  [quadLane p j x 0,quadLane p j x 1,quadLane p j x 2,quadLane p j x 3]

theorem lane_correct (p : Seed) (j : Nat) (x : Fin 16 → ShortBlock) (i : Fin 4)
    (hj : j < 2^30) :
    nodeOf (quadLane p j x i) = suite.forsQuad p j 0 i.val
      (nodeOf (x ⟨4*i.val,by omega⟩)) (nodeOf (x ⟨4*i.val+1,by omega⟩))
      (nodeOf (x ⟨4*i.val+2,by omega⟩)) (nodeOf (x ⟨4*i.val+3,by omega⟩)) := by
  have eq : (laneCtr j i.val).val = tForsQuad j 0 i.val :=
    num_val _ _ (quad_bound _ _ _ hj (by decide) i.isLt)
  rw [quadLane,keyed]
  dsimp only
  rw [first_half,eq,group4,block4,Array.make_val,native_append,native_append,native_append]
  rfl

theorem arr_val {α : Type} {n : Usize} (a : Std.Array α n) : a.to_slice.val = a.val := by
  rw [Array.to_slice,Slice.from_val]

abbrev Intermediate := Std.Array ShortBlock 4#usize

theorem batch_calls (p : Seed) (j : Nat) (x : Fin 16 → ShortBlock)
    (b : Slice Chunk) (w : Intermediate)
    (v : b.val = [group4 x 0,group4 x 1,group4 x 2,group4 x 3]) :
    ∃ s, (keyed p).compress_many_at_trunc16 b (foldCtrs j).to_slice w.to_slice = ok s ∧
      s.val = firstGroup p j x := by
  have count : b.val.length = w.to_slice.val.length := by rw [v,arr_val,w.property];simp
  have ctr : (foldCtrs j).to_slice.val.length = w.to_slice.val.length := by
    rw [arr_val,arr_val,w.property,(foldCtrs j).property]
  have width : (64#usize).val = 16 ∨ (64#usize).val = 32 ∨ (64#usize).val = 64 :=
    Or.inr (Or.inr rfl)
  rw [TreeHasher.compress_many_at_trunc16,ite_eq_left ⟨width,count,ctr⟩,
    v,arr_val,foldCtrs,Array.make_val]
  exact checked_ok (firstGroup p j x) (by simp [firstGroup])

theorem batch_flat (p : Seed) (j : Nat) (x : Fin 16 → ShortBlock) (w : Intermediate)
    (s : Slice ShortBlock) (v : s.val = firstGroup p j x) :
    ∃ blk : Slice U8, core.slice.SliceArray.as_flattened (w.from_slice s).to_slice = ok blk ∧
      blk.val = wire16 (firstGroup p j x) := by
  have l : s.val.length = (4#usize).val := by rw [v];rfl
  rw [core.slice.SliceArray.as_flattened,arr_val,Array.from_slice_val _ _ l,v]
  exact checked_ok _ (by change (wire16 _).length ≤ _;rw [wire16_len];simp [firstGroup])

end Blincs.Direct
#print axioms Blincs.Direct.lane_correct
#print axioms Blincs.Direct.arr_val
#print axioms Blincs.Direct.batch_calls
#print axioms Blincs.Direct.batch_flat
