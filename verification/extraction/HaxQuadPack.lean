import HaxQuadBlock
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open BlincsViews

theorem checked_ok {α : Type} (xs : List α) (h : xs.length ≤ 256) :
    ∃ s, checked xs = ok s ∧ s.val = xs := by
  have le : xs.length ≤ Usize.max := Nat.le_trans (by omega : xs.length ≤ 2^32-1) space
  rw [checked,dite_eq_left le]
  exact ⟨_,rfl,Slice.from_val ..⟩

theorem root_flat (roots : Roots) :
    ∃ s, core.slice.SliceArray.as_flattened roots.to_slice = ok s ∧
      s.val = wire16 (List.ofFn (nodes16 roots)) := by
  have h : roots.to_slice.val = roots.val := by rw [Array.to_slice,Slice.from_val]
  rw [core.slice.SliceArray.as_flattened,h,nodes_ok]
  apply checked_ok
  change (wire16 roots.val).length ≤ _
  rw [wire16_len,roots.property];simp

theorem split_root (s : Slice U8) (x : Fin 16 → ShortBlock)
    (v : s.val = wire16 (List.ofFn x)) :
    ∃ (b : Slice Chunk) (rem : Slice U8), core.slice.Slice.as_chunks 64#usize s = ok (b,rem) ∧
      b.val = [group4 x 0,group4 x 1,group4 x 2,group4 x 3] ∧
      core.slice.Slice.is_empty rem = ok true := by
  have h : 0 < (64#usize).val := by simp
  have l : s.val.length = 256 := by rw [v,wire16_len,List.length_ofFn]
  obtain ⟨b,e,d⟩ := checked_ok [group4 x 0,group4 x 1,group4 x 2,group4 x 3] (by simp)
  obtain ⟨rem,z,u⟩ := checked_ok ([] : List U8) (by simp)
  refine ⟨b,rem,?_,d,?_⟩
  · have dr : s.val.drop (s.val.length/(64#usize).val*(64#usize).val) = [] :=
      List.drop_of_length_le (by rw [l];exact le_rfl)
    simp only [core.slice.Slice.as_chunks,dite_eq_left h,chunks_four s x v h,dr,e,z,bind_ok]
  · have emp : rem.len = 0#usize := UScalar.eq_of_val_eq (by
      change rem.val.length = 0
      rw [u];rfl)
    simp only [core.slice.Slice.is_empty,core.slice.Slice.len,rust_primitives.slice.slice_length,
      bind_ok,emp,decide_true]

theorem repeat_nodes (n : Usize) (a : ShortBlock) :
    core.array.repeat n (core.Array.Insts.CoreCloneClone 16#usize core.U8.Insts.CoreCloneClone) a =
      ok (Array.repeat n a) := by
  have spec := core.array.repeat_spec n
    (core.Array.Insts.CoreCloneClone 16#usize core.U8.Insts.CoreCloneClone)
    (fun x => core.Array.Insts.CoreCloneClone.U8.clone_spec x) a
  obtain ⟨v,hv,rfl⟩ := triple_iff_exists_ok.mp spec
  exact hv

end Blincs.Direct
#print axioms Blincs.Direct.checked_ok
#print axioms Blincs.Direct.root_flat
#print axioms Blincs.Direct.split_root
#print axioms Blincs.Direct.repeat_nodes
