import RustMessage
import HaxKeyEngine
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
open blake3_servil_core.incremental


abbrev ChunkIter := core.slice.iter.Chunks U8
abbrev nextBytes := core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next (T := U8)

theorem chunks_stop (it : ChunkIter) (z : it.elements.val.length = 0) :
    nextBytes it = ok (none,it) := by
  have e : it.elements.len = 0#usize := UScalar.eq_of_val_eq z
  simp only [nextBytes,core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
    rust_primitives.slice.slice_length,e,bind_ok,ite_true,core.option.Option.None]

theorem chunks_last (s : Slice U8) :
    ∃ t, rust_primitives.slice.slice_slice s 0#usize 0#usize = ok t ∧ t.val = [] := by
  have h : (0#usize).val ≤ (0#usize).val ∧ (0#usize).val ≤ s.length := ⟨le_rfl,Nat.zero_le _⟩
  simp only [rust_primitives.slice.slice_slice,Slice.subslice,h]
  refine ⟨_,rfl,?_⟩
  erw [Slice.from_val]
  rfl

theorem chunks_split (s : Slice U8) (n : Usize) (h : n.val ≤ s.val.length) :
    ∃ x y, rust_primitives.slice.slice_split_at s n = ok (x,y) ∧
      x.val = s.val.take n.val ∧ y.val = s.val.drop n.val := by
  change n.val ≤ s.length at h
  simp only [rust_primitives.slice.slice_split_at,Aeneas.Std.core.slice.Slice.split_at,dite_eq_left h]
  refine ⟨_,_,rfl,?_,?_⟩ <;> erw [Slice.from_val,List.splitAt_eq]

theorem chunks_more (it : ChunkIter) (step : 0 < it.cs.val) (z : 0 < it.elements.val.length) :
    ∃ b t, nextBytes it = ok (some b,t) ∧ 0 < t.cs.val ∧
      b.val ++ t.elements.val = it.elements.val ∧
      t.elements.val.length < it.elements.val.length ∧ b.val.length ≤ it.cs.val := by
  have ne : it.elements.len ≠ 0#usize := UScalar.ne_of_val_ne (Nat.ne_of_gt z)
  simp only [nextBytes,core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next,
    rust_primitives.slice.slice_length,ne,bind_ok,ite_false,core.option.Option.Some]
  by_cases sm : it.elements.len < it.cs
  · obtain ⟨s,g,e⟩ := chunks_last it.elements
    rw [ite_eq_left sm,g,bind_ok]
    exact ⟨_,_,rfl,step,by rw [e,List.append_nil],by rw [e];exact z,le_of_lt (show it.elements.val.length < it.cs.val from sm)⟩
  · have le : it.cs.val ≤ it.elements.val.length := Nat.le_of_not_lt sm
    obtain ⟨x,y,g,ex,ey⟩ := chunks_split it.elements it.cs le
    rw [ite_eq_right sm,g,bind_ok]
    refine ⟨_,_,rfl,step,?_,?_,?_⟩
    · dsimp only
      rw [ex,ey,List.take_append_drop]
    · dsimp only
      rw [ey,List.length_drop];omega
    · rw [ex,List.length_take];omega

end Blincs.Direct
#print axioms Blincs.Direct.chunks_stop
#print axioms Blincs.Direct.chunks_last
#print axioms Blincs.Direct.chunks_split
#print axioms Blincs.Direct.chunks_more
