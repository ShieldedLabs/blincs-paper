import HaxArithmetic
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify BlincsIter
namespace Blincs.Direct
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

abbrev putBack := Counted → Pair → Counted
def data (it : Counted) := (show Slice U16 from it.iter).val

theorem next_empty (it : Counted) (empty : data it = []) :
    BlincsIter.next it = ok (core.option.Option.None,it,fun t _ => t) := by
  have h : Slice.len it.iter = 0#usize := by
    apply UScalar.eq_of_val_eq
    change (data it).length = 0
    rw [empty]; rfl
  simp only [BlincsIter.next,core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next,
    rust_primitives.sequence.seq_len,bind_ok,h,↓reduceIte]
  rfl

theorem next_step (it : Counted) (h : 0 < (data it).length)
    (hi : it.count.val < 16) :
    ∃ (z : U16) (it' : Counted) (back : putBack),
      BlincsIter.next it = ok (core.option.Option.Some (it.count,z),it',back) ∧
      (data it').length + 1 = (data it).length ∧ it'.count.val = it.count.val+1 ∧
      ∀ t v, (data t).length + 1 ≤ 16 →
        data (back t (core.option.Option.Some (it.count,v))) = v :: data t := by
  have ne : Slice.len it.iter ≠ 0#usize := UScalar.ne_of_val_ne (Nat.ne_of_gt h)
  have idx : (0#usize).val < (show Slice U16 from it.iter).val.length := h
  have count : it.count.val+(1#usize).val < 2^32 := by
    change it.count.val+1 < 2^32; omega
  simp only [BlincsIter.next,core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next,
    rust_primitives.sequence.seq_len,bind_ok,ite_eq_right ne,rust_primitives.sequence.seq_remove_mut,
    dite_eq_left idx,plus _ _ count]
  erw [bind_ok]
  refine ⟨_,_,_,rfl,?_,?_,?_⟩
  · unfold data
    dsimp only
    erw [Slice.from_val]
    change ((data it).take 0 ++ (data it).drop 1).length + 1 = (data it).length
    rw [List.take_zero,List.nil_append,List.length_drop]; omega
  · exact usval _ count
  · intro t v hs
    have ht : (data t).length + 1 ≤ Usize.max := by have := space; omega
    unfold data
    dsimp only
    erw [dite_eq_left ht, Slice.from_val]
    change (data t).take 0 ++ v :: (data t).drop 0 = _
    rw [List.take_zero,List.nil_append,List.drop_zero]
    rfl

end Blincs.Direct
#print axioms Blincs.Direct.next_empty
#print axioms Blincs.Direct.next_step
