import HaxFirst
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify BlincsBytesIter
namespace Blincs.Direct
set_option maxHeartbeats 800000
set_option maxRecDepth 2048

abbrev byteBack := Counted → Pair → Counted
def byteData (it : Counted) := (show Slice U8 from it.iter).val

theorem bytes_empty (it : Counted) (empty : byteData it = []) :
    BlincsBytesIter.next it = ok (core.option.Option.None,it,fun t _ => t) := by
  have h : Slice.len it.iter = 0#usize := by
    apply UScalar.eq_of_val_eq
    change (byteData it).length = 0
    rw [empty]; rfl
  simp only [BlincsBytesIter.next,core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next,
    rust_primitives.sequence.seq_len,bind_ok,h,↓reduceIte]
  rfl

theorem bytes_step (it : Counted) (h : 0 < (byteData it).length)
    (hi : it.count.val < 64) :
    ∃ (z : U8) (it' : Counted) (back : byteBack),
      BlincsBytesIter.next it = ok (core.option.Option.Some (it.count,z),it',back) ∧
      (byteData it').length + 1 = (byteData it).length ∧ it'.count.val = it.count.val+1 ∧
      ∀ t v, (byteData t).length + 1 ≤ 64 →
        byteData (back t (core.option.Option.Some (it.count,v))) = v :: byteData t := by
  have ne : Slice.len it.iter ≠ 0#usize := UScalar.ne_of_val_ne (Nat.ne_of_gt h)
  have idx : (0#usize).val < (show Slice U8 from it.iter).val.length := h
  have count : it.count.val+(1#usize).val < 2^32 := by
    change it.count.val+1 < 2^32; omega
  simp only [BlincsBytesIter.next,core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next,
    rust_primitives.sequence.seq_len,bind_ok,ite_eq_right ne,rust_primitives.sequence.seq_remove_mut,
    dite_eq_left idx,plus _ _ count]
  erw [bind_ok]
  refine ⟨_,_,_,rfl,?_,?_,?_⟩
  · unfold byteData
    dsimp only
    erw [Slice.from_val]
    change ((byteData it).take 0 ++ (byteData it).drop 1).length + 1 = (byteData it).length
    rw [List.take_zero,List.nil_append,List.length_drop]; omega
  · exact usval _ count
  · intro t v hs
    have ht : (byteData t).length + 1 ≤ Usize.max := by have := space; omega
    unfold byteData
    dsimp only
    erw [dite_eq_left ht, Slice.from_val]
    change (byteData t).take 0 ++ v :: (byteData t).drop 0 = _
    rw [List.take_zero,List.nil_append,List.drop_zero]
    rfl

end Blincs.Direct
#print axioms Blincs.Direct.bytes_empty
#print axioms Blincs.Direct.bytes_step
