import HaxChunkInit
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


abbrev WordIt := BlincsWord.Counted
abbrev WordBack := WordIt → BlincsWord.Pair → WordIt

def wordTail (it : WordIt) := (show Slice U64 from it.iter).val

theorem words_done (it : WordIt) (empty : wordTail it = []) :
    BlincsWord.next it = ok (core.option.Option.None,it,fun t _ => t) := by
  have h : Slice.len it.iter = 0#usize := by
    apply UScalar.eq_of_val_eq
    change (wordTail it).length = 0
    rw [empty]; rfl
  simp only [BlincsWord.next,core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next,
    rust_primitives.sequence.seq_len,bind_ok,h,↓reduceIte]
  rfl

theorem words_more (it : WordIt) (x : U64) (xs : List U64)
    (h : wordTail it = x :: xs) (hi : it.count.val < 4) :
    ∃ (it' : WordIt) (back : WordBack),
      BlincsWord.next it = ok (core.option.Option.Some (it.count,x),it',back) ∧
      wordTail it' = xs ∧ it'.count.val = it.count.val+1 ∧
      ∀ t v, (wordTail t).length + 1 ≤ 4 →
        wordTail (back t (core.option.Option.Some (it.count,v))) = v :: wordTail t := by
  have idx : (0#usize).val < (show Slice U64 from it.iter).val.length := by
    change 0 < (wordTail it).length; rw [h];simp
  have ne : Slice.len it.iter ≠ 0#usize := UScalar.ne_of_val_ne (Nat.ne_of_gt idx)
  have count : it.count.val+(1#usize).val < 2^32 := by
    change it.count.val+1 < 2^32; omega
  have hd : (show Slice U64 from it.iter).val.get ⟨_,idx⟩ = x := by
    change (wordTail it)[0]'idx = _
    simp [h]
  simp only [BlincsWord.next,core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next,
    rust_primitives.sequence.seq_len,bind_ok,ite_eq_right ne,rust_primitives.sequence.seq_remove_mut,
    dite_eq_left idx,plus _ _ count]
  erw [bind_ok,hd]
  refine ⟨_,_,rfl,?_,?_,?_⟩
  · unfold wordTail
    dsimp only
    erw [Slice.from_val]
    change (wordTail it).take 0 ++ (wordTail it).drop 1 = _
    simp [h]
  · exact usval _ count
  · intro t v hs
    have ht : (wordTail t).length + 1 ≤ Usize.max := by have := space; omega
    unfold wordTail
    dsimp only
    erw [dite_eq_left ht, Slice.from_val]
    change (wordTail t).take 0 ++ v :: (wordTail t).drop 0 = _
    rw [List.take_zero,List.nil_append,List.drop_zero]
    rfl

end Blincs.Direct
#print axioms Blincs.Direct.words_done
#print axioms Blincs.Direct.words_more
