import HaxQuad
import RustStack
import HaxKeyEngine
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes

abbrev NodesIt := BlincsNodes.Counted
abbrev NodesBack := NodesIt → BlincsNodes.Pair → NodesIt

def pending (it : NodesIt) := (show Slice ShortBlock from it.iter).val

theorem nodes_done (it : NodesIt) (empty : pending it = []) :
    BlincsNodes.next it = ok (core.option.Option.None,it,fun t _ => t) := by
  have h : Slice.len it.iter = 0#usize := by
    apply UScalar.eq_of_val_eq
    change (pending it).length = 0
    rw [empty]; rfl
  simp only [BlincsNodes.next,core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next,
    rust_primitives.sequence.seq_len,bind_ok,h,↓reduceIte]
  rfl

theorem nodes_more (it : NodesIt) (x : ShortBlock) (xs : List ShortBlock)
    (h : pending it = x :: xs) (hi : it.count.val < 16) :
    ∃ (it' : NodesIt) (back : NodesBack),
      BlincsNodes.next it = ok (core.option.Option.Some (it.count,x),it',back) ∧
      pending it' = xs ∧ it'.count.val = it.count.val+1 ∧
      ∀ t v, (pending t).length + 1 ≤ 16 →
        pending (back t (core.option.Option.Some (it.count,v))) = v :: pending t := by
  have idx : (0#usize).val < (show Slice ShortBlock from it.iter).val.length := by
    change 0 < (pending it).length; rw [h];simp
  have ne : Slice.len it.iter ≠ 0#usize := UScalar.ne_of_val_ne (Nat.ne_of_gt idx)
  have count : it.count.val+(1#usize).val < 2^32 := by
    change it.count.val+1 < 2^32; omega
  have hd : (show Slice ShortBlock from it.iter).val.get ⟨_,idx⟩ = x := by
    change (pending it)[0]'idx = _
    simp [h]
  simp only [BlincsNodes.next,core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next,
    rust_primitives.sequence.seq_len,bind_ok,ite_eq_right ne,rust_primitives.sequence.seq_remove_mut,
    dite_eq_left idx,plus _ _ count]
  erw [bind_ok,hd]
  refine ⟨_,_,rfl,?_,?_,?_⟩
  · unfold pending
    dsimp only
    erw [Slice.from_val]
    change (pending it).take 0 ++ (pending it).drop 1 = _
    simp [h]
  · exact usval _ count
  · intro t v hs
    have ht : (pending t).length + 1 ≤ Usize.max := by have := space; omega
    unfold pending
    dsimp only
    erw [dite_eq_left ht, Slice.from_val]
    change (pending t).take 0 ++ v :: (pending t).drop 0 = _
    rw [List.take_zero,List.nil_append,List.drop_zero]
    rfl

def emptyNode : ShortBlock := Array.repeat 16#usize 0#u8

theorem stack_new_correct (H : Usize) :
    MerkleStack.new H = ok ⟨Array.repeat H emptyNode,emptyNode⟩ := by
  simp only [MerkleStack.new,new_buf,bind_ok,repeat_nodes,emptyNode]

theorem stack_root_correct {H : Usize} (s : MerkleStack H) :
    MerkleStack.impl.root s = ok s.root := by rfl

end Blincs.Direct
#print axioms Blincs.Direct.nodes_done
#print axioms Blincs.Direct.nodes_more
#print axioms Blincs.Direct.stack_new_correct
#print axioms Blincs.Direct.stack_root_correct
