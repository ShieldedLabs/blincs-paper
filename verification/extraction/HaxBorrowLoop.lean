import HaxBorrowStep
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes ControlFlow
variable {S : Type}

theorem borrow_stop (H : Usize) (cc : CounterCall) (w : WriteNode S) (p : Seed)
    (it : NodesIt) (b : NodesIt → NodesIt) (r x : ShortBlock) (s : S)
    (i : Usize) (empty : pending it = []) :
    MerkleStack.push_borrow_loop H cc w it b r (engineFor p) x () s i =
    ok (r,b it,s) := by
  rw [MerkleStack.push_borrow_loop,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  simp only [MerkleStack.push_borrow_loop.body,nodes_done it empty,bind_ok,Aeneas.Std.uncurry,
    core.option.Option.None]

theorem borrow_advance (H : Usize) (a : Address) (cc : CounterCall) (w : WriteNode S) (p : Seed)
    (it j : NodesIt) (b : NodesIt → NodesIt) (nb : NodesBack)
    (r x slot : ShortBlock) (s : S) (i : Usize)
    (nt : BlincsNodes.next it = ok (core.option.Option.Some (it.count,slot),j,nb))
    (hh : it.count.val < 16) (hj : j.count.val = it.count.val+1)
    (ctr : cc.call () (j.count,upIndex i) = ok (a j.count.val (upIndex i).val)) :
    MerkleStack.push_borrow_loop H cc w it b r (engineFor p) x () s i =
    (do
      let (_,s1) ← w.call_mut s (it.count,i,x)
      if i.val &&& 1 = 0 then ok (r,savedSlot b nb it.count x j,s1)
      else
        let y := mergeAt p a j.count i slot x
        let back := savedSlot b nb it.count slot
        if j.count = H then
          let (_,s2) ← w.call_mut s1 (j.count,upIndex i,y)
          MerkleStack.push_borrow_loop H cc w j back y (engineFor p) y () s2 (upIndex i)
        else
          MerkleStack.push_borrow_loop H cc w j back r (engineFor p) y () s1 (upIndex i)) := by
  unfold MerkleStack.push_borrow_loop
  rw [loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  erw [borrow_step H a cc w p it j b nb r x slot s i nt hh hj ctr]
  erw [Aeneas.Std.bind_assoc]
  congr 1
  funext z
  rcases z with ⟨_,u⟩
  split
  · erw [bind_ok];rfl'
  · split
    · erw [Aeneas.Std.bind_assoc]
      congr 1
      funext z
      rcases z with ⟨_,v⟩
      erw [bind_ok];rfl'
    · erw [bind_ok];rfl'

end Blincs.Direct
#print axioms Blincs.Direct.borrow_stop
#print axioms Blincs.Direct.borrow_advance
