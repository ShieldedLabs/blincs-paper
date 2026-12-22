import HaxStackStep
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes
open ControlFlow
variable {S : Type}

def savedSlot (back : NodesIt → NodesIt) (nb : NodesBack) (h : Usize) (slot : ShortBlock) :=
  fun t => back (nb t (core.option.Option.Some (h,slot)))

theorem push_stop (H : Usize) (a : Address) (w : WriteNode S) (p : Seed)
    (it : NodesIt) (b : NodesIt → NodesIt) (r x : ShortBlock) (s : S)
    (i : Usize) (empty : pending it = []) :
    MerkleStack.push_loop H (counterCall a) w it b r (engineFor p) x () s i =
    ok (r,b it) := by
  rw [MerkleStack.push_loop,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  simp only [MerkleStack.push_loop.body,nodes_done it empty,bind_ok,Aeneas.Std.uncurry,
    core.option.Option.None]

theorem push_advance (H : Usize) (a : Address) (w : WriteNode S) (p : Seed)
    (it j : NodesIt) (b : NodesIt → NodesIt) (nb : NodesBack)
    (r x slot : ShortBlock) (s : S) (i : Usize)
    (nt : BlincsNodes.next it = ok (core.option.Option.Some (it.count,slot),j,nb))
    (hh : it.count.val < 16) (hj : j.count.val = it.count.val+1) :
    MerkleStack.push_loop H (counterCall a) w it b r (engineFor p) x () s i =
    (do
      let (_,s1) ← w.call_mut s (it.count,i,x)
      if i.val &&& 1 = 0 then ok (r,savedSlot b nb it.count x j)
      else
        let y := mergeAt p a j.count i slot x
        let back := savedSlot b nb it.count slot
        if j.count = H then
          let (_,s2) ← w.call_mut s1 (j.count,upIndex i,y)
          MerkleStack.push_loop H (counterCall a) w j back y (engineFor p) y () s2 (upIndex i)
        else
          MerkleStack.push_loop H (counterCall a) w j back r (engineFor p) y () s1 (upIndex i)) := by
  unfold MerkleStack.push_loop
  rw [loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  erw [push_step H a w p it j b nb r x slot s i nt hh hj]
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
#print axioms Blincs.Direct.push_stop
#print axioms Blincs.Direct.push_advance
