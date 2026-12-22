import RustBorrow
import HaxStackPush
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes ControlFlow
variable {S : Type}

def CounterFor (a : Address) (cc : CounterCall) (H : Usize) (span : Nat := 16384) :=
  ∀ h i : Usize, 0 < h.val → h.val ≤ H.val → 2*i.val < span → cc.call () (h,i) = ok (a h.val i.val)

theorem borrow_step (H : Usize) (a : Address) (cc : CounterCall) (w : WriteNode S) (p : Seed)
    (it j : NodesIt) (b : NodesIt → NodesIt) (nb : NodesBack)
    (r x slot : ShortBlock) (s : S) (i : Usize)
    (nt : BlincsNodes.next it = ok (core.option.Option.Some (it.count,slot),j,nb))
    (hh : it.count.val < 16) (hj : j.count.val = it.count.val+1)
    (ctr : cc.call () (j.count,upIndex i) = ok (a j.count.val (upIndex i).val)) :
    MerkleStack.push_borrow_loop.body H cc w (engineFor p) () it b r x s i =
    (do
      let (_,s1) ← w.call_mut s (it.count,i,x)
      if i.val &&& 1 = 0 then
        ok (done (r,b (nb j (core.option.Option.Some (it.count,x))),s1))
      else
        let y := mergeAt p a j.count i slot x
        let back := fun t => b (nb t (core.option.Option.Some (it.count,slot)))
        if j.count = H then
          let (_,s2) ← w.call_mut s1 (j.count,upIndex i,y)
          ok (cont (j,back,y,y,s2,upIndex i))
        else
          ok (cont (j,back,r,y,s1,upIndex i))) := by
  obtain ⟨v,f,t,g,ev,cp,et,cq,z⟩ := pair_views (Array.repeat 32#usize 0#u8) slot x
  unfold upIndex at ctr
  simp only [MerkleStack.push_borrow_loop.body,nt,bind_ok,Aeneas.Std.uncurry,core.option.Option.Some,
    lift,low_bit,new_buf,export_n,prefix_mut,ev,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,cp,suffix_mut,et,cq,z,half_index,
    parent_height _ _ hh hj,ctr,engine_parent,mergeAt,upIndex]

end Blincs.Direct
#print axioms Blincs.Direct.borrow_step
