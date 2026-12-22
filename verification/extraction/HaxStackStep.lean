import HaxStackPair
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

abbrev Address := Nat → Nat → U64
abbrev CounterCall := core.ops.function.Fn Unit (Usize × Usize) U64
abbrev Emission := Usize × Usize × ShortBlock
abbrev WriteNode (S : Type) := core.ops.function.FnMut S Emission Unit

def counterCall (address : Address) : CounterCall :=
  ⟨⟨⟨fun _ x => ok (address x.1.val x.2.val)⟩,
      fun _ x => ok (address x.1.val x.2.val,())⟩,
    fun _ x => ok (address x.1.val x.2.val)⟩

def upIndex (i : Usize) := us (i.val >>> 1)

theorem up_val (i : Usize) :
    (upIndex i).val = i.val >>> 1 :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) i.bv.isLt)

theorem low_bit (i : Usize) :
    (i &&& 1#usize) = 0#usize ↔ i.val &&& 1 = 0 := by
  constructor
  · intro h;have t := congrArg UScalar.val h
    rw [UScalar.val_and] at t;exact t
  · intro h;apply UScalar.eq_of_val_eq
    rw [UScalar.val_and];exact h

theorem parent_height (h j : Usize) (hh : h.val < 16) (hj : j.val = h.val+1) :
    h + 1#usize = ok j := by
  have sm : h.val+(1#usize).val < 2^32 := by simp;omega
  rw [plus h 1#usize sm]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [usval _ sm,hj];rfl

def mergeAt (p : Seed) (a : Address) (h i : Usize) (x y : ShortBlock) :=
  mergeBlocks p x y (a h.val (upIndex i).val)

theorem push_step (H : Usize) (a : Address) (w : WriteNode S) (p : Seed)
    (it j : NodesIt) (b : NodesIt → NodesIt) (nb : NodesBack)
    (r x slot : ShortBlock) (s : S) (i : Usize)
    (nt : BlincsNodes.next it = ok (core.option.Option.Some (it.count,slot),j,nb))
    (hh : it.count.val < 16) (hj : j.count.val = it.count.val+1) :
    MerkleStack.push_loop.body H (counterCall a) w (engineFor p) () it b r x s i =
    (do
      let (_,s1) ← w.call_mut s (it.count,i,x)
      if i.val &&& 1 = 0 then
        ok (done (r,b (nb j (core.option.Option.Some (it.count,x)))))
      else
        let y := mergeAt p a j.count i slot x
        let back := fun t => b (nb t (core.option.Option.Some (it.count,slot)))
        if j.count = H then
          let (_,s2) ← w.call_mut s1 (j.count,upIndex i,y)
          ok (cont (j,back,y,y,s2,upIndex i))
        else
          ok (cont (j,back,r,y,s1,upIndex i))) := by
  obtain ⟨v,f,t,g,ev,cp,et,cq,z⟩ := pair_views (Array.repeat 32#usize 0#u8) slot x
  simp only [MerkleStack.push_loop.body,nt,bind_ok,Aeneas.Std.uncurry,core.option.Option.Some,
    lift,low_bit,new_buf,export_n,prefix_mut,ev,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,cp,suffix_mut,et,cq,z,half_index,
    parent_height _ _ hh hj,counterCall,engine_parent,mergeAt,upIndex]

end Blincs.Direct
#print axioms Blincs.Direct.up_val
#print axioms Blincs.Direct.low_bit
#print axioms Blincs.Direct.parent_height
#print axioms Blincs.Direct.push_step
