import HaxStackLoop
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

def nextLevel (h : Usize) := us (h.val+1)

structure Pushed where
  slots : List ShortBlock
  root : ShortBlock
  events : List Emission

/-- Pure specification of the pending siblings, root and ordered writer calls.
    The base case describes arrival of a newly formed root. -/
def pushSlots (p : Seed) (a : Address) (r : ShortBlock) :
    List ShortBlock → Usize → Usize → ShortBlock → Pushed
  | [],h,i,x => ⟨[],x,[(h,i,x)]⟩
  | slot::xs,h,i,x =>
    if i.val &&& 1 = 0 then ⟨x::xs,r,[(h,i,x)]⟩ else
      let y := mergeAt p a (nextLevel h) i slot x
      let t := pushSlots p a r xs (nextLevel h) (upIndex i) y
      ⟨slot::t.slots,t.root,(h,i,x)::t.events⟩

def withVisits {R : Type} (w : WriteNode S) : List Emission → S → R → RustM R
  | [],_,v => ok v
  | e::es,s,v => do
    let (_,t) ← w.call_mut s e
    withVisits w es t v

theorem push_slots_len (p : Seed) (a : Address) (r : ShortBlock) (xs : List ShortBlock)
    (h i : Usize) (x : ShortBlock) :
    (pushSlots p a r xs h i x).slots.length = xs.length := by
  induction xs generalizing h i x with
  | nil => rfl
  | cons slot xs ih =>
    rw [pushSlots]
    split
    · rfl
    · simp only [List.length_cons,ih]

theorem next_eq (it j : NodesIt) (hh : it.count.val < 16)
    (hj : j.count.val = it.count.val+1) :
    nextLevel it.count = j.count := by
  apply UScalar.eq_of_val_eq
  rw [nextLevel,usval _ (by omega),hj]

theorem stack_loop (H : Usize) (a : Address) (w : WriteNode S) (p : Seed)
    (it : NodesIt) (r x : ShortBlock) (i : Usize)
    (slot : ShortBlock) (xs : List ShortBlock)
    (shape : pending it = slot :: xs)
    (height : it.count.val+xs.length+1 = H.val) (bound : H.val ≤ 16) :
    let d := pushSlots p a r (slot::xs) it.count i x
    ∃ last, pending last = d.slots ∧ ∀ s b,
      MerkleStack.push_loop H (counterCall a) w it b r (engineFor p) x () s i =
        withVisits w d.events s (d.root,b last) := by
  induction xs generalizing it x i slot with
  | _ =>
    obtain ⟨j,nb,nt,tail,hj,back⟩ := nodes_more it slot _ shape (by omega)
    rw [pushSlots]
    by_cases even : i.val &&& 1 = 0
    · rw [ite_eq_left even]
      refine ⟨nb j (core.option.Option.Some (it.count,x)),?_,?_⟩
      · rw [back _ _ (by rw [tail];omega),tail]
      · intro s b
        rw [push_advance H a w p it j b nb r x slot s i nt (by omega) hj]
        simp only [ite_eq_left even,withVisits,savedSlot]
    rw [ite_eq_right even,next_eq it j (by omega) hj]
    first
    | have top : j.count = H := by
        apply UScalar.eq_of_val_eq;simp only [List.length_nil] at height;omega
      refine ⟨nb j (core.option.Option.Some (it.count,slot)),?_,?_⟩
      · rw [back _ _ (by rw [tail];simp),tail];rfl
      · intro s b
        rw [push_advance H a w p it j b nb r x slot s i nt (by omega) hj]
        simp only [ite_eq_right even,ite_eq_left top,withVisits,pushSlots,savedSlot,
          push_stop H a w p j _ _ _ _ _ tail]
    | rename_i y ys ih
      have below : j.count ≠ H := by
        apply UScalar.ne_of_val_ne;simp only [List.length_cons] at height;omega
      let v := mergeAt p a j.count i slot x
      obtain ⟨last,done,eq⟩ := ih j v (upIndex i) y tail
        (by simp only [List.length_cons] at height;omega)
      refine ⟨nb last (core.option.Option.Some (it.count,slot)),?_,?_⟩
      · rw [back _ _ (by rw [done,push_slots_len];simp only [List.length_cons] at *;omega),done]
      · intro s b
        rw [push_advance H a w p it j b nb r x slot s i nt (by omega) hj]
        simp only [ite_eq_right even,ite_eq_right below,withVisits]
        congr 1
        funext z
        rcases z with ⟨_,s1⟩
        exact eq s1 (savedSlot b nb it.count slot)

end Blincs.Direct
#print axioms Blincs.Direct.push_slots_len
#print axioms Blincs.Direct.next_eq
#print axioms Blincs.Direct.stack_loop
