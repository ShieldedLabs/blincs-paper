import HaxBorrowLoop
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes ControlFlow
variable {S : Type}

def visitKeep {A : Type} (w : WriteNode S) : List Emission → S → (S → A) → RustM A
  | [],s,k => ok (k s)
  | e::es,s,k => do
    let (_,t) ← w.call_mut s e
    visitKeep w es t k

theorem borrow_loop (H : Usize) (a : Address) (cc : CounterCall) {span : Nat} (hc : CounterFor a cc H span) (w : WriteNode S) (p : Seed)
    (it : NodesIt) (r x : ShortBlock) (i : Usize)
    (slot : ShortBlock) (xs : List ShortBlock)
    (shape : pending it = slot :: xs)
    (height : it.count.val+xs.length+1 = H.val) (bound : H.val ≤ 16) (smallIdx : i.val < span) :
    let d := pushSlots p a r (slot::xs) it.count i x
    ∃ last, pending last = d.slots ∧ ∀ s b,
      MerkleStack.push_borrow_loop H cc w it b r (engineFor p) x () s i =
        visitKeep w d.events s (fun u => (d.root,b last,u)) := by
  induction xs generalizing it x i slot with
  | _ =>
    obtain ⟨j,nb,nt,tail,hj,back⟩ := nodes_more it slot _ shape (by omega)
    have lim : (upIndex i).val < span := by
      rw [up_val];exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) smallIdx
    have call := hc j.count (upIndex i) (by omega) (by omega) (by
      rw [up_val,Nat.shiftRight_eq_div_pow]; omega)
    rw [pushSlots]
    by_cases even : i.val &&& 1 = 0
    · rw [ite_eq_left even]
      refine ⟨nb j (core.option.Option.Some (it.count,x)),?_,?_⟩
      · rw [back _ _ (by rw [tail];omega),tail]
      · intro s b
        rw [borrow_advance H a cc w p it j b nb r x slot s i nt (by omega) hj call]
        simp only [ite_eq_left even,visitKeep,savedSlot]
    rw [ite_eq_right even,next_eq it j (by omega) hj]
    first
    | have top : j.count = H := by
        apply UScalar.eq_of_val_eq;simp only [List.length_nil] at height;omega
      refine ⟨nb j (core.option.Option.Some (it.count,slot)),?_,?_⟩
      · rw [back _ _ (by rw [tail];simp),tail];rfl
      · intro s b
        rw [borrow_advance H a cc w p it j b nb r x slot s i nt (by omega) hj call]
        simp only [ite_eq_right even,ite_eq_left top,visitKeep,pushSlots,savedSlot,
          borrow_stop H cc w p j _ _ _ _ _ tail]
    | rename_i y ys ih
      have below : j.count ≠ H := by
        apply UScalar.ne_of_val_ne;simp only [List.length_cons] at height;omega
      let v := mergeAt p a j.count i slot x
      obtain ⟨last,done,eq⟩ := ih j v (upIndex i) y tail
        (by simp only [List.length_cons] at height;omega) lim
      refine ⟨nb last (core.option.Option.Some (it.count,slot)),?_,?_⟩
      · rw [back _ _ (by rw [done,push_slots_len];simp only [List.length_cons] at *;omega),done]
      · intro s b
        rw [borrow_advance H a cc w p it j b nb r x slot s i nt (by omega) hj call]
        simp only [ite_eq_right even,ite_eq_right below,visitKeep]
        congr 1
        funext z
        rcases z with ⟨_,s1⟩
        exact eq s1 (savedSlot b nb it.count slot)

end Blincs.Direct
#print axioms Blincs.Direct.borrow_loop
