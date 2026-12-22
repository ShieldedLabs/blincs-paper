import HaxBorrowRule
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes ControlFlow
variable {S : Type}

theorem visit_keep_bind {A B : Type} (w : WriteNode S) (es : List Emission)
    (s : S) (f : S → A) (k : A → RustM B) (g : S → B) (h : ∀ t, k (f t) = ok (g t)) :
    (do let x ← visitKeep w es s f; k x) = visitKeep w es s g := by
  induction es generalizing s with
  | nil => rw [visitKeep,visitKeep];erw [bind_ok];exact h _
  | cons e es ih =>
    rw [visitKeep,visitKeep]
    erw [Aeneas.Std.bind_assoc]
    congr 1
    funext x
    rcases x with ⟨_,t⟩
    exact ih t

variable {H : Usize}

theorem borrow_run (p : Seed) (cc : CounterCall) (m : MerkleStack H) (i : Usize)
    (x : ShortBlock) (w : WriteNode S) (s : S) :
    MerkleStack.push_borrow cc w m (engineFor p) i x () s =
      (do
        let (r,it,u) ← MerkleStack.push_borrow_loop H cc w (firstIt m)
          (fun t => t) m.root (engineFor p) x () s i
        ok (MerkleStack.mk (m.slots.from_slice it.iter) r,u)) := by
  simp only [MerkleStack.push_borrow,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,bind_ok,
    core.slice.Slice.iter_mut,rust_primitives.sequence.seq_from_slice_mut,BlincsNodes.enumerate,
    core.iter.adapters.enumerate.Enumerate.new,firstIt]

theorem push_borrow_correct (p : Seed) (a : Address) (cc : CounterCall) {span : Nat} (hc : CounterFor a cc H span) (m : MerkleStack H) (i : Usize)
    (x : ShortBlock) (w : WriteNode S) (s : S) (lo : 0 < H.val) (hi : H.val ≤ 16)
    (idx : i.val < span) :
    MerkleStack.push_borrow cc w m (engineFor p) i x () s =
      visitKeep w (changeStack p a m i x).events s (fun u => (changed p a m i x,u)) := by
  have l := m.slots.property
  cases slots : m.slots.val with
  | nil => rw [slots,List.length_nil] at l;omega
  | cons y ys =>
    rw [slots,List.length_cons] at l
    obtain ⟨last,vl,e⟩ := borrow_loop H a cc hc w p (firstIt m) m.root x i y ys
      ((stack_start m).trans slots) (by change 0+ys.length+1 = _;omega) hi idx
    have pend : pending last = (changed p a m i x).slots.val := by
      rw [(changed_data ..).1,changeStack,slots]
      exact vl
    have n : (show Slice ShortBlock from last.iter).val.length = H.val := by
      change (pending last).length = _
      rw [pend,(changed p a m i x).slots.property]
    rw [borrow_run,e s (fun t => t),changeStack,slots]
    apply visit_keep_bind
    intro u
    change ok (MerkleStack.mk (m.slots.from_slice last.iter)
      (pushSlots p a m.root (y::ys) 0#usize i x).root,u) = _
    rw [← slots]
    congr 1
    have h : m.slots.from_slice last.iter = (changed p a m i x).slots := by
      apply Aeneas.Std.Array.ext
      erw [Array.from_slice_val _ _ n]
      exact pend
    rw [h]
    rfl

theorem visit_forget {A : Type} (w : WriteNode S) (es : List Emission) (s : S) (v : A) :
    visitKeep w es s (fun _ => v) = withVisits w es s v := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [visitKeep,withVisits,ih]

theorem borrow_projection (p : Seed) (a : Address) (cc : CounterCall) {span : Nat} (hc : CounterFor a cc H span)
    (m : MerkleStack H) (i : Usize) (x : ShortBlock) (w : WriteNode S) (s : S)
    (lo : 0 < H.val) (hi : H.val ≤ 16) (idx : i.val < span) :
    (do
      let (out,_) ← MerkleStack.push_borrow cc w m (engineFor p) i x () s
      ok out) = MerkleStack.push (counterCall a) w m (engineFor p) i x () s := by
  rw [push_borrow_correct p a cc hc m i x w s lo hi idx,push_correct p a m i x w s lo hi,
    ← visit_forget]
  apply visit_keep_bind
  intro t;rfl

end Blincs.Direct
#print axioms Blincs.Direct.visit_keep_bind
#print axioms Blincs.Direct.borrow_run
#print axioms Blincs.Direct.push_borrow_correct
#print axioms Blincs.Direct.visit_forget
#print axioms Blincs.Direct.borrow_projection
