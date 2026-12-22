import HaxStackRule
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

theorem visits_bind {A B : Type} (w : WriteNode S) (es : List Emission)
    (s : S) (v : A) (k : A → RustM B) (z : B) (h : k v = ok z) :
    (do let x ← withVisits w es s v; k x) = withVisits w es s z := by
  induction es generalizing s with
  | nil => rw [withVisits,withVisits];erw [bind_ok];exact h
  | cons e es ih =>
    rw [withVisits,withVisits]
    erw [Aeneas.Std.bind_assoc]
    congr 1
    funext x
    rcases x with ⟨_,t⟩
    exact ih t

variable {H : Usize}

def changeStack (p : Seed) (a : Address) (m : MerkleStack H) (i : Usize) (x : ShortBlock) :=
  pushSlots p a m.root m.slots.val 0#usize i x

def changed (p : Seed) (a : Address) (m : MerkleStack H) (i : Usize) (x : ShortBlock) :
    MerkleStack H :=
  let d := changeStack p a m i x
  ⟨Array.make H d.slots (by dsimp only [d];rw [changeStack,push_slots_len,m.slots.property]),d.root⟩

theorem changed_data (p : Seed) (a : Address) (m : MerkleStack H) (i : Usize) (x : ShortBlock) :
    (changed p a m i x).slots.val = (changeStack p a m i x).slots ∧
    (changed p a m i x).root = (changeStack p a m i x).root := by
  simp only [changed,Array.make_val,and_self]

def firstIt (m : MerkleStack H) : NodesIt := ⟨m.slots.to_slice,0#usize⟩

theorem stack_start (m : MerkleStack H) :
    pending (firstIt m) = m.slots.val := by
  rw [pending,firstIt];exact arr_val _

theorem stack_run (p : Seed) (a : Address) (m : MerkleStack H) (i : Usize)
    (x : ShortBlock) (w : WriteNode S) (s : S) :
    MerkleStack.push (counterCall a) w m (engineFor p) i x () s =
      (do
        let (r,it) ← MerkleStack.push_loop H (counterCall a) w (firstIt m)
          (fun t => t) m.root (engineFor p) x () s i
        ok (MerkleStack.mk (m.slots.from_slice it.iter) r)) := by
  simp only [MerkleStack.push,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry,bind_ok,
    core.slice.Slice.iter_mut,rust_primitives.sequence.seq_from_slice_mut,BlincsNodes.enumerate,
    core.iter.adapters.enumerate.Enumerate.new,firstIt]

theorem push_correct (p : Seed) (a : Address) (m : MerkleStack H) (i : Usize)
    (x : ShortBlock) (w : WriteNode S) (s : S) (lo : 0 < H.val) (hi : H.val ≤ 16) :
    MerkleStack.push (counterCall a) w m (engineFor p) i x () s =
      withVisits w (changeStack p a m i x).events s (changed p a m i x) := by
  have l := m.slots.property
  cases slots : m.slots.val with
  | nil => rw [slots,List.length_nil] at l;omega
  | cons y ys =>
    rw [slots,List.length_cons] at l
    obtain ⟨last,vl,e⟩ := stack_loop H a w p (firstIt m) m.root x i y ys
      ((stack_start m).trans slots) (by change 0+ys.length+1 = _;omega) hi
    have pend : pending last = (changed p a m i x).slots.val := by
      rw [(changed_data ..).1,changeStack,slots]
      exact vl
    have n : (show Slice ShortBlock from last.iter).val.length = H.val := by
      change (pending last).length = _
      rw [pend,(changed p a m i x).slots.property]
    rw [stack_run,e s (fun t => t),changeStack,slots]
    apply visits_bind
    change ok (MerkleStack.mk (m.slots.from_slice last.iter)
      (pushSlots p a m.root (y::ys) 0#usize i x).root) = _
    rw [← slots]
    congr 1
    have h : m.slots.from_slice last.iter = (changed p a m i x).slots := by
      apply Aeneas.Std.Array.ext
      erw [Array.from_slice_val _ _ n]
      exact pend
    rw [h]
    rfl

end Blincs.Direct
#print axioms Blincs.Direct.visits_bind
#print axioms Blincs.Direct.changed_data
#print axioms Blincs.Direct.stack_start
#print axioms Blincs.Direct.stack_run
#print axioms Blincs.Direct.push_correct
