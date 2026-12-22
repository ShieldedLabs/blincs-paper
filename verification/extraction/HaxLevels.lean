import HaxHtIndex
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open BlincsViews

abbrev Levels := core.ops.range.RangeInclusive Usize
abbrev advance := BlincsViews.next core.Usize.Insts.CoreIterRangeStep

def levels (h : Nat) : Nat → Levels → Prop
  | 0,it => it.exhausted = true ∨ it.start_ > it.end_
  | n+1,it => it = ⟨us (h+1),us (h+n+1),false⟩

theorem initial_levels (n : Nat) :
    levels 0 n ⟨1#usize,us n,false⟩ := by
  have e : us 1 = 1#usize := UScalar.eq_of_val_eq (by rw [usval _ (by decide)];simp)
  cases n with
  | zero =>
    right
    change (us 0).val < (1#usize).val
    rw [usval _ (by decide)];simp
  | succ n => simp only [levels,Nat.zero_add,e]

theorem advance_stop (h : Nat) (it : Levels) (g : levels h 0 it) :
    advance it = ok (none,it) := by
  have t : (it.exhausted || it.start_ > it.end_) = true := by
    simpa only [levels,Bool.or_eq_true,decide_eq_true_eq] using g
  simp only [advance,BlincsViews.next,t,ite_true,core.option.Option.None]

theorem advance_step (h n : Nat) (it : Levels) (g : levels h (n+1) it) (le : h+n+1 ≤ 14) :
    ∃ it', advance it = ok (some (us (h+1)),it') ∧ levels (h+1) n it' := by
  rw [levels] at g
  subst it
  have b : (us (h+1)).val = h+1 := usval _ (by omega)
  have e : (us (h+n+1)).val = h+n+1 := usval _ (by omega)
  have l : ¬us (h+1) > us (h+n+1) := by change ¬(us (h+n+1)).val < (us (h+1)).val;omega
  simp only [advance,BlincsViews.next,decide_eq_false l,Bool.or_self,Bool.false_eq_true,
    ite_false,core.option.Option.Some]
  cases n with
  | zero =>
    simp only [Nat.add_zero,ite_true]
    exact ⟨_,rfl,Or.inl rfl⟩
  | succ n =>
    have ne : us (h+1) ≠ us (h+1+n+1) := UScalar.ne_of_val_ne (by
      rw [b,usval _ (by omega)];omega)
    have p := plus (us (h+1)) 1#usize (by rw [b];simp;omega)
    rw [b,show (1#usize).val = 1 by rfl] at p
    simp only [ne,ite_false,p,bind_ok,levels,show h+n.succ+1 = h+1+n+1 by omega]
    exact ⟨_,rfl,rfl⟩

end Blincs.Direct
#print axioms Blincs.Direct.initial_levels
#print axioms Blincs.Direct.advance_stop
#print axioms Blincs.Direct.advance_step
