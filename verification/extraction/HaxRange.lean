import HaxMemory
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


abbrev CounterRange := core.ops.range.Range Usize
def rg (i n : Nat) : CounterRange := ⟨us i,us n⟩
abbrev nextRange := core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next
  core.Usize.Insts.CoreIterRangeStep

theorem increase (i : Usize) (h : i.val+1 < 2^32) :
    core.Usize.Insts.CoreIterRangeStep.forward_checked i 1#usize =
      ok (some (us (i.val+1))) := by
  have cond : i.bv.uaddOverflow (1#usize).bv = false := by
    have a := small h
    rw [BitVec.uaddOverflow,decide_eq_false]
    exact Nat.not_le.mpr a
  simp only [core.Usize.Insts.CoreIterRangeStep.forward_checked,
    core.convert.TryFromUTInfallible.Blanket.try_from,
    core.convert.From.Blanket.from,bind_ok,core.num.Usize.checked_add,
    core.num.Usize.overflowing_add,rust_primitives.arithmetic.overflowing_add_usize,
    UScalar.overflowing_add,Aeneas.Std.uncurry,cond,Bool.false_eq_true,ite_false]
  congr 2

theorem range_more (i n : Nat) (l : i < n) (h : n < 2^32) :
    nextRange (rg i n) = ok (some (us i),rg (i+1) n) := by
  have iv := usval i (by omega)
  have nv := usval n h
  have cmp : compare (us i).val (us n).val = Ordering.lt := Nat.compare_eq_lt.mpr (by omega)
  have g := increase (us i) (by omega)
  rw [iv] at g
  simp only [nextRange,rg,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    core.IteratorRange.next,core.Usize.Insts.CoreCmpPartialOrdUsize,
    core.mkUPartialOrd,cmp,core.option.Option.Some,bind_ok,ite_true,
    core.Usize.Insts.CoreCloneClone.clone,g]

theorem range_stop (n : Nat) : nextRange (rg n n) = ok (none,rg n n) := by
  simp only [nextRange,rg,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    core.IteratorRange.next,core.Usize.Insts.CoreCmpPartialOrdUsize,
    core.mkUPartialOrd,show compare (us n).val (us n).val = .eq from Nat.compare_eq_eq.mpr rfl,core.option.Option.Some,bind_ok,Bool.false_eq_true,ite_false]

end Blincs.Direct
#print axioms Blincs.Direct.increase
#print axioms Blincs.Direct.range_more
#print axioms Blincs.Direct.range_stop
