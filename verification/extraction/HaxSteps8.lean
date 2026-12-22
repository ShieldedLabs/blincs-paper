import HaxCaptureScan
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time
open ControlFlow

def stepRange (s : Nat) : core.ops.range.Range U8 := ⟨un8 s,4#u8⟩

abbrev nextStep := core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next core.U8.Insts.CoreIterRangeStep

theorem byte_step (s : U8) (h : s.val < 4) :
    core.U8.Insts.CoreIterRangeStep.forward_checked s 1#usize =
      ok (some (un8 (s.val+1))) := by
  have n : core.U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from 1#usize =
      ok (core.result.Result.Ok 1#u8) := n8 _ (by simp)
  have cond : s.bv.uaddOverflow (1#u8).bv = false := by
    rw [BitVec.uaddOverflow,decide_eq_false]
    change ¬ 2^8 ≤ s.val+1;omega
  simp only [core.U8.Insts.CoreIterRangeStep.forward_checked,n,bind_ok,core.num.U8.checked_add,
    core.num.U8.overflowing_add,rust_primitives.arithmetic.overflowing_add_u8,
    UScalar.overflowing_add,Aeneas.Std.uncurry,cond,Bool.false_eq_true,ite_false]
  congr 2

theorem step_more (i : Nat) (hi : i < 4) :
    nextStep (stepRange i) = ok (some (un8 i),stepRange (i+1)) := by
  have v : (un8 i).val = i := num_val _ _ (show i < 256 by omega)
  have cmp : compare (un8 i).val (4#u8).val = Ordering.lt :=
    Nat.compare_eq_lt.mpr (by rw [v];exact hi)
  have inc := byte_step (un8 i) (by omega)
  rw [v] at inc
  simp only [nextStep,stepRange,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    core.IteratorRange.next,core.U8.Insts.CoreCmpPartialOrdU8,core.mkUPartialOrd,cmp,
    core.option.Option.Some,bind_ok,ite_true,core.U8.Insts.CoreCloneClone.clone,inc]

theorem step_stop : nextStep (stepRange 4) = ok (none,stepRange 4) := by
  have cmp : compare (un8 4).val (4#u8).val = Ordering.eq := by decide
  simp only [nextStep,stepRange,core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.next,
    core.IteratorRange.next,core.U8.Insts.CoreCmpPartialOrdU8,core.mkUPartialOrd,cmp,
    core.option.Option.Some,bind_ok,Bool.false_eq_true,ite_false]

end Blincs.Direct
#print axioms Blincs.Direct.byte_step
#print axioms Blincs.Direct.step_more
#print axioms Blincs.Direct.step_stop
