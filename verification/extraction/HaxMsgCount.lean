import HaxMsgChunks
import HaxWords
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
open blake3_servil_core.incremental


theorem usize_to_u64 (x : Usize) :
    core.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x =
      ok (core.result.Result.Ok (num .U64 x.val)) := by
  have top : (UScalar.cast .Usize core.num.U64.MAX).val = 2^UScalarTy.Usize.numBits-1 := by
    rw [UScalar.cast_val_eq]
    change (2^64-1) % 2^System.Platform.numBits = 2^System.Platform.numBits-1
    rcases System.Platform.numBits_eq with w|w <;> rw [w] <;> decide
  have bot : (UScalar.cast .Usize core.num.U64.MIN).val = 0 := by
    rw [UScalar.cast_val_eq];rfl
  have bound : x.val < 2^UScalarTy.Usize.numBits := x.bv.isLt
  have le : ¬x > UScalar.cast .Usize core.num.U64.MAX := by
    change ¬(UScalar.cast .Usize _).val < x.val;rw [top];omega
  have ge : ¬x < UScalar.cast .Usize core.num.U64.MIN := by
    change ¬x.val < (UScalar.cast .Usize _).val;rw [bot];omega
  simp only [core.U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
    lift,bind_ok,le,ge,ite_false]
  have c : UScalar.cast .U64 x = num .U64 x.val := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq];rfl
  rw [c]

theorem usize_bound (x : Usize) : x.val < 2^64 := by
  have w : x.val < 2^System.Platform.numBits := x.bv.isLt
  rcases System.Platform.numBits_eq with e|e <;> rw [e] at w <;> omega

theorem checked_count (n : U64) (x : Usize) :
    core.num.U64.checked_add n (num .U64 x.val) =
      ok (if n.val+x.val < 2^64 then some (num .U64 (n.val+x.val)) else none) := by
  let m : U64 := num .U64 x.val
  have mv : m.val = x.val := num_val _ _ (usize_bound x)
  have eq : (⟨n.bv + m.bv⟩ : U64) = num .U64 (n.val+x.val) := by
    apply UScalar.eq_of_val_eq
    change (n.bv+m.bv).toNat = _
    rw [BitVec.toNat_add]
    change (n.val + m.val) % 2^64 = _
    rw [mv];rfl
  have ov : n.bv.uaddOverflow m.bv = decide (n.val + x.val ≥ 2^64) := by
    rw [BitVec.uaddOverflow]
    change decide (n.val + m.val ≥ 2^64) = _
    rw [mv]
  change core.num.U64.checked_add n m = _
  simp only [core.num.U64.checked_add,core.num.U64.overflowing_add,
    rust_primitives.arithmetic.overflowing_add_u64,UScalar.overflowing_add,
    Aeneas.Std.uncurry,bind_ok,ov,eq,decide_eq_true_eq]
  split <;> split <;> first | rfl | omega

end Blincs.Direct
#print axioms Blincs.Direct.usize_to_u64
#print axioms Blincs.Direct.usize_bound
#print axioms Blincs.Direct.checked_count
