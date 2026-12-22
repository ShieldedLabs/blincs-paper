import HaxArithmetic
import BlincsCns
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


def num (t : UScalarTy) (n : Nat) : UScalar t := ⟨BitVec.ofNat _ n⟩
abbrev un64 := num .U64
abbrev un32 := num .U32
abbrev un8 := num .U8

theorem num_val (t : UScalarTy) (n : Nat) (h : n < 2^t.numBits) :
    (num t n).val = n := Nat.mod_eq_of_lt h

theorem num_same {t : UScalarTy} (a : UScalar t) (n : Nat) (h : a.val = n) :
    a = num t n := by
  subst n
  exact UScalar.eq_of_val_eq (num_val _ _ a.bv.isLt).symm

theorem num_ok (t : UScalarTy) (n : Nat) (h : n < 2^t.numBits) :
    UScalar.tryMk t n = ok (num t n) := by
  have hb := (UScalar.check_bounds_eq_inBounds t n).mpr h
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left hb]
  have he : UScalar.ofNatCore (ty:=t) n h = num t n :=
    UScalar.eq_of_val_eq (num_val _ _ h).symm
  rw [he]; rfl

theorem checked_sub {t : UScalarTy} (a b : UScalar t) (h : b.val ≤ a.val) :
    a - b = ok (num t (a.val-b.val)) := by
  change UScalar.sub a b = _
  rw [UScalar.sub,ite_eq_right (Nat.not_lt.mpr h)]
  rfl

theorem checked_div {t : UScalarTy} (a b : UScalar t) (h : 0 < b.val) :
    a / b = ok (num t (a.val/b.val)) := by
  have nb : b.bv ≠ 0 := by
    intro e
    change 0 < b.bv.toNat at h
    rw [e] at h
    simp at h
  change UScalar.div a b = _
  rw [UScalar.div,ite_eq_left (bne_iff_ne.mpr nb)]
  congr 1
  apply num_same
  exact BitVec.toNat_udiv

theorem checked_add {t : UScalarTy} (a b : UScalar t) (h : a.val+b.val < 2^t.numBits) :
    a + b = ok (num t (a.val+b.val)) := num_ok _ _ h

theorem checked_mul {t : UScalarTy} (a b : UScalar t) (h : a.val*b.val < 2^t.numBits) :
    a * b = ok (num t (a.val*b.val)) := num_ok _ _ h

theorem checked_right {t s : UScalarTy} (a : UScalar t) (b : UScalar s) (h : b.val < t.numBits) :
    a >>> b = ok (num t (a.val >>> b.val)) := by
  simp only [HShiftRight.hShiftRight,UScalar.shiftRight_UScalar,UScalar.shiftRight,ite_eq_left h]
  congr 1
  apply num_same
  exact BitVec.toNat_ushiftRight _ _

theorem checked_left {t s : UScalarTy} (a : UScalar t) (b : UScalar s) (h : b.val < t.numBits) :
    a <<< b = ok (num t (a.val <<< b.val)) := by
  simp only [HShiftLeft.hShiftLeft,UScalar.shiftLeft_UScalar,UScalar.shiftLeft,ite_eq_left h]
  rfl

theorem checked_cast (t : UScalarTy) {s : UScalarTy} (a : UScalar s) :
    UScalar.cast t a = num t a.val := UScalar.eq_of_val_eq (UScalar.cast_val_eq t a)

theorem check32 (x : U64) (h : x.val < 2^32) :
    core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from x =
      ok (core.result.Result.Ok (UScalar.cast .U32 x)) := by
  simp only [core.U32.Insts.CoreConvertTryFromU64TryFromIntError.try_from,lift,bind_ok]
  split
  · rename_i hh
    change 4294967295 < x.val at hh
    omega
  · split
    · rename_i hh
      change x.val < 0 at hh
      omega
    · rfl

end Blincs.Direct
#print axioms Blincs.Direct.num_val
#print axioms Blincs.Direct.num_same
#print axioms Blincs.Direct.num_ok
#print axioms Blincs.Direct.checked_sub
#print axioms Blincs.Direct.checked_div
#print axioms Blincs.Direct.checked_add
#print axioms Blincs.Direct.checked_mul
#print axioms Blincs.Direct.checked_right
#print axioms Blincs.Direct.checked_left
#print axioms Blincs.Direct.checked_cast
#print axioms Blincs.Direct.check32
