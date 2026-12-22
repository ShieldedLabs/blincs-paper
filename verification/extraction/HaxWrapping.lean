import HaxBucket
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


theorem wrap_diff (x m : Nat) (hx : x < 2^32) (hm : m < 2^32) :
    core.num.U32.wrapping_sub (un32 x) (un32 m) = ok (un32 ((x+2^32-m)%2^32)) := by
  change ok (UScalar.wrapping_sub (un32 x) (un32 m)) = _
  apply congrArg ok
  apply num_same
  change (BitVec.ofNat 32 x - BitVec.ofNat 32 m).toNat = _
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hm]
  omega

theorem widen (f : Nat) (h : f < 2^32) :
    core.U64.Insts.CoreConvertFromU32.from (un32 f) = ok (un64 f) := by
  rw [core.U64.Insts.CoreConvertFromU32.from,checked_cast,v32 f h]

theorem wrap_mul (t : UScalarTy) (c f : Nat) :
    UScalar.wrapping_mul (num t c) (num t f) = num t ((c*f)%2^t.numBits) := by
  apply num_same
  change (BitVec.ofNat t.numBits c * BitVec.ofNat t.numBits f).toNat = _
  rw [← BitVec.ofNat_mul,BitVec.toNat_ofNat]

theorem wrap_shift (t : UScalarTy) (c f x : Nat) (ht : t.numBits = Cns.width x)
    (lo : 1 ≤ x) (hi : x ≤ 63) :
    UScalar.wrapping_mul (num t c) (num t f) >>> un32 (Cns.tz x) =
      ok (num t (((c*f)%2^Cns.width x) >>> Cns.tz x)) := by
  have tz := (fixed_odd x lo hi).1
  have hv := v32 _ (show Cns.tz x < 2^32 by omega)
  have small : (un32 (Cns.tz x)).val < t.numBits := by
    rw [ht,hv]; exact (Cns.cell_ok lo hi (by decide : 0 ≤ 23)).1
  rw [checked_right _ _ small,hv,wrap_mul,num_val _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)),ht]

theorem wrap_coeff (t : UScalarTy) (c f x : Nat) (ht : t.numBits = Cns.width x) :
    UScalar.wrapping_mul (num t (((c*f)%2^Cns.width x) >>> Cns.tz x)) (num t (Cns.oddInv x)) =
      num t (Cns.coeff x c f) := by rw [wrap_mul,ht];rfl

theorem flag (m r c : Nat) (t : UScalarTy) (hm : m < 2^32)
    (hr : r < 2^t.numBits) (hc : c < 2^t.numBits) :
    (if un32 m > 0#u32 then ok (decide (num t r ≥ num t c)) else ok false) =
    ok (decide (m > 0 ∧ c ≤ r)) := by
  have a : un32 m > 0#u32 ↔ m > 0 := by
    change (un32 m).val > 0 ↔ _
    rw [v32 m hm]
  have b : num t r ≥ num t c ↔ c ≤ r := by
    change (num t c).val ≤ (num t r).val ↔ _
    rw [num_val _ _ hr,num_val _ _ hc]
  by_cases h : m > 0 <;> simp only [a,b,h,ite_true,ite_false,true_and,false_and,decide_false]

end Blincs.Direct
#print axioms Blincs.Direct.wrap_diff
#print axioms Blincs.Direct.widen
#print axioms Blincs.Direct.wrap_mul
#print axioms Blincs.Direct.wrap_shift
#print axioms Blincs.Direct.wrap_coeff
#print axioms Blincs.Direct.flag
