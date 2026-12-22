import HaxRange
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


def lowBit (x : U64) (i : Nat) := un64 (x.val >>> i) &&& 1#u64
def oneIf (b : Bool) : Usize := if b then 1#usize else 0#usize

theorem bit_read (x : U64) (i : Nat) (h : i < 64) :
    x >>> us i = ok (un64 (x.val >>> i)) := by
  have v := usval i (by omega)
  rw [checked_right _ _ (show (us i).val < 64 by omega),v]

theorem bit_test (x : U64) (i : Nat) :
    (lowBit x i != 0#u64) = x.val.testBit i := by
  have t := Nat.lt_of_le_of_lt (Nat.shiftRight_le x.val i) x.bv.isLt
  have v : (lowBit x i).val = (x.val / 2^i)%2 := by
    rw [lowBit,UScalar.val_and,v64 _ t,show (1#u64).val = 1 by rfl,Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x.val / 2^i % 2 = 1
  · rw [decide_eq_true h]
    apply bne_iff_ne.mpr
    apply UScalar.ne_of_val_ne
    change _ ≠ 0;omega
  · have z : lowBit x i = 0#u64 := UScalar.eq_of_val_eq (by change _ = 0;omega)
    rw [decide_eq_false h,z]
    rfl

theorem bit_eq (x : U64) (i : Nat) :
    decide (lowBit x i = 0#u64) = !x.val.testBit i := by
  rw [← bit_test]
  by_cases h : lowBit x i = 0#u64 <;> simp [h]

theorem oneIf_ok (b : Bool) :
    core.Usize.Insts.CoreConvertFromBool.from b = ok (oneIf b) := by cases b <;> rfl

theorem plus_bit (n : Nat) (b : Bool) (h : n < 64) :
    us n + oneIf b = ok (us (n+b.toNat)) := by
  have v := usval n (by omega)
  have bit : (oneIf b).val = b.toNat := by cases b <;> rfl
  have u : b.toNat ≤ 1 := by cases b <;> decide
  rw [plus _ _ (by omega),v,bit]

theorem minus_bit (b : Bool) : 1#usize - oneIf b = ok (oneIf (!b)) := by
  rw [checked_sub _ _ (by cases b <;> change _ ≤ 1 <;> simp [oneIf])]
  congr 1
  symm
  apply num_same
  cases b <;> simp [oneIf]

theorem as_byte (i : Nat) (h : i < 64) :
    core.U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (us i) =
      ok (core.result.Result.Ok (un8 i)) := by
  have v := usval i (by omega)
  rw [n8 _ (by omega),v]

theorem to_index (x : U8) : core.Usize.Insts.CoreConvertFromU8.from x = ok (us x.val) := by
  rw [core.Usize.Insts.CoreConvertFromU8.from,checked_cast]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.bit_read
#print axioms Blincs.Direct.bit_test
#print axioms Blincs.Direct.bit_eq
#print axioms Blincs.Direct.oneIf_ok
#print axioms Blincs.Direct.plus_bit
#print axioms Blincs.Direct.minus_bit
#print axioms Blincs.Direct.as_byte
#print axioms Blincs.Direct.to_index
