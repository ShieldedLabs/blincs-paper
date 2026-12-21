import HaxLoop
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify BlincsIter
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem step_le (b : Byte) (xs : List Byte) :
    (BitVec.fromLEBytes (b::xs)).toNat =
      b.toNat + 256 * (BitVec.fromLEBytes xs).toNat := by
  rw [BitVec.fromLEBytes.eq_2,BitVec.toNat_or,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,
    BitVec.toNat_setWidth,Nat.shiftLeft_eq]
  have hb := BitVec.toNat_lt_twoPow_of_le (x:=b) (n:=8*(b::xs).length) (by simp)
  have ht := BitVec.toNat_lt_twoPow_of_le (x:=BitVec.fromLEBytes xs)
    (n:=8*(b::xs).length) (by simp)
  have he : (BitVec.fromLEBytes xs).toNat * 2^8 < 2^(8*(b::xs).length) := by
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (BitVec.fromLEBytes xs).isLt (by decide)
  rw [Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt he,
    Nat.or_comm,Nat.mul_comm,← Nat.two_pow_add_eq_or_of_lt b.isLt,Nat.add_comm]

def lane (x : Input) (n : Nat) : U32 := Aeneas.Std.core.num.U32.from_le_bytes
  (Array.make 4#usize [read x n,read x (n+1),read x (n+2),read x (n+3)])

theorem read_val (x : Input) (n : Nat) :
    (read x n).bv.toNat = (Selector.byte (bytesOf x).val n).toNat := by
  rw [← byte_ok]
  change _ = ((read x n).bv.setWidth 32).toNat
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (BitVec.toNat_lt_twoPow_of_le (by decide))]

theorem lane_ok (x : Input) (n : Nat) :
    (lane x n).bv = Selector.four (bytesOf x).val n := by
  apply BitVec.eq_of_toNat_eq
  unfold lane Aeneas.Std.core.num.U32.from_le_bytes
  rw [BitVec.toNat_cast]
  change (BitVec.fromLEBytes [(read x n).bv,(read x (n+1)).bv,(read x (n+2)).bv,(read x (n+3)).bv]).toNat = _
  simp only [step_le,BitVec.fromLEBytes.eq_1,
    BitVec.toNat_zero,read_val]
  have := Selector.fits (bytesOf x).val n
  have := Selector.fits (bytesOf x).val (n+1)
  have := Selector.fits (bytesOf x).val (n+2)
  have := Selector.fits (bytesOf x).val (n+3)
  unfold Selector.four
  rw [Selector.put 24 (by rw [Selector.three_expand]; omega) _ (by omega), Selector.three_expand]
  omega

end Blincs.Direct
#print axioms Blincs.Direct.step_le
#print axioms Blincs.Direct.read_val
#print axioms Blincs.Direct.lane_ok
