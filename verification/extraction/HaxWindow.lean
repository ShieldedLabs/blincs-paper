import HaxIterator
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify BlincsIter
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem offset (x : Usize) :
    x >>> 3#i32 = ok (us (x.val >>> 3)) := by
  have h : 3 < UScalarTy.Usize.numBits := by
    change 3 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h|h <;> omega
  simp only [HShiftRight.hShiftRight,UScalar.shiftRight_IScalar,UScalar.shiftRight,
    ite_eq_left (by decide : (3#i32).val ≥ 0), show (3#i32).toNat = 3 by rfl,h, ↓reduceIte]
  congr 1
  apply UScalar.eq_of_val_eq
  change (x.bv >>> (3 : Nat)).toNat = (x.val >>> 3) % 2^UScalarTy.Usize.numBits
  erw [BitVec.toNat_ushiftRight,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.shiftRight_le _ _) x.bv.isLt)]

theorem amount (x : Usize) : (x &&& 7#usize).val = x.val &&& 7 := by
  change (x.bv &&& (show BitVec System.Platform.numBits from (7#usize).bv)).toNat = _
  rw [BitVec.toNat_and,show (7#usize).bv.toNat = 7 by change (7#usize).val = 7; simp]
  rfl

def window (x : Input) (j : Nat) : U32 :=
  let b := j * 11
  ⟨(Selector.three (bytesOf x).val (b >>> 3) >>> (b &&& 7)) &&& (2047 : BitVec 32)⟩

def word (x : Input) (j : Nat) := UScalar.cast .U16 (window x j)

theorem window_bound (x : Input) (j : Nat) : (window x j).val < 65536 := by
  unfold window
  dsimp only
  change ((_ : BitVec 32) &&& (2047 : BitVec 32)).toNat < _
  rw [BitVec.toNat_and,show (2047 : BitVec 32).toNat = 2^11-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shift8 (x : U32) : x <<< 8#i32 = ok (show U32 from ⟨x.bv <<< (8 : Nat)⟩) := by rfl

theorem shift16 (x : U32) : x <<< 16#i32 = ok (show U32 from ⟨x.bv <<< (16 : Nat)⟩) := by rfl

theorem shiftLow (x : U32) (b : Usize) :
    x >>> (b &&& 7#usize) = ok (show U32 from ⟨x.bv >>> (b.val &&& 7)⟩) := by
  have h : b.val &&& 7 < UScalarTy.U32.numBits := by
    rw [show 7 = 2^3-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
    change _ < 32
    omega
  simp only [HShiftRight.hShiftRight,UScalar.shiftRight_UScalar,UScalar.shiftRight,
    amount, h, ↓reduceIte]

theorem combine (x : Input) (j : Nat) :
    let n := (j*11) >>> 3
    let a := UScalar.cast .U32 (read x n)
    let b := UScalar.cast .U32 (read x (n+1))
    let c := UScalar.cast .U32 (read x (n+2))
    let d := a ||| (show U32 from ⟨b.bv <<< (8 : Nat)⟩) ||| (show U32 from ⟨c.bv <<< (16 : Nat)⟩)
    (show U32 from ⟨d.bv >>> (j*11 &&& 7)⟩) &&& (UScalar.cast .U32 2047#u16) = window x j := by
  dsimp only
  unfold window Selector.three
  dsimp only
  rw [← byte_ok,← byte_ok,← byte_ok]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.offset
#print axioms Blincs.Direct.amount
#print axioms Blincs.Direct.window_bound
#print axioms Blincs.Direct.shift8
#print axioms Blincs.Direct.shift16
#print axioms Blincs.Direct.shiftLow
#print axioms Blincs.Direct.combine
