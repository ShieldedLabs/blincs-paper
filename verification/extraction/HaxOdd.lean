import RustShape
import HaxWords
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/- Re-evaluate the monadic constants using the same BitVec operations. -/
def wideInv (i : Nat) : BitVec 64 :=
  let x := BitVec.ofNat 32 i
  let d := (x >>> x.ctz.toNat).setWidth 64
  let round := fun v => v * (2 - d * v)
  round (round (round (round ((3*d) ^^^ 2))))

def narrowInv (i : Nat) : BitVec 32 :=
  let x := BitVec.ofNat 32 i
  let d := x >>> x.ctz.toNat
  let round := fun v => v * (2 - d * v)
  round (round (round ((3*d) ^^^ 2)))

def odd_test (x : Nat) : Bool :=
  decide (Cns.tz x < 32 ∧
    (if x ≤ 26 then (narrowInv x).toNat else (wideInv x).toNat) = Cns.oddInv x)

theorem fixed_odd (x : Nat) (lo : 1 ≤ x) (hi : x ≤ 63) :
    Cns.tz x < 32 ∧
    (if x ≤ 26 then (narrowInv x).toNat else (wideInv x).toNat) = Cns.oddInv x := by
  have check : (List.range 63).all (fun i => odd_test (i+1)) = true := by decide +kernel
  have out := List.all_eq_true.mp check (x-1) (List.mem_range.mpr (by omega))
  rw [show x - 1 + 1 = x by omega] at out
  exact of_decide_eq_true out

theorem odd_inv_u32_correct (x : Nat) (lo : 1 ≤ x) (hi : x ≤ 26) :
    odd_inv_u32 (un32 x) = ok (un32 (Cns.tz x),un32 (Cns.oddInv x)) := by
  obtain ⟨hl,h⟩ := fixed_odd x (by omega) (by omega)
  rw [ite_eq_left hi] at h
  have htz : ((un32 x).bv.ctz).toNat < UScalarTy.U32.numBits := hl
  have t : (UScalar.mk (ty:=.U32) (un32 x).bv.ctz).val < UScalarTy.U32.numBits := htz
  simp only [odd_inv_u32,core.num.U32.trailing_zeros,bind_ok,lift,
    HShiftRight.hShiftRight,UScalar.shiftRight_UScalar,UScalar.shiftRight,ite_eq_left t,
    core.num.U32.wrapping_mul,core.num.U32.wrapping_sub,
    rust_primitives.arithmetic.wrapping_mul_u32,rust_primitives.arithmetic.wrapping_sub_u32]
  apply congrArg ok
  apply Prod.ext
  · apply num_same; rfl
  · apply num_same
    exact h

theorem odd_inv_u64_correct (x : Nat) (lo : 27 ≤ x) (hi : x ≤ 63) :
    odd_inv_u64 (un32 x) = ok (un32 (Cns.tz x),un64 (Cns.oddInv x)) := by
  obtain ⟨hl,h⟩ := fixed_odd x (by omega) (by omega)
  rw [ite_eq_right (by omega : ¬ x ≤ 26)] at h
  have htz : ((un32 x).bv.ctz).toNat < UScalarTy.U32.numBits := hl
  have t : (UScalar.mk (ty:=.U32) (un32 x).bv.ctz).val < UScalarTy.U32.numBits := htz
  simp only [odd_inv_u64,core.num.U32.trailing_zeros,bind_ok,lift,
    HShiftRight.hShiftRight,UScalar.shiftRight_UScalar,UScalar.shiftRight,ite_eq_left t,
    core.num.U64.wrapping_mul,core.num.U64.wrapping_sub,
    rust_primitives.arithmetic.wrapping_mul_u64,rust_primitives.arithmetic.wrapping_sub_u64]
  apply congrArg ok
  apply Prod.ext
  · apply num_same; rfl
  · apply num_same
    exact h

end Blincs.Direct
#print axioms Blincs.Direct.fixed_odd
#print axioms Blincs.Direct.odd_inv_u32_correct
#print axioms Blincs.Direct.odd_inv_u64_correct
