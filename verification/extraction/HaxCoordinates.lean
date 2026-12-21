import RustSelector
import BlincsSelector
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify

namespace Blincs.Direct
open SlincsV2EndToEnd

theorem narrow_ok (x : U32) (h : x.val < 65536) :
    core.U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from x =
      ok (core.result.Result.Ok (UScalar.cast .U16 x)) := by
  simp only [core.U16.Insts.CoreConvertTryFromU32TryFromIntError.try_from,lift,bind_ok]
  split
  · rename_i hh
    change 65535 < x.val at hh
    omega
  · split
    · rename_i hh
      change x.val < 0 at hh
      omega
    · rfl

def shr8 (x : U32) : U32 := ⟨x.bv >>> (8 : Nat)⟩

theorem shift_ok (x : U32) : x >>> 8#usize = ok (shr8 x) := by
  simp only [HShiftRight.hShiftRight,UScalar.shiftRight_UScalar,UScalar.shiftRight]
  have v : (8#usize).val = 8 := by simp
  rw [v,ite_eq_left (by decide)]
  rfl

theorem low_fits (x : U32) : (x &&& 255#u32).val < 65536 := by
  change (x.bv &&& (255 : BitVec 32)).toNat < _
  rw [BitVec.toNat_and,show (255 : BitVec 32).toNat = 2^8-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

def values (x : U32) : Std.Array U32 3#usize × Std.Array U16 3#usize :=
  let t := shr8 x
  let u := shr8 t
  (Array.make 3#usize [t,u,0#u32], Array.make 3#usize
    [UScalar.cast .U16 (x &&& 255#u32), UScalar.cast .U16 (t &&& 255#u32),UScalar.cast .U16 u])

theorem ht_coords_returns (j : U32) (h : j.val < 2^30) :
    blincs_verify.ht_coords j = ok (values j) := by
  have bound : (shr8 (shr8 j)).val < 65536 := by
    change ((j.bv >>> (8 : Nat)) >>> (8 : Nat)).toNat < _
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    change j.bv.toNat < 2^30 at h
    omega
  simp only [blincs_verify.ht_coords,lift,bind_ok,narrow_ok _ (low_fits _),
    core.result.Result.expect,H_L0,H_L1,shift_ok,narrow_ok _ bound]
  rfl

theorem ht_coords_correct (j : U32) (h : j.val < 2^30) :
    ∃ v, blincs_verify.ht_coords j = ok v ∧
      v.1.val.map UScalar.val = List.ofFn (htTree j.val) ∧
      v.2.val.map UScalar.val = List.ofFn (htLeaf j.val) := by
  refine ⟨values j,ht_coords_returns j h,?_,?_⟩
  · change [(shr8 j).val, (shr8 (shr8 j)).val,0] =
      [htTree j.val 0,htTree j.val 1,htTree j.val 2]
    have a := (Selector.coords_ok j.bv h 0).1
    have b := (Selector.coords_ok j.bv h 1).1
    rw [show (shr8 j).val = htTree j.val 0 from congrArg Prod.fst a,
        show (shr8 (shr8 j)).val = htTree j.val 1 from congrArg Prod.fst b]
    rfl
  · change [(Selector.coords j.bv 0).2,(Selector.coords j.bv 1).2,(Selector.coords j.bv 2).2] =
      [htLeaf j.val 0,htLeaf j.val 1,htLeaf j.val 2]
    rw [(Selector.coords_ok j.bv h 0).1,(Selector.coords_ok j.bv h 1).1,
        (Selector.coords_ok j.bv h 2).1]
    rfl
end Blincs.Direct

#print axioms Blincs.Direct.narrow_ok
#print axioms Blincs.Direct.shift_ok
#print axioms Blincs.Direct.low_fits
#print axioms Blincs.Direct.ht_coords_returns
#print axioms Blincs.Direct.ht_coords_correct
