import HaxCompress
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1

theorem half_index (x : Usize) :
    x >>> 1#i32 = ok (us (x.val >>> 1)) := by
  have h : 1 < UScalarTy.Usize.numBits := by
    change 1 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h|h <;> omega
  simp only [HShiftRight.hShiftRight,UScalar.shiftRight_IScalar,UScalar.shiftRight,
    ite_eq_left (by decide : (1#i32).val ≥ 0), show (1#i32).toNat = 1 by rfl,h, ↓reduceIte]
  congr 1
  apply UScalar.eq_of_val_eq
  change (x.bv >>> (1 : Nat)).toNat = (x.val >>> 1) % 2^UScalarTy.Usize.numBits
  erw [BitVec.toNat_ushiftRight,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
    (Nat.shiftRight_le _ _) x.bv.isLt)]

theorem n16 (i : Usize) (h : i.val < 65536) :
    core.U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i =
      ok (core.result.Result.Ok (num .U16 i.val)) := by
  have v0 : (UScalar.cast .Usize core.num.U16.MIN).val = 0 := by
    rw [UScalar.cast_val_eq];rfl
  have v1 : (UScalar.cast .Usize core.num.U16.MAX).val = 65535 := by
    rw [UScalar.cast_val_eq];exact Nat.mod_eq_of_lt (small (by decide))
  simp only [core.U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,lift,bind_ok]
  split
  · rename_i hh
    change (UScalar.cast .Usize core.num.U16.MAX).val < i.val at hh
    omega
  · split
    · rename_i hh
      change i.val < (UScalar.cast .Usize core.num.U16.MIN).val at hh
      omega
    · rw [checked_cast]

theorem widened {t : UScalarTy} (x : UScalar t) (k : Nat) (h : x.val < 2^k) :
    (⟨(BitVec.ofNat k x.val).setWidth t.numBits⟩ : UScalar t) = x := by
  apply UScalar.eq_of_val_eq
  change ((BitVec.ofNat k x.val).setWidth t.numBits).toNat = x.val
  rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt x.bv.isLt

theorem ht_valid (l : U8) (t : U32) (h u : Nat)
    (hl : l.val < 4) (ht : t.val < 2^22) (hh : h < 16) (hu : u < 2^14) :
    ∃ ctr, t_ht_node l t (un8 h) (num .U16 u) = ok ctr ∧
      ctr.val = tHtNode l.val t.val h u := by
  have eh : (un8 h).val = h := num_val _ _ (show h < 256 by omega)
  have eu : (num .U16 u).val = u := num_val _ _ (show u < 65536 by omega)
  obtain ⟨w,z,r,_⟩ := t_ht_node_correct (BitVec.ofNat 2 l.val) (BitVec.ofNat 22 t.val)
    (BitVec.ofNat 4 (un8 h).val) (BitVec.ofNat 14 (num .U16 u).val)
  erw [widened l _ hl,widened t _ ht,widened (un8 h) 4 (by rw [eh];exact hh),
    widened (num .U16 u) 14 (by rw [eu];exact hu)] at z
  simp only [BitVec.toNat_ofNat,eh,eu,Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hu] at r
  exact ⟨w,z,r⟩

theorem child_bit (i : Usize) : (i &&& 1#usize != 0#usize) = (i.val &&& 1 != 0) := by
  have g : (i &&& 1#usize).val = i.val &&& 1 := by rw [UScalar.val_and];simp
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne,bne_iff_ne]
  constructor
  · intro f e;apply f;apply UScalar.eq_of_val_eq;rw [g,e];rfl
  · intro f e;apply f;rw [← g,e];rfl

theorem zext_leaf (x : U16) : core.Usize.Insts.CoreConvertFromU16.from x = ok (us x.val) := by
  rw [core.Usize.Insts.CoreConvertFromU16.from,checked_cast]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.half_index
#print axioms Blincs.Direct.n16
#print axioms Blincs.Direct.widened
#print axioms Blincs.Direct.ht_valid
#print axioms Blincs.Direct.child_bit
#print axioms Blincs.Direct.zext_leaf
