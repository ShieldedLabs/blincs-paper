import HaxCoordinates
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
open SlincsV2Prob Sample
set_option maxHeartbeats 800000

abbrev Input := Std.Array U8 32#usize

theorem space : 2^32-1 ≤ Usize.max := by scalar_tac

theorem small {n : Nat} (h : n < 2^32) : n < 2^UScalarTy.Usize.numBits := by
  change n < 2^System.Platform.numBits
  rcases System.Platform.numBits_eq with h'|h' <;> rw [h'] <;> omega

def us (n : Nat) : Usize := ⟨BitVec.ofNat _ n⟩

theorem usval (n : Nat) (h : n < 2^32) : (us n).val = n := Nat.mod_eq_of_lt (small h)

theorem usize_make (n : Nat) (h : n < 2^32) : UScalar.tryMk .Usize n = ok (us n) := by
  have hb := (UScalar.check_bounds_eq_inBounds .Usize n).mpr (small h)
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left hb]
  have he : UScalar.ofNatCore (ty:=.Usize) n (small h) = us n :=
    UScalar.eq_of_val_eq (usval n h).symm
  rw [he]; rfl

theorem plus (i j : Usize) (h : i.val+j.val < 2^32) :
    i + j = ok (us (i.val+j.val)) := usize_make _ h

theorem times (i j : Usize) (h : i.val*j.val < 2^32) :
    i * j = ok (us (i.val*j.val)) := usize_make _ h

def bytesOf (x : Input) : Seed :=
  ⟨x.val.map (fun b => b.val.toUInt8), by rw [List.length_map,x.property]; simp⟩

def read (x : Input) (n : Nat) : U8 := x.val[n]?.getD 0#u8

theorem read_ok (x : Input) (i : Usize) (hi : i.val < 32) :
    Array.index_usize x i = ok (read x i.val) := by
  have h : i.val < x.val.length := by rw [x.property]; simpa
  simp only [Array.index_usize,Array.getElem?_Usize_eq, read,List.getElem?_eq_getElem h]
  rfl

theorem byte_ok (x : Input) (n : Nat) :
    (UScalar.cast .U32 (read x n)).bv = Selector.byte (bytesOf x).val n := by
  unfold Selector.byte bytesOf read
  simp only [List.getElem?_map]
  cases h : x.val[n]? with
  | none => rfl
  | some b =>
    apply BitVec.eq_of_toNat_eq
    change (b.bv.setWidth 32).toNat = (b.val.toUInt8.toNat % 2^32)
    rw [BitVec.toNat_setWidth]
    have hb : b.val < 2^8 := b.bv.isLt
    have he : b.val.toUInt8.toNat = b.val := Nat.mod_eq_of_lt hb
    rw [he]; rfl

theorem fors_mask : FORS_MASK = ok 2047#u16 := by
  simp only [FORS_MASK,FORS_A,HShiftLeft.hShiftLeft,UScalar.shiftLeft_UScalar,
    UScalar.shiftLeft,show (11#usize).val = 11 by simp,ite_eq_left (by decide : 11 < UScalarTy.U16.numBits),
    bind_ok]
  rfl

theorem hyper_mask : HYPER_MASK = ok 1073741823#u32 := by
  simp only [HYPER_MASK,HShiftLeft.hShiftLeft,UScalar.shiftLeft_IScalar,
    UScalar.shiftLeft,show (30#i32).toNat = 30 by rfl,ite_eq_left (by decide : 30 < UScalarTy.U32.numBits),
    ite_eq_left (by decide : (30#i32).val ≥ 0),bind_ok]
  rfl

theorem repeat_ok :
    core.array.repeat 16#usize core.U16.Insts.CoreCloneClone 0#u16 =
      ok (Array.repeat 16#usize 0#u16) := by
  have h := core.array.repeat_spec 16#usize core.U16.Insts.CoreCloneClone
    (fun y => triple_iff_exists_ok.mpr ⟨y,rfl,rfl⟩) 0#u16
  obtain ⟨v,hv,rfl⟩ := triple_iff_exists_ok.mp h
  exact hv
end Blincs.Direct
#print axioms Blincs.Direct.space
#print axioms Blincs.Direct.small
#print axioms Blincs.Direct.usval
#print axioms Blincs.Direct.usize_make
#print axioms Blincs.Direct.plus
#print axioms Blincs.Direct.times
#print axioms Blincs.Direct.read_ok
#print axioms Blincs.Direct.byte_ok
#print axioms Blincs.Direct.fors_mask
#print axioms Blincs.Direct.hyper_mask
#print axioms Blincs.Direct.repeat_ok
