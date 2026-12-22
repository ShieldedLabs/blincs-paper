import RustCoreWots
import HaxRangeUse
import HaxStackPair
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time

theorem export_steps : blincs_verify.__internal.WOTS_STEPS = 4#u8 := by
  rw [blincs_verify.__internal.WOTS_STEPS,WOTS_STEPS]

theorem compress_many_correct {n : Usize} (p : Seed) (x : Slice (Buf n)) (t : Slice U64)
    (out : Slice ShortBlock) (size : n.val = 16 ∨ n.val = 32 ∨ n.val = 64)
    (hx : x.val.length = out.val.length) (ht : t.val.length = out.val.length) :
    ∃ v, HashEngine.compress_many (engineFor p) x t out = ok v ∧
      v.val = List.zipWith (fun (b : Buf n) k => first16 ((keyed p).block b.val k)) x.val t.val := by
  have lx : x.len = out.len := UScalar.eq_of_val_eq hx
  have lt : t.len = out.len := UScalar.eq_of_val_eq ht
  simp only [HashEngine.compress_many,core.slice.Slice.len,rust_primitives.slice.slice_length,
    bind_ok,lx,lt,massert,ite_true,engineFor,TreeHasher.compress_many_at_trunc16,
    ite_eq_left (And.intro size (And.intro hx ht))]
  apply checked_fits
  rw [List.length_zipWith,hx,ht,min_self]
  exact out.property

theorem u8_into32 (k : U8) :
    core.U32.Insts.CoreConvertFromU8.from k = ok (un32 k.val) := by
  simp only [core.U32.Insts.CoreConvertFromU8.from]
  congr 1
  exact num_same _ _ (by rw [UScalar.cast_val_eq];exact Nat.mod_eq_of_lt (Nat.lt_trans k.bv.isLt (by decide)))

theorem u8_into64 (k : U8) :
    core.U64.Insts.CoreConvertFromU8.from k = ok (un64 k.val) := by
  simp only [core.U64.Insts.CoreConvertFromU8.from]
  congr 1
  exact num_same _ _ (by rw [UScalar.cast_val_eq];exact Nat.mod_eq_of_lt (Nat.lt_trans k.bv.isLt (by decide)))

theorem u32_into64 (k : U32) :
    core.U64.Insts.CoreConvertFromU32.from k = ok (un64 k.val) := by
  simp only [core.U64.Insts.CoreConvertFromU32.from]
  congr 1
  exact num_same _ _ (by rw [UScalar.cast_val_eq];exact Nat.mod_eq_of_lt (Nat.lt_trans k.bv.isLt (by decide)))

def stridedResult (p : Seed) (x : Slice ShortBlock) (t : U64) (stride steps : U32) :=
  List.ofFn fun i : Fin x.val.length =>
    (keyed p).chain t stride i.val steps.val (x.val.get i)

theorem mod_four (t : U64) : (t &&& 3#u64).val = t.val%4 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod t.val 2

theorem compress_chains_16_strided_correct (p : Seed) (x : Slice ShortBlock) (t : U64)
    (stride steps : U32) (out : Slice ShortBlock) (l : x.val.length = out.val.length)
    (within : t.val%4+steps.val ≤ 4) :
    ∃ v, HashEngine.compress_chains_16_strided (engineFor p) x t stride steps out = ok v ∧
      v.val = stridedResult p x t stride steps := by
  have lx : x.len = out.len := UScalar.eq_of_val_eq l
  have e : steps ≤ un32 (4#u8).val := by change steps.val ≤ 4;omega
  have g : (un64 steps.val).val = steps.val :=
    num_val _ _ (show steps.val < 2^64 by omega)
  have h : (t &&& 3#u64).val+(un64 steps.val).val < 2^UScalarTy.U64.numBits := by
    rw [mod_four,g];change _ < 2^64;omega
  have w : un64 ((t &&& 3#u64).val+(un64 steps.val).val) ≤ un64 (4#u8).val := by
    change (un64 _).val ≤ 4
    rw [num_val _ _ h,mod_four,g];exact within
  simp only [HashEngine.compress_chains_16_strided,core.slice.Slice.len,
    rust_primitives.slice.slice_length,lx,bind_ok,massert,ite_true,export_steps,
    u8_into32,e,lift,u32_into64,checked_add _ _ h,u8_into64,w,engineFor,
    TreeHasher.compress_chains_16_strided_trunc16,ite_eq_left l]
  apply checked_fits
  rw [List.length_ofFn]
  exact x.property

end Blincs.Direct
#print axioms Blincs.Direct.export_steps
#print axioms Blincs.Direct.compress_many_correct
#print axioms Blincs.Direct.u8_into32
#print axioms Blincs.Direct.u8_into64
#print axioms Blincs.Direct.u32_into64
#print axioms Blincs.Direct.mod_four
#print axioms Blincs.Direct.compress_chains_16_strided_correct
