import HaxIdEq
import BlincsEqObject
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open blake3_servil_core Blincs.Equality Blincs.Machine

theorem input_injective (a b : Input) : (bytesOf a).val = (bytesOf b).val ↔ a.val = b.val := by
  have inj (x y : U8) (e : x.val.toUInt8 = y.val.toUInt8) : x = y := by
    have h := congrArg UInt8.toNat e
    apply UScalar.eq_of_val_eq
    have hx : x.val.toUInt8.toNat = x.val := Nat.mod_eq_of_lt x.bv.isLt
    have hy : y.val.toUInt8.toNat = y.val := Nat.mod_eq_of_lt y.bv.isLt
    exact hx.symm.trans (h.trans hy)
  unfold bytesOf
  simp only
  exact ⟨fun h => List.map_injective_iff.mpr (fun _ _ => inj _ _) h,congrArg _⟩

def implementsEq (isa : Isa) (bs : List Nat) (p q : Nat)
    (events : Codegen.Word → Codegen.Word → List Codegen.Word) : Prop :=
  ∀ (m : Mem) (r : Regs) (z : Bool) (a b : Input),
    region m (r p) 32 = (bytesOf a).val →
    region m (r q) 32 = (bytesOf b).val →
    ∃ result, (do let h ← Hash.from_bytes a
                  Hash.Insts.CoreCmpPartialEqArrayU832.eq h b) = ok result ∧
      observe isa bs m r z = some (flag8 result, events (r p) (r q))

theorem agrees (isa : Isa) (bs : List Nat) (p q : Nat)
    (events : Codegen.Word → Codegen.Word → List Codegen.Word)
    (h : ∀ m r z, observe isa bs m r z =
      some (flag8 (decide (region m (r p) 32 = region m (r q) 32)),events (r p) (r q))) :
    implementsEq isa bs p q events := by
  intro m r z a b ha hb
  refine ⟨_,hash_result a b,?_⟩
  rw [h,ha,hb]
  simp only [input_injective]

theorem x86_compare : implementsEq .x86 x86Bytes 7 6 x86Reads :=
  agrees _ _ _ _ _ x86_comparison

theorem arm_compare : implementsEq .arm armBytes 0 1 armReads :=
  agrees _ _ _ _ _ arm_comparison

theorem darwin_compare : implementsEq .arm darwinBytes 0 1 armReads :=
  agrees _ _ _ _ _ darwin_comparison

theorem arm_both :
    implementsEq .arm darwinBytes 0 1 armReads ∧ implementsEq .arm armBytes 0 1 armReads :=
  ⟨darwin_compare,arm_compare⟩

end Blincs.Direct
#print axioms Blincs.Direct.arm_both
#print axioms Blincs.Direct.input_injective
#print axioms Blincs.Direct.agrees
#print axioms Blincs.Direct.x86_compare
#print axioms Blincs.Direct.arm_compare
#print axioms Blincs.Direct.darwin_compare
