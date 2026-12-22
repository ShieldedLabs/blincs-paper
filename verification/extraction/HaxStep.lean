import HaxWrapping
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096


theorem pos32 (m : Nat) (hm : m < 2^32) : num .U32 m > 0#u32 ↔ m > 0 := by
  change (un32 m).val > 0 ↔ _
  rw [v32 m hm]

theorem cns_step_u32_correct (b : Bucket) (x : Nat) (lo : 1 ≤ x) (hi : x ≤ 26)
    (h : b.Valid x) :
    cns_step_u32 (un32 x) (un32 (Cns.tz x)) (un32 (Cns.oddInv x))
      (un32 b.c) (un32 b.m) (un32 b.r) (un64 b.p) =
    ok ((b.advance x).words .U32) := by
  have ht : UScalarTy.U32.numBits = Cns.width x := by
    rw [Cns.width,ite_eq_left hi]; rfl
  obtain ⟨hc,hm,hr⟩ := b.bounds x (by omega) (by omega) h
  rw [← ht] at hc hr
  have xv := v32 x (by omega)
  have mv := v32 b.m hm
  have rv := num_val .U32 b.r hr
  have cv := num_val .U32 b.c hc
  have sh : (un32 x).val < UScalarTy.U64.numBits := by change _ < 64; omega
  have f : (x+2^32-b.m)%2^32 < 2^32 := Nat.mod_lt _ (by decide)
  rw [cns_step_u32]
  erw [flag b.m b.r b.c _ hm hr hc,bind_ok]
  by_cases p : b.m > 0 ∧ b.c ≤ b.r
  · have rr : (un32 b.c).val ≤ (un32 b.r).val := by rw [cv,rv];exact p.2
    have mm : (1#u32).val ≤ (un32 b.m).val := by change 1 ≤ _; omega
    rw [decide_eq_true p,Bucket.advance,ite_eq_left p]
    simp only [↓reduceIte,bind_ok,
      core.U64.Insts.CoreConvertFromBool.from,core.U32.Insts.CoreConvertFromBool.from,
      checked_left _ _ sh,xv,show (1#u64).val = 1 by rfl,un64_or,lift,checked_sub _ _ rr,
      cv,rv,checked_sub _ _ mm,show (1#u32).val = 1 by rfl,mv,
      Bucket.words]
    simp only [pos32 _ (by omega : b.m-1 < 2^32)]
    split
    · simp only [core.num.U32.wrapping_mul,rust_primitives.arithmetic.wrapping_mul_u32,U32.wrapping_mul,
        bind_ok]
      erw [wrap_shift _ _ _ x ht (by omega) (by omega),bind_ok,wrap_coeff _ _ _ x ht]
    · rfl
  · have mm : (0#u32).val ≤ (un32 b.m).val := Nat.zero_le _
    rw [decide_eq_false p,Bucket.advance,ite_eq_right p]
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok,wrap_diff x b.m (by omega) hm,
      core.U64.Insts.CoreConvertFromBool.from,core.U32.Insts.CoreConvertFromBool.from,
      checked_left _ _ sh,xv,show (0#u64).val = 0 by rfl,Nat.zero_shiftLeft,
      un64_or,Nat.or_zero,lift,checked_sub _ _ mm,show (0#u32).val = 0 by rfl,mv,Nat.sub_zero,
      Bucket.words]
    simp only [pos32 _ hm]
    split
    · simp only [core.num.U32.wrapping_mul,rust_primitives.arithmetic.wrapping_mul_u32,U32.wrapping_mul,
        bind_ok]
      erw [wrap_shift _ _ _ x ht (by omega) (by omega),bind_ok,wrap_coeff _ _ _ x ht]
    · rfl

theorem cns_step_u64_correct (b : Bucket) (x : Nat) (lo : 27 ≤ x) (hi : x ≤ 63)
    (h : b.Valid x) :
    cns_step_u64 (un32 x) (un32 (Cns.tz x)) (un64 (Cns.oddInv x))
      (un64 b.c) (un32 b.m) (un64 b.r) (un64 b.p) =
    ok ((b.advance x).words .U64) := by
  have ht : UScalarTy.U64.numBits = Cns.width x := by
    rw [Cns.width,ite_eq_right (by omega)]; rfl
  obtain ⟨hc,hm,hr⟩ := b.bounds x (by omega) (by omega) h
  rw [← ht] at hc hr
  have xv := v32 x (by omega)
  have mv := v32 b.m hm
  have rv := num_val .U64 b.r hr
  have cv := num_val .U64 b.c hc
  have sh : (un32 x).val < UScalarTy.U64.numBits := by change _ < 64; omega
  have f : (x+2^32-b.m)%2^32 < 2^32 := Nat.mod_lt _ (by decide)
  rw [cns_step_u64]
  erw [flag b.m b.r b.c _ hm hr hc,bind_ok]
  by_cases p : b.m > 0 ∧ b.c ≤ b.r
  · have rr : (un64 b.c).val ≤ (un64 b.r).val := by rw [cv,rv];exact p.2
    have mm : (1#u32).val ≤ (un32 b.m).val := by change 1 ≤ _; omega
    rw [decide_eq_true p,Bucket.advance,ite_eq_left p]
    simp only [↓reduceIte,bind_ok,
      core.U64.Insts.CoreConvertFromBool.from,core.U32.Insts.CoreConvertFromBool.from,
      checked_left _ _ sh,xv,show (1#u64).val = 1 by rfl,un64_or,lift,checked_sub _ _ rr,
      cv,rv,checked_sub _ _ mm,show (1#u32).val = 1 by rfl,mv,
      Bucket.words]
    simp only [pos32 _ (by omega : b.m-1 < 2^32)]
    split
    · simp only [widen _ hm,core.num.U64.wrapping_mul,rust_primitives.arithmetic.wrapping_mul_u64,U64.wrapping_mul,
        bind_ok]
      erw [wrap_shift _ _ _ x ht (by omega) (by omega),bind_ok,wrap_coeff _ _ _ x ht]
    · rfl
  · have mm : (0#u32).val ≤ (un32 b.m).val := Nat.zero_le _
    rw [decide_eq_false p,Bucket.advance,ite_eq_right p]
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok,wrap_diff x b.m (by omega) hm,
      core.U64.Insts.CoreConvertFromBool.from,core.U32.Insts.CoreConvertFromBool.from,
      checked_left _ _ sh,xv,show (0#u64).val = 0 by rfl,Nat.zero_shiftLeft,
      un64_or,Nat.or_zero,lift,checked_sub _ _ mm,show (0#u32).val = 0 by rfl,mv,Nat.sub_zero,
      Bucket.words]
    simp only [pos32 _ hm]
    split
    · simp only [widen _ f,core.num.U64.wrapping_mul,rust_primitives.arithmetic.wrapping_mul_u64,U64.wrapping_mul,
        bind_ok]
      erw [wrap_shift _ _ _ x ht (by omega) (by omega),bind_ok,wrap_coeff _ _ _ x ht]
    · rfl

end Blincs.Direct
#print axioms Blincs.Direct.cns_step_u64_correct
#print axioms Blincs.Direct.cns_step_u32_correct
