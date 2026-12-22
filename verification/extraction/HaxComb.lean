import RustShape
import HaxWords
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1

def comb_test (n i : Nat) : Bool :=
  decide (i ≤ n → choose n i < 2^64 ∧ choose n (n-i) = choose n i ∧
    (i > 0 → choose (n-1) (i-1) * n < 2^64 ∧
      choose (n-1) (i-1) * n / i = choose n i))

set_option maxHeartbeats 6000000 in
theorem comb_table :
    (List.range 64).all (fun n => (List.range 24).all (comb_test n)) = true := by decide +kernel

theorem comb_fact (n i : Nat) (hn : n ≤ 63) (hi : i ≤ 23) (h : i ≤ n) :
    choose n i < 2^64 ∧ choose n (n-i) = choose n i ∧
    (i > 0 → choose (n-1) (i-1) * n < 2^64 ∧
      choose (n-1) (i-1) * n / i = choose n i) := by
  have row := List.all_eq_true.mp comb_table n (List.mem_range.mpr (by omega))
  have a := List.all_eq_true.mp row i (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true (p:=i ≤ n → _) a) h

theorem v32 (i : Nat) (h : i < 2^32) : (un32 i).val = i := num_val _ _ h
theorem v64 (i : Nat) (h : i < 2^64) : (un64 i).val = i := num_val _ _ h

theorem comb_step (n m i : Nat) (hn : n ≤ 63) (hm : m ≤ n) (hb : m ≤ 23)
    (hi : i < m) :
    comb_u64_loop.body (un32 n) (un32 m) (un64 (choose (n-m+i) i)) (un32 (i+1)) =
      ok (.cont (un64 (choose (n-m+i+1) (i+1)),un32 (i+2))) := by
  have row := comb_fact (n-m+i+1) (i+1) (by omega) (by omega) (by omega)
  have fact := row.2.2 (by omega)
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel] at fact
  have rc := (comb_fact (n-m+i) i (by omega) (by omega) (by omega)).1
  have nv := v32 n (by omega)
  have mv := v32 m (by omega)
  have iv := v32 (i+1) (by omega)
  have dv := v32 (n-m) (by omega)
  have jv := v32 (n-m+(i+1)) (by omega)
  have diff : (un32 m).val ≤ (un32 n).val := by omega
  have guard : un32 (i+1) ≤ un32 m := by change (un32 (i+1)).val ≤ (un32 m).val; omega
  have add : (un32 (n-m)).val + (un32 (i+1)).val < 2^UScalarTy.U32.numBits := by
    change _ < 2^32; omega
  rw [comb_u64_loop.body,ite_eq_left guard,checked_sub _ _ diff,nv,mv]
  simp only [bind_ok,checked_add _ _ add,dv,iv,lift,checked_cast,jv,Nat.add_assoc]
  have u := v64 _ rc
  have v := v64 (n-m+(i+1)) (by omega)
  have mul : (un64 (choose (n-m+i) i)).val * (un64 (n-m+(i+1))).val < 2^UScalarTy.U64.numBits := by
    rw [u,v,← Nat.add_assoc]; exact fact.1
  erw [checked_mul _ _ mul,u,v,← Nat.add_assoc]
  simp only [bind_ok]
  have p := v64 _ fact.1
  have q := v64 (i+1) (by omega)
  have a : (un32 (i+1)).val + (1#u32).val < 2^UScalarTy.U32.numBits := by
    change _ + 1 < 2^32; omega
  erw [checked_div _ (un64 (i+1)) (by omega),p,q,fact.2]
  simp only [bind_ok,checked_add _ _ a,iv]
  rfl

theorem comb_run (n m i : Nat) (hn : n ≤ 63) (hm : m ≤ n) (hb : m ≤ 23)
    (hi : i ≤ m) :
    comb_u64_loop (un32 n) (un32 m) (un64 (choose (n-m+i) i)) (un32 (i+1)) =
      ok (un64 (choose n m)) := by
  rw [comb_u64_loop,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  by_cases progress : i < m
  · erw [comb_step n m i hn hm hb progress,bind_ok]
    exact comb_run n m (i+1) hn hm hb progress
  · have eq : i = m := by omega
    subst i
    have guard : ¬ un32 (m+1) ≤ un32 m := by
      change ¬ (un32 (m+1)).val ≤ (un32 m).val
      rw [v32 _ (by omega),v32 _ (by omega)]
      omega
    erw [comb_u64_loop.body,ite_eq_right guard,bind_ok,Nat.sub_add_cancel hm]
termination_by m-i

theorem comb_start (n m : Nat) (hn : n ≤ 63) (hm : m ≤ n) (hb : m ≤ 23) :
    comb_u64_loop (un32 n) (un32 m) 1#u64 1#u32 =
      ok (un64 (choose n m)) := by
  have h := comb_run n m 0 hn hm hb (by omega)
  rw [choose] at h
  exact h

theorem comb_u64_correct (n k : Nat) (hn : n ≤ 63) (hk : k < 2^32)
    (hb : min k (n-k) ≤ 23) :
    comb_u64 (un32 n) (un32 k) = ok (un64 (choose n k)) := by
  have nv := v32 n (by omega)
  have kv := v32 k hk
  rw [comb_u64]
  by_cases huge : k > n
  · have h : un32 k > un32 n := by change (un32 k).val > (un32 n).val; omega
    rw [ite_eq_left h,Cns.impossible n k huge]
    rfl
  · have h : ¬ un32 k > un32 n := by change ¬ (un32 k).val > (un32 n).val; omega
    rw [ite_eq_right h,checked_sub _ _ (by omega),nv,kv]
    erw [bind_ok]
    have dv := v32 (n-k) (by omega)
    by_cases flip : n-k < k
    · have a : un32 k > un32 (n-k) := by change (un32 k).val > (un32 (n-k)).val; omega
      erw [ite_eq_left a,bind_ok,comb_start n (n-k) hn (by omega) (by omega)]
      have sym := (comb_fact n (n-k) hn (by omega) (by omega)).2.1
      rw [show n-(n-k)=k by omega] at sym
      rw [sym]
    · have a : ¬ un32 k > un32 (n-k) := by change ¬ (un32 k).val > (un32 (n-k)).val; omega
      erw [ite_eq_right a,bind_ok,comb_start n k hn (by omega) (by omega)]

end Blincs.Direct
#print axioms Blincs.Direct.comb_run
#print axioms Blincs.Direct.comb_start
#print axioms Blincs.Direct.comb_u64_correct
#print axioms Blincs.Direct.comb_table
#print axioms Blincs.Direct.comb_fact
#print axioms Blincs.Direct.comb_step
