import HaxStackPrefix
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes

def completed (e : Emission) := (e.2.1.val+1)*2^e.1.val

def earlier (e z : Emission) :=
  completed e < completed z ∨ (completed e = completed z ∧ e.1.val < z.1.val)

theorem push_time (p : Seed) (a : Address) (r : ShortBlock)
    (xs : List ShortBlock) (h i : Usize) (x : ShortBlock) (limit : h.val+xs.length ≤ 16) :
    ∀ e ∈ (pushSlots p a r xs h i x).events, completed e = (i.val+1)*2^h.val := by
  induction xs generalizing h i x with
  | nil => simp [pushSlots,completed]
  | cons y ys ih =>
    simp only [List.length_cons] at limit
    rw [pushSlots]
    split
    · simp [completed]
    · rename_i odd
      rw [show i.val &&& 1 = i.val % 2 from Nat.and_two_pow_sub_one_eq_mod _ 1] at odd
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | tail
      · rfl
      · have v := next_level_val h (by omega)
        rw [ih _ _ _ (by rw [v];omega) e tail,v,Nat.pow_succ,up_val,Nat.shiftRight_eq_div_pow,
          Nat.mul_comm (2^h.val) 2,← Nat.mul_assoc,show (i.val/2^1 + 1)*2 = i.val+1 by omega]

variable {H : Usize}
theorem push_order (p : Seed) (a : Address) (m : MerkleStack H) (i : Usize)
    (x : ShortBlock) (limit : H.val ≤ 16) :
    (changeStack p a m i x).events.Pairwise earlier ∧
      ∀ e ∈ (changeStack p a m i x).events, completed e = i.val+1 ∧ e.1.val ≤ H.val := by
  have b : (0#usize).val+m.slots.val.length ≤ 16 := by rw [m.slots.property];simp;exact limit
  have time : ∀ e ∈ (changeStack p a m i x).events, completed e = i.val+1 := by
    simpa only [changeStack,show (0#usize).val = 0 by rfl,Nat.pow_zero,Nat.mul_one]
      using push_time p a m.root m.slots.val 0#usize i x b
  constructor
  · apply (events_increasing p a m.root m.slots.val 0#usize i x b).imp_of_mem
    intro u v hu hv lt
    exact Or.inr ⟨(time _ hu).trans (time _ hv).symm,lt⟩
  · intro e he
    refine ⟨time _ he,?_⟩
    have t := (events_bound p a m.root m.slots.val 0#usize i x b e he).2
    rw [m.slots.property] at t
    simpa using t

theorem built_order (p : Seed) (a : Address) (leaf : Nat → Node)
    (k : Nat) (hk : k ≤ 2^H.val) (limit : H.val ≤ 16) :
    (built p a H leaf k).events.Pairwise earlier ∧
      ∀ e ∈ (built p a H leaf k).events, completed e ≤ k ∧ e.1.val ≤ H.val := by
  induction k with
  | zero => simp [built,initialStack]
  | succ k ih =>
    obtain ⟨old,before⟩ := ih (by omega)
    have small : k < 2^32 := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨current,now⟩ := push_order p a (built p a H leaf k).state (us k) (shortOf (leaf k)) limit
    rw [usval k small] at now
    rw [built,extendStack]
    constructor
    · refine List.pairwise_append.mpr ⟨old,current,?_⟩
      intro u hu v hv
      exact Or.inl ((Nat.lt_succ_of_le (before _ hu).1).trans_eq (now _ hv).1.symm)
    · intro e he
      rcases List.mem_append.mp he with eold | enew
      · obtain ⟨l,h⟩ := before _ eold
        exact ⟨Nat.le_succ_of_le l,h⟩
      · exact ⟨(now _ enew).1.le,(now _ enew).2⟩

end Blincs.Direct
#print axioms Blincs.Direct.push_time
#print axioms Blincs.Direct.push_order
#print axioms Blincs.Direct.built_order
