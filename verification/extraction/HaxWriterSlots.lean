import HaxWriterEvents
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes ControlFlow
variable {S : Type}
open blincs.one_time
open blincs.compact.CompactSignet

/-- The sequence of 16-byte blocks sent to one cache slot. -/
def cacheAt (i : Nat) : List CacheCall → List ShortBlock
  | [] => []
  | (j,x)::es => if j.val = i then x::cacheAt i es else cacheAt i es

theorem slot_unique {h u l j : Nat} (hh : h ≤ 14) (hu : u < 2^(14-h))
    (hl : l ≤ 14) (hj : j < 2^(14-l)) :
    Cache.slot h u = Cache.slot l j ↔ h = l ∧ u = j := by
  constructor
  · intro e
    have a := Cache.slot_decode hh hu
    rw [e] at a
    have b := Cache.slot_decode hl hj
    exact ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩
  · rintro ⟨rfl,rfl⟩;rfl

theorem cache_index (h i : Nat) (lo : 7 ≤ h) (hi : h ≤ 14) (hu : i < 2^(14-h)) :
    (us (Cache.slot h i)).val = Cache.slot h i := by
  have b := (Cache.slot_bounds lo hi hu).2
  exact usval _ (by omega)

theorem schedule_at (es : List Emission) (good : ∀ e ∈ es, ValidTop e)
    (h i : Nat) (lo : 7 ≤ h) (hi : h ≤ 14) (hu : i < 2^(14-h)) :
    cacheAt (Cache.slot h i) (cacheSchedule es) = (valuesAt h i es).map shortOf := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨l,j,x⟩
    have v : l.val ≤ 14 ∧ j.val < 2^(14-l.val) := good _ List.mem_cons_self
    have tail := ih (fun e he => good e (List.mem_cons_of_mem _ he))
    rw [cacheSchedule,valuesAt]
    by_cases test : 7 ≤ l.val
    · rw [ite_eq_left test,cacheAt,cache_index _ _ test v.1 v.2,tail]
      simp only [slot_unique v.1 v.2 hi hu]
      split
      · rw [List.map_cons,short_inverse]
      · rfl
    · have ne : ¬ (l.val = h ∧ j.val = i) := by omega
      simp only [ite_eq_right test,ite_eq_right ne,tail]

theorem schedule_outside (es : List Emission) (good : ∀ e ∈ es, ValidTop e)
    (n : Nat) (bad : ¬ (1 ≤ n ∧ n < 256)) : cacheAt n (cacheSchedule es) = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨l,j,x⟩
    have v : l.val ≤ 14 ∧ j.val < 2^(14-l.val) := good _ List.mem_cons_self
    have tail := ih (fun e he => good e (List.mem_cons_of_mem _ he))
    rw [cacheSchedule]
    split
    · rename_i test
      have b := Cache.slot_bounds test v.1 v.2
      rw [cacheAt,cache_index _ _ test v.1 v.2,ite_eq_right (by omega),tail]
    · exact tail

theorem decode_compact (n : Nat) (ok : 1 ≤ n ∧ n < 256) :
    7 ≤ 14-n.log2 ∧ n-2^n.log2 < 2^(14-(14-n.log2)) ∧
      Cache.slot (14-n.log2) (n-2^n.log2) = n := by
  have nz : n ≠ 0 := by omega
  have l := (Nat.log2_lt (k:=8) nz).mpr ok.2
  have b := Nat.log2_self_le nz
  have u := Nat.lt_log2_self (n:=n)
  rw [Nat.pow_succ] at u
  rw [Cache.slot,Nat.shiftLeft_eq,Nat.one_mul,show 14-(14-n.log2) = n.log2 by omega]
  omega

theorem cache_contents (k : Key) (n : Nat) :
    cacheAt n (cacheWrites k) =
      if 1 ≤ n ∧ n < 256 then [shortOf (Cache.heap (Cache.hash k) (Cache.tip k) n)] else [] := by
  unfold cacheWrites
  split
  · rename_i valid
    obtain ⟨lo,hu,eq⟩ := decode_compact n valid
    have hi : 14-n.log2 ≤ 14 := by omega
    have r := schedule_at (topEvents k) (top_events_valid k) _ _ lo hi hu
    rw [eq,top_once k _ _ hi hu] at r
    exact r
  · exact schedule_outside _ (top_events_valid k) _ (by assumption)

def cacheKeys (xs : List CacheCall) := xs.map fun e => e.1.val

theorem cache_key_count (n : Nat) (xs : List CacheCall) :
    (cacheKeys xs).count n = (cacheAt n xs).length := by
  unfold cacheKeys
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨i,b⟩
    simp only [cacheAt,List.map_cons,List.count_cons,beq_iff_eq,ih]
    split <;> simp

theorem cache_permutation (k : Key) :
    (cacheKeys (cacheWrites k)).Perm (List.range' 1 255) := by
  apply List.perm_iff_count.mpr
  intro n
  rw [cache_key_count,cache_contents,List.count_range']
  split
  · rename_i h
    rw [ite_eq_left (by exact ⟨n-1,by omega,by omega⟩)];rfl
  · rename_i h
    rw [ite_eq_right (by rintro ⟨i,hi,e⟩;omega)];rfl

theorem cache_write_count (k : Key) : (cacheWrites k).length = 255 := by
  have e := (cache_permutation k).length_eq
  rw [cacheKeys,List.length_map,List.length_range'] at e
  exact e

end Blincs.Direct
#print axioms Blincs.Direct.cache_key_count
#print axioms Blincs.Direct.cache_permutation
#print axioms Blincs.Direct.cache_write_count
#print axioms Blincs.Direct.slot_unique
#print axioms Blincs.Direct.cache_index
#print axioms Blincs.Direct.schedule_at
#print axioms Blincs.Direct.schedule_outside
#print axioms Blincs.Direct.decode_compact
#print axioms Blincs.Direct.cache_contents
