import HaxStackOrder
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes

def valuesAt (h i : Nat) : List Emission → List Node
  | [] => []
  | e::es => if e.1.val = h ∧ e.2.1.val = i then nodeOf e.2.2 :: valuesAt h i es
             else valuesAt h i es

theorem skipped_nodes (h i : Nat) (es : List Emission) (prev : Option Node)
    (miss : ∀ e ∈ es, ¬ (e.1.val = h ∧ e.2.1.val = i)) :
    valuesAt h i es = [] ∧ replayAt es h i prev = prev := by
  induction es with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    have he := miss e List.mem_cons_self
    simp only [valuesAt,ite_eq_right he,replayAt,List.foldl_cons,writtenAt]
    exact ih fun t m => miss t (List.mem_cons_of_mem _ m)

theorem unique_writes (h i : Nat) (es : List Emission) (order : es.Pairwise earlier) :
    valuesAt h i es = (replayAt es h i none).toList := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    by_cases yes : e.1.val = h ∧ e.2.1.val = i
    · have miss : ∀ t ∈ es, ¬ (t.1.val = h ∧ t.2.1.val = i) := by
        intro t m ht
        have lt := head t m
        simp only [earlier,completed,yes.1,yes.2,ht.1,ht.2,lt_self_iff_false,and_false,or_self] at lt
      obtain ⟨a,b⟩ := skipped_nodes h i es (some (nodeOf e.2.2)) miss
      rw [valuesAt,ite_eq_left yes,a]
      change _ = (replayAt es h i (writtenAt h i none e)).toList
      rw [writtenAt,ite_eq_left yes,b];rfl
    · rw [valuesAt,ite_eq_right yes]
      change _ = (replayAt es h i (writtenAt h i none e)).toList
      rw [writtenAt,ite_eq_right yes,ih tail]

variable {H : Usize}

theorem emitted_once (p : Seed) (a : Address) (f : Cache.Hash Node)
    (contract : ParentContract p a f H.val) (limit : H.val ≤ 16)
    (leaf : Nat → Node) (k : Nat) (hk : k ≤ 2^H.val) (h u : Nat) (hh : h ≤ H.val) :
    valuesAt h u (built p a H leaf k).events =
      if u < k / 2^h then [merkleBuild f leaf h u] else [] := by
  rw [unique_writes _ _ _ (built_order p a leaf k hk limit).1,built_prefix p a f contract limit leaf k hk h u hh]
  split <;> rfl

theorem complete_once (p : Seed) (a : Address) (f : Cache.Hash Node)
    (contract : ParentContract p a f H.val) (limit : H.val ≤ 16)
    (leaf : Nat → Node) (h u : Nat) (hh : h ≤ H.val) (hu : u < 2^(H.val-h)) :
    valuesAt h u (built p a H leaf (2^H.val)).events = [merkleBuild f leaf h u] := by
  rw [emitted_once p a f contract limit leaf _ le_rfl _ _ hh]
  have e : 2^H.val / 2^h = 2^(H.val-h) := by
    have v : 2^H.val = 2^(H.val-h) * 2^h := by rw [← Nat.pow_add,Nat.sub_add_cancel hh]
    rw [v,Nat.mul_div_cancel _ (Nat.two_pow_pos h)]
  rw [e,ite_eq_left hu]

end Blincs.Direct
#print axioms Blincs.Direct.skipped_nodes
#print axioms Blincs.Direct.unique_writes
#print axioms Blincs.Direct.emitted_once
#print axioms Blincs.Direct.complete_once
