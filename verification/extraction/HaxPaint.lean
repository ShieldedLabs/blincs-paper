import HaxPoint
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets
open SlincsV2S1

def initialPaint (d : Nat) := defaults (pm0 d) 0 64

def assigned (d : Nat) :=
  let xs := channels 0 64
  let ds := ds0 d
  paint 3#u8 (tagged 3 xs ds)
    (paint 2#u8 (tagged 2 xs ds)
      (paint 1#u8 (tagged 1 xs ds) (initialPaint d)))

theorem assigned_len (d : Nat) : (assigned d).length = 64 := by
  simp only [assigned,paint_length,initialPaint,defaults_len]

theorem has_tag (d j k v : Nat) (h : (ds0 d)[j]? = some k) :
    j ∈ (tagged v (channels 0 64) (ds0 d)).map UScalar.val ↔ k=v := by
  have r := tagged_lookup (ds0 d) v 0 j k h
  rw [(stage0 d).len,Nat.zero_add,← List.range_eq_range'] at r
  rw [tagged_map,channels_val]
  exact r

theorem initial_get (d j k : Nat) (lt : j < 64) (h : (ds0 d)[j]? = some k) :
    (initialPaint d)[j]? = some (if k=0 then 0#u8 else 4#u8) := by
  have bit := bits_lookup _ _ _ _ j k (stage0 d).bits h
  rw [Nat.zero_add] at bit
  simp only [initialPaint,defaults,List.getElem?_map,List.getElem?_range' lt,Nat.one_mul,
    Nat.zero_add,Option.map_some,defaultDigit,bit,decide_eq_true_eq]

theorem assigned_get (d j k : Nat) (lt : j < 64) (h : (ds0 d)[j]? = some k) (hk : k ≤ 4) :
    (assigned d)[j]? = some (un8 k) := by
  have v : (initialPaint d).length = 64 := defaults_len _ _ _
  dsimp only [assigned]
  rw [paint_get _ _ _ j (by rw [paint_length,paint_length,v];exact lt),
      paint_get _ _ _ j (by rw [paint_length,v];exact lt),
      paint_get _ _ _ j (by rw [v];exact lt),initial_get d j k lt h]
  simp only [has_tag d j k _ h]
  have small : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem assigned_ok (d : Nat) :
    (assigned d).map UScalar.val = wotsMtUnrank d := by
  rw [← all_digits]
  apply List.ext_getElem (by rw [List.length_map,assigned_len,(stage0 d).len])
  intro j h1 h2
  rw [List.getElem_map]
  have e := List.getElem?_eq_getElem h2
  have v := (wotsMtUnrank_props d).2.1
  rw [← all_digits] at v
  have hk := v _ (List.getElem_mem h2)
  obtain ⟨_,g⟩ := List.getElem?_eq_some_iff.mp (assigned_get d j _ (by rw [(stage0 d).len] at h2;exact h2) e hk)
  rw [g]
  exact num_val _ _ (show _ < 2^8 by omega)

def overwritten (m0 m1 m2 m3 : Nat) : List U8 :=
  let x1 := no m0 (channels 0 64)
  let x2 := no m1 x1
  let x3 := no m2 x2
  paint 3#u8 (yes m3 x3) (paint 2#u8 (yes m2 x2)
    (paint 1#u8 (yes m1 x1) (defaults m0 0 64)))

theorem overwrite_ok (d : Nat) :
    (overwritten (pm0 d) (pm1 d) (pm2 d) (pm3 d)).map UScalar.val = wotsMtUnrank d := by
  obtain ⟨_,_,l0,t0⟩ := (stage0 d).cut _ (channel_count 0 64)
  obtain ⟨s1,_,l1,t1⟩ := (stage1 d).cut _ l0
  obtain ⟨s2,_,l2,t2⟩ := (stage2 d).cut _ l1
  obtain ⟨s3,_,_,_⟩ := (stage3 d).cut _ l2
  dsimp only [overwritten,yes,no]
  rw [s1,s2,s3,t2 3 (by decide),t1 3 (by decide),t0 3 (by decide),
    t1 2 (by decide),t0 2 (by decide),t0 1 (by decide)]
  exact assigned_ok d

end Blincs.Direct
#print axioms Blincs.Direct.assigned_len
#print axioms Blincs.Direct.has_tag
#print axioms Blincs.Direct.initial_get
#print axioms Blincs.Direct.assigned_get
#print axioms Blincs.Direct.assigned_ok
#print axioms Blincs.Direct.overwrite_ok
