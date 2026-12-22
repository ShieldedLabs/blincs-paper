import HaxPartition
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets
open SlincsV2S1 SlincsV2Prob Sample

theorem tagged_map {α β : Type} (f : α → β) (v : Nat) (xs : List α) (ds : List Nat) :
    (tagged v xs ds).map f = tagged v (xs.map f) ds := by
  induction xs generalizing ds with
  | nil => simp [tagged]
  | cons x xs ih =>
    cases ds with
    | nil => simp [tagged]
    | cons d ds => by_cases h : d=v <;> simp [tagged,h,ih]

theorem channels_val :
    (channels 0 64).map UScalar.val = List.range 64 := by
  rw [channels,List.map_map,← List.range_eq_range']
  apply List.ext_getElem (by rw [List.length_map])
  intro i _ hi
  rw [List.getElem_map,List.getElem_range]
  rw [List.length_range] at hi
  exact num_val _ _ (show i < 2^8 by omega)

theorem ordered_val (ds : List Nat) :
    (byValue (channels 0 64) ds).map UScalar.val = byValue (List.range 64) ds := by
  simp only [byValue,List.map_append,tagged_map,channels_val]

theorem active_result (x : ShortBlock) (d : Nat) (m0 m1 m2 m3 : U64)
    (hm : wots_mt_unrank_masks x = ok (m0,m1,m2,m3))
    (p0 : m0.val = pm0 d) (p1 : m1.val = pm1 d) (p2 : m2.val = pm2 d) (p3 : m3.val = pm3 d) :
    ∃ out, wots_mt_unrank_active x = ok out ∧
      out.val.map UScalar.val = byValue (List.range 64) (wotsMtUnrank d) := by
  have base := order_ok (channels 0 64) d (channel_count _ _)
  rw [← p0,← p1,← p2,← p3] at base
  obtain ⟨len,cap,sorted⟩ := base
  obtain ⟨a,fill,st⟩ := first m0 len (Array.repeat _ 0#u8)
  have inp : a.to_slice.val.take 41 = no m0.val (channels 0 64) := by
    rw [slice_val,← len];exact st
  obtain ⟨out,done,res⟩ := partition_active_buckets_correct _ m1 m2 m3 _ inp cap
  refine ⟨out,?_,?_⟩
  · simp only [wots_mt_unrank_active,hm,bind_ok,Aeneas.Std.uncurry,new_buf,fill,massert,ite_true,
      core.array.Array.as_slice,rust_primitives.slice.array_as_slice,done]
  · rw [res,sorted,ordered_val]

/-- The exact 41 chain indices obtained by the slice verifier are ordered
    by digit 4, 3, 2, 1, with each group in increasing channel order. -/
theorem wots_mt_unrank_active_correct (x : ShortBlock) :
    ∃ out, wots_mt_unrank_active x = ok out ∧
      out.val.map UScalar.val = byValue (List.range 64) (wotsMtBytes (nodeOf x)) := by
  let d := bytes16ToNat (nodeOf x)
  let m := paperMasks d
  exact active_result x d m.1 m.2.1 m.2.2.1 m.2.2.2
    (wots_mt_unrank_masks_correct x) rfl rfl rfl rfl

end Blincs.Direct
#print axioms Blincs.Direct.tagged_map
#print axioms Blincs.Direct.channels_val
#print axioms Blincs.Direct.ordered_val
#print axioms Blincs.Direct.active_result
#print axioms Blincs.Direct.wots_mt_unrank_active_correct
