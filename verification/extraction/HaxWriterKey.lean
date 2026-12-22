import HaxWriterSlots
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

def ExactWrites (k : Key) (xs : List CacheCall) :=
  xs.length = 255 ∧ (cacheKeys xs).Perm (List.range' 1 255) ∧
    ∀ i, cacheAt i xs =
      if 1 ≤ i ∧ i < 256 then [shortOf (Cache.heap (Cache.hash k) (Cache.tip k) i)] else []

theorem exact_writes (k : Key) : ExactWrites k (cacheWrites k) :=
  ⟨cache_write_count k,cache_permutation k,cache_contents k⟩

theorem from_seed_with_cache_writer_correct (w : CacheWriter S) (x : Buf 64#usize) (s : S) :
    let k := Entropy.unpack (seedBytes x)
    ∃ id, from_seed_with_cache_writer w x s =
      callList w (cacheWrites k) s (CompactSignet.mk x (secretOf k) id) ∧
      nativeBytes id.bytes.val = keyGen k ∧ ExactWrites k (cacheWrites k) := by
  let k := Entropy.unpack (seedBytes x)
  obtain ⟨id,e,g⟩ := writer_run w x s
  rw [writer_events w (topEvents k) (top_events_valid k)] at e
  exact ⟨id,e,g,exact_writes k⟩

theorem from_seed_with_cache_writer_core_correct (w : CacheWriter S) (x : Buf 64#usize) (s : S) :
    let k := Entropy.unpack (seedBytes x)
    ∃ id, from_seed_with_cache_writer_core w x s =
      callList w (cacheWrites k) s (CompactSignet.mk x (secretOf k) id) ∧
      nativeBytes id.bytes.val = keyGen k ∧ ExactWrites k (cacheWrites k) := by
  rw [writer_modes]
  exact from_seed_with_cache_writer_correct w x s

def AcceptsCache (w : CacheWriter S) := ∀ s r, ∃ t, w.call_mut s r = ok ((),t)

theorem calls_complete {A : Type} (w : CacheWriter S) (hw : AcceptsCache w)
    (xs : List CacheCall) (s : S) (v : A) : callList w xs s v = ok v := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨t,q⟩ := hw s e
    rw [callList,q]
    erw [bind_ok]
    exact ih t

theorem keygen_complete (w : CacheWriter S) (hw : AcceptsCache w) (x : Buf 64#usize) (s : S) :
    let k := Entropy.unpack (seedBytes x)
    ∃ id, from_seed_with_cache_writer w x s = ok (CompactSignet.mk x (secretOf k) id) ∧
      nativeBytes id.bytes.val = keyGen k := by
  obtain ⟨id,e,g,_⟩ := from_seed_with_cache_writer_correct w x s
  rw [calls_complete w hw] at e
  exact ⟨id,e,g⟩

theorem from_seed_correct (x : Buf 64#usize) :
    let k := Entropy.unpack (seedBytes x)
    ∃ id, from_seed x = ok (CompactSignet.mk x (secretOf k) id) ∧
      nativeBytes id.bytes.val = keyGen k := by
  have h : AcceptsCache noCache := fun s r => ⟨s,no_cache_ok s r⟩
  rw [from_seed]
  exact keygen_complete noCache h x ()

theorem from_seed_core_correct (x : Buf 64#usize) :
    let k := Entropy.unpack (seedBytes x)
    ∃ id, from_seed_core x = ok (CompactSignet.mk x (secretOf k) id) ∧
      nativeBytes id.bytes.val = keyGen k := by
  rw [compact_seed_modes];exact from_seed_correct x

theorem compact_seed_correct (v : CompactSignet) : CompactSignet.impl.seed v = ok v.seed := rfl
theorem compact_id_correct (v : CompactSignet) : CompactSignet.impl.id v = ok v.id := rfl

end Blincs.Direct
#print axioms Blincs.Direct.exact_writes
#print axioms Blincs.Direct.from_seed_with_cache_writer_correct
#print axioms Blincs.Direct.from_seed_with_cache_writer_core_correct
#print axioms Blincs.Direct.calls_complete
#print axioms Blincs.Direct.keygen_complete
#print axioms Blincs.Direct.from_seed_correct
#print axioms Blincs.Direct.from_seed_core_correct
#print axioms Blincs.Direct.compact_seed_correct
#print axioms Blincs.Direct.compact_id_correct
