import HaxWriterKey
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

theorem from_seed_and_root_correct (x : Buf 64#usize) (r : ShortBlock) :
    let k := Entropy.unpack (seedBytes x)
    ∃ id, from_seed_and_root x r = ok (CompactSignet.mk x (secretOf k) id) ∧
      nativeBytes id.bytes.val = concreteEncVK (k.publicSeed,nodeOf r) ∧
      (nativeBytes id.bytes.val = keyGen k ↔ nodeOf r = Cache.top k) := by
  let k := Entropy.unpack (seedBytes x)
  obtain ⟨id,e,g⟩ := from_parts_correct (inputOf k.publicSeed) r
  rw [input_value] at g
  have seed : SecretKey.from_keypair_seed x = ok (secretOf k,inputOf k.publicSeed) :=
    from_keypair_seed_correct x
  refine ⟨id,?_,g,?_⟩
  · simp only [from_seed_and_root,ensure_init_correct,seed,bind_ok,Aeneas.Std.uncurry,e]
    rfl
  · change nativeBytes id.bytes.val = keyGen k ↔ nodeOf r = Cache.top k
    rw [g,← Cache.key_ok]
    constructor
    · intro he
      apply Subtype.ext
      change k.publicSeed.val ++ (nodeOf r).val = k.publicSeed.val ++ (Cache.top k).val at he
      exact List.append_cancel_left he
    · intro he;rw [he]

theorem from_seed_and_root_core_correct (x : Buf 64#usize) (r : ShortBlock) :
    let k := Entropy.unpack (seedBytes x)
    ∃ id, from_seed_and_root_core x r = ok (CompactSignet.mk x (secretOf k) id) ∧
      nativeBytes id.bytes.val = concreteEncVK (k.publicSeed,nodeOf r) ∧
      (nativeBytes id.bytes.val = keyGen k ↔ nodeOf r = Cache.top k) := by
  rw [compact_restore_modes];exact from_seed_and_root_correct x r

theorem id_ext (x y : SignetId) (h : nativeBytes x.bytes.val = nativeBytes y.bytes.val) : x = y := by
  have eq := congrArg (List.map rustByte) h
  rw [rust_native,rust_native] at eq
  cases x;cases y
  congr 1
  apply Aeneas.Std.Array.ext;exact eq

theorem restored_key (x : Buf 64#usize) (r : ShortBlock)
    (hr : nodeOf r = Cache.top (Entropy.unpack (seedBytes x))) :
    from_seed_and_root x r = from_seed x := by
  obtain ⟨v,e,_,eq⟩ := from_seed_and_root_correct x r
  obtain ⟨u,g,key⟩ := from_seed_correct x
  rw [e,g,id_ext v u ((eq.mpr hr).trans key.symm)]

def readWrites (k : Key) (i : Nat) :=
  nodeOf ((cacheAt i (cacheWrites k)).head?.getD emptyNode)

theorem writes_valid (k : Key) : Cache.Valid 7 (Cache.hash k) (Cache.tip k) (readWrites k) := by
  intro h i lo hi hu
  have r := schedule_at (topEvents k) (top_events_valid k) h i lo hi hu
  rw [readWrites,cacheWrites,r,top_once k h i hi hu]
  simp only [List.map_cons,List.map_nil,List.head?_cons,Option.getD_some,short_value]

theorem restore_slot_one (x : Buf 64#usize) :
    let k := Entropy.unpack (seedBytes x)
    ∃ r, cacheAt 1 (cacheWrites k) = [r] ∧ from_seed_and_root x r = from_seed x := by
  let k := Entropy.unpack (seedBytes x)
  have g := schedule_at (topEvents k) (top_events_valid k) 14 0 (by decide) le_rfl (by decide)
  rw [top_once k 14 0 le_rfl (by decide)] at g
  refine ⟨shortOf (Cache.top k),g,restored_key x _ (short_value _)⟩

/-- The writer supplies a valid cache to the reference cached signer. -/
theorem keygen_cached_sign (x : Buf 64#usize) (w : CacheWriter S) (hw : AcceptsCache w)
    (s : S) (opt : Seed) (m : Capped.Msg) :
    let k := Entropy.unpack (seedBytes x)
    ∃ id, from_seed_with_cache_writer w x s = ok (CompactSignet.mk x (secretOf k) id) ∧
      Cache.cachedSign k opt m (Cache.compact (Cache.hash k) (Cache.tip k)
        (readWrites k) (Cache.top k)) = some (sign k opt m) ∧
      verify (nativeBytes id.bytes.val) m (sign k opt m) = true := by
  obtain ⟨id,e,g⟩ := keygen_complete w hw x s
  exact ⟨id,e,Cache.compact_bytes _ opt m _ (writes_valid _),by rw [g,sign_verify]⟩

end Blincs.Direct
#print axioms Blincs.Direct.from_seed_and_root_correct
#print axioms Blincs.Direct.from_seed_and_root_core_correct
#print axioms Blincs.Direct.id_ext
#print axioms Blincs.Direct.restored_key
#print axioms Blincs.Direct.writes_valid
#print axioms Blincs.Direct.restore_slot_one
#print axioms Blincs.Direct.keygen_cached_sign
