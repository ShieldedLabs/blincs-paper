import HaxStackAuth
import HaxKeyInputs
import HaxHeap
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes
open ControlFlow
variable {S : Type}

def topEvents (k : Key) :=
  (built k.publicSeed (htAddress 2#u8 0#u32 0) 14#usize (Cache.tip k) 16384).events

def fromEvents (k : Key) (base i : Nat) :=
  let h := 14-i.log2
  let u := i-2^i.log2
  if base ≤ h then (valuesAt h u (topEvents k)).head?.getD suite.defNode else suite.defNode

theorem top_once (k : Key) (h u : Nat) (hh : h ≤ 14) (hu : u < 2^(14-h)) :
    valuesAt h u (topEvents k) = [merkleBuild (Cache.hash k) (Cache.tip k) h u] :=
  complete_once (H:=14#usize) _ _ _ (top_contract k) (by simp) _ h u hh hu

theorem from_events_valid (k : Key) (base : Nat) :
    Cache.Valid base (Cache.hash k) (Cache.tip k) (fromEvents k base) := by
  intro h u lo hi hu
  unfold fromEvents
  simp only [(Cache.slot_decode hi hu).1,(Cache.slot_decode hi hu).2,lo,↓reduceIte,
    top_once k h u hi hu,List.head?_cons,Option.getD_some]

theorem top_cache_call (k : Key) (h u : Usize) (lo : 7 ≤ h.val) (hi : h.val ≤ 14)
    (hu : u.val < 2^(14-h.val)) :
    ∃ q, top_heap_slot h u = ok q ∧ 1 ≤ q.val ∧ q.val < 256 ∧
      valuesAt h.val u.val (topEvents k) = [fromEvents k 7 q.val] ∧
      fromEvents k 7 q.val = merkleBuild (Cache.hash k) (Cache.tip k) h.val u.val := by
  obtain ⟨q,e,v,_⟩ := top_heap_slot_correct h u hi hu
  have b := Cache.slot_bounds lo hi hu
  refine ⟨q,e,by rw [v];exact b.1,by rw [v];exact b.2,?_⟩
  rw [v,from_events_valid k 7 h.val u.val lo hi hu,top_once k _ _ hi hu]
  exact ⟨rfl,rfl⟩

theorem cached_from_stack (k : Key) (opt : Seed) (m : Capped.Msg) :
    Cache.cachedSign k opt m (Cache.compact (Cache.hash k) (Cache.tip k)
      (fromEvents k 7) (Cache.top k)) = some (sign k opt m) ∧
    Cache.cachedSign k opt m (Cache.host (Cache.hash k)
      (fromEvents k 0) (Cache.top k)) = some (sign k opt m) :=
  ⟨Cache.compact_bytes k opt m _ (from_events_valid k 7),
   Cache.host_bytes k opt m _ (from_events_valid k 0)⟩

theorem translated_top (k : Key) (w : WriteNode S) (hw : Responds w) (s : Nat → S) :
    ∃ m r, drive k.publicSeed (htAddress 2#u8 0#u32 0) 14#usize (Cache.tip k) w s 16384 = ok m ∧
      MerkleStack.impl.root m = ok r ∧ nodeOf r = Cache.top k :=
  drive_root _ _ _ 14#usize (top_contract k) (by simp) (by simp) _ w hw s

/-- Translated byte constructors and stack, with explicit reference WOTS
    leaves. The outer iteration is a Lean driver. -/
theorem stack_keygen (x : Buf 64#usize) (w : WriteNode S) (hw : Responds w) (s : Nat → S) :
    let k := Entropy.unpack (seedBytes x)
    ∃ sk p m r id,
      SecretKey.from_keypair_seed x = ok (sk,p) ∧
      HashEngine.new p Dispatch.OnCore = ok (engineFor k.publicSeed) ∧
      drive k.publicSeed (htAddress 2#u8 0#u32 0) 14#usize (Cache.tip k) w s 16384 = ok m ∧
      MerkleStack.impl.root m = ok r ∧ SignetId.from_parts p r = ok id ∧
      nativeBytes id.bytes.val = keyGen k := by
  let k := Entropy.unpack (seedBytes x)
  obtain ⟨m,r,e,b,h⟩ := translated_top k w hw s
  obtain ⟨id,y,z⟩ := from_parts_correct (inputOf k.publicSeed) r
  refine ⟨_,_,m,r,id,from_keypair_seed_correct x,?_,e,b,y,?_⟩
  · rw [new_correct,input_value]
  · rw [z,input_value,h,Cache.key_ok]

end Blincs.Direct
#print axioms Blincs.Direct.top_once
#print axioms Blincs.Direct.from_events_valid
#print axioms Blincs.Direct.top_cache_call
#print axioms Blincs.Direct.cached_from_stack
#print axioms Blincs.Direct.translated_top
#print axioms Blincs.Direct.stack_keygen
