import HaxWriterRun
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

abbrev CacheCall := Usize × ShortBlock

def ValidTop (e : Emission) :=
  e.1.val ≤ 14 ∧ e.2.1.val < 2^(14-e.1.val)

theorem top_events_valid (k : Key) (e : Emission) (he : e ∈ topEvents k) : ValidTop e := by
  obtain ⟨lim,hi⟩ := (built_order (H:=14#usize) k.publicSeed upperCtr (Cache.tip k)
    16384 (by simp) (by simp)).2 e he
  change e.1.val ≤ 14 at hi
  change (e.2.1.val+1)*2^e.1.val ≤ 2^14 at lim
  have eq : 2^14 = 2^(14-e.1.val)*2^e.1.val := by rw [← Nat.pow_add,Nat.sub_add_cancel hi]
  rw [eq] at lim
  exact ⟨hi,Nat.le_of_mul_le_mul_right lim (Nat.two_pow_pos _)⟩

def cacheSchedule : List Emission → List CacheCall
  | [] => []
  | (h,i,x)::es =>
    if 7 ≤ h.val then (us (Cache.slot h.val i.val),x)::cacheSchedule es else cacheSchedule es

def cacheWrites (k : Key) := cacheSchedule (topEvents k)

def callList {A : Type} (w : CacheWriter S) : List CacheCall → S → A → RustM A
  | [],_,v => ok v
  | x::xs,s,v => do
    let (_,t) ← w.call_mut s x
    callList w xs t v

theorem slot_as_us (h i : Usize) (hi : h.val ≤ 14) (hu : i.val < 2^(14-h.val)) :
    top_heap_slot h i = ok (us (Cache.slot h.val i.val)) := by
  obtain ⟨u,e,r,_,b,_⟩ := top_heap_slot_correct h i hi hu
  rw [e,← r]
  congr 1
  exact UScalar.eq_of_val_eq (usval _ (by omega)).symm

theorem writer_events {A : Type} (w : CacheWriter S) (es : List Emission)
    (good : ∀ e ∈ es, ValidTop e) (s : S) (v : A) :
    withVisits (writerNode w) es s v = callList w (cacheSchedule es) s v := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨h,i,x⟩
    obtain ⟨hi,hu⟩ := good _ List.mem_cons_self
    have slot := slot_as_us h i hi hu
    have tail := ih (fun e he => good e (List.mem_cons_of_mem _ he))
    have test : (h ≥ 7#usize) ↔ 7 ≤ h.val := by rfl
    rw [withVisits,cacheSchedule]
    simp only [writerNode,from_seed_with_cache_writer.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared2ArrayU816Tuple,from_seed_with_cache_writer.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeUsizeShared2ArrayU816Tuple.call_mut,
      Aeneas.Std.uncurry,COMPACT_CACHE_MIN_H,test] at tail ⊢
    split
    · simp only [slot,bind_ok,callList]
      erw [Aeneas.Std.bind_assoc,Aeneas.Std.bind_assoc]
      congr 1
      funext y
      rcases y with ⟨_,t⟩
      erw [bind_ok,bind_ok]
      exact tail t
    · erw [bind_ok,bind_ok]
      exact tail s

end Blincs.Direct
#print axioms Blincs.Direct.top_events_valid
#print axioms Blincs.Direct.slot_as_us
#print axioms Blincs.Direct.writer_events
