import HaxWriterAddress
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

variable {A B : Type}

def writeTrace (w : WriteNode S) : List Emission → S → (S → RustM A) → RustM A
  | [],s,k => k s
  | e::es,s,k => do
    let (_,u) ← w.call_mut s e
    writeTrace w es u k

theorem trace_append (w : WriteNode S) (es fs : List Emission) (s : S) (k : S → RustM A) :
    writeTrace w (es++fs) s k = writeTrace w es s (fun t => writeTrace w fs t k) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append,writeTrace,ih]

theorem trace_bind (w : WriteNode S) (es : List Emission) (s : S) (f : S → B) (k : B → RustM A) :
    (do let b ← visitKeep w es s f; k b) = writeTrace w es s (fun t => k (f t)) := by
  induction es generalizing s with
  | nil => rw [visitKeep,writeTrace];erw [bind_ok]
  | cons e es ih =>
    rw [visitKeep,writeTrace]
    erw [Aeneas.Std.bind_assoc]
    congr 1
    funext x
    rcases x with ⟨_,u⟩
    exact ih u

def topState (k : Key) (i : Nat) := built k.publicSeed upperCtr 14#usize (Cache.tip k) i

def topDelta (k : Key) (i : Nat) :=
  changeStack k.publicSeed upperCtr (topState k i).state (us i) (shortOf (Cache.tip k i))

theorem top_append (k : Key) (i : Nat) :
    (topState k (i+1)).events = (topState k i).events ++ (topDelta k i).events := rfl

noncomputable def writerAt (w : CacheWriter S) (k : Key) (i : Nat) (s : S) :=
  from_seed_with_cache_writer_loop w (rg i 16384) s (secretOf k) (engineFor k.publicSeed)
    (topState k i).state

theorem writer_stop (w : CacheWriter S) (k : Key) (s : S) :
    writerAt w k 16384 s = ok (topState k 16384).state := by
  rw [writerAt,from_seed_with_cache_writer_loop,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [from_seed_with_cache_writer_loop.body]
  have e := range_stop 16384
  unfold nextRange at e
  erw [e,bind_ok]
  simp only [Aeneas.Std.uncurry,bind_ok]

theorem writer_next (w : CacheWriter S) (k : Key) (i : Nat) (s : S) (hi : i < 16384) :
    writerAt w k i s = writeTrace (writerNode w) (topDelta k i).events s (writerAt w k (i+1)) := by
  have ui := usval i (by omega)
  have step := push_borrow_correct k.publicSeed upperCtr (writerCtr w) (writer_ctr w)
    (topState k i).state (us i) (shortOf (Cache.tip k i)) (writerNode w) s
    (by simp) (by simp) (by rw [ui];exact hi)
  rw [writerAt,from_seed_with_cache_writer_loop,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [from_seed_with_cache_writer_loop.body]
  have e := range_more i 16384 hi (by decide)
  unfold nextRange at e
  unfold writerCtr writerNode at step
  erw [e,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  erw [n16 (us i) (by omega),bind_ok,ui,core.result.Result.expect,bind_ok,top_leaf k i hi,
    bind_ok,step]
  erw [Aeneas.Std.bind_assoc,trace_bind]
  congr 1
  funext t
  dsimp only [Aeneas.Std.uncurry]
  erw [bind_ok]
  rfl'

end Blincs.Direct
#print axioms Blincs.Direct.trace_append
#print axioms Blincs.Direct.trace_bind
#print axioms Blincs.Direct.top_append
#print axioms Blincs.Direct.writer_stop
#print axioms Blincs.Direct.writer_next
