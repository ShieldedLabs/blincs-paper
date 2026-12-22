import HaxWriterLoop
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

theorem writer_prefix (w : CacheWriter S) (k : Key) (s : S) (i : Nat) (hi : i ≤ 16384) :
    writerAt w k 0 s =
      writeTrace (writerNode w) (topState k i).events s (writerAt w k i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [ih (by omega),top_append,trace_append]
    congr 1
    funext u
    exact writer_next w k i u hi

theorem trace_ignore {A : Type} (w : WriteNode S) (es : List Emission) (s : S) (v : A) :
    writeTrace w es s (fun _ => ok v) = withVisits w es s v := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp only [writeTrace,withVisits,ih]

theorem writer_all (w : CacheWriter S) (k : Key) (s : S) :
    writerAt w k 0 s = withVisits (writerNode w) (topEvents k) s (topState k 16384).state := by
  have e : writerAt w k 16384 = fun _ => ok (topState k 16384).state :=
    funext (writer_stop w k)
  rw [writer_prefix w k s 16384 le_rfl,e,trace_ignore]
  rfl

theorem top_state_root (k : Key) :
    (topState k 16384).state.root = shortOf (Cache.top k) := by
  have g : nodeOf (topState k 16384).state.root = Cache.top k := by
    exact built_root (H:=14#usize) _ _ _ (top_contract k) (by simp) _
  exact (short_inverse _).symm.trans (congrArg shortOf g)

theorem writer_start (w : CacheWriter S) (k : Key) (s : S) :
    from_seed_with_cache_writer_loop w ⟨0#usize,us 16384⟩ s (secretOf k) (engineFor k.publicSeed)
      ⟨Array.repeat 14#usize emptyNode,emptyNode⟩ =
    withVisits (writerNode w) (topEvents k) s (topState k 16384).state := by
  have z : 0#usize = us 0 := by
    apply UScalar.eq_of_val_eq;rw [usval _ (by decide)];simp
  rw [z]
  exact writer_all w k s

theorem writer_run (w : CacheWriter S) (x : Buf 64#usize) (s : S) :
    let k := Entropy.unpack (seedBytes x)
    ∃ id, from_seed_with_cache_writer w x s =
      withVisits (writerNode w) (topEvents k) s (CompactSignet.mk x (secretOf k) id) ∧
      nativeBytes id.bytes.val = keyGen k := by
  let k := Entropy.unpack (seedBytes x)
  obtain ⟨id,out,val⟩ := key_id k
  refine ⟨id,?_,val⟩
  have seed : SecretKey.from_keypair_seed x = ok (secretOf k,inputOf k.publicSeed) :=
    from_keypair_seed_correct x
  simp only [from_seed_with_cache_writer,ensure_init_correct,seed,bind_ok,Aeneas.Std.uncurry,
    new_correct,input_value,stack_new_correct,top_count,writer_start]
  apply visits_bind
  simp only [stack_root_correct,bind_ok,top_state_root,out]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.writer_prefix
#print axioms Blincs.Direct.trace_ignore
#print axioms Blincs.Direct.writer_all
#print axioms Blincs.Direct.top_state_root
#print axioms Blincs.Direct.writer_start
#print axioms Blincs.Direct.writer_run
