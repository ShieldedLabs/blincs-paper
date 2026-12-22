import HaxMsgPush
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
open blake3_servil_core.incremental


abbrev MessageChunks := List (Slice U8)
def messageBytes (xs : MessageChunks) := xs.flatMap fun x => x.val

/-- A producer that uses the public update operation for each supplied
    slice, retaining its backward function until the borrow is released. -/
noncomputable def updates : Sink → MessageChunks → RustM (Sink × (Sink → Sink))
  | a,[] => ok (a,fun v => {v with total_bytes := a.total_bytes})
  | a,x::xs => do
    let (b,back) ← Sink.update a x
    let (u,k) ← updates b xs
    ok (u,fun v => back (k v))

theorem sink_empty (a : Sink) : advanceSink a [] = a := by
  cases a with
  | mk h b n =>
    cases b <;> simp [advanceSink,hasher_nil] <;> exact (num_same n _ rfl).symm

theorem sink_join (a : Sink) (x y : List U8) (h : a.total_bytes.val+x.length < 2^64) :
    advanceSink (advanceSink a x) y = advanceSink a (x++y) := by
  have cv := num_val .U64 (a.total_bytes.val+x.length) h
  cases a with
  | mk ah b n =>
    cases b <;> simp only [advanceSink,hasher_append,Option.map_none,Option.map_some,List.length_append,
      ← Nat.add_assoc] <;> rw [cv]

theorem sink_back_ok (a z : Sink) (xs : List U8)
    (same : Option.isSome z.recheck_hasher = Option.isSome a.recheck_hasher) :
    sinkBack a (advanceSink a xs) z = {z with total_bytes := a.total_bytes} := by
  rcases a with ⟨_,b,_⟩
  rcases z with ⟨_,c,_⟩
  cases b <;> cases c <;> first | rfl | contradiction

theorem updates_correct (a : Sink) (xs : MessageChunks)
    (h : a.total_bytes.val+(messageBytes xs).length < 2^64) :
    ∃ back, updates a xs = ok (advanceSink a (messageBytes xs),back) ∧
      ∀ z : Sink, Option.isSome z.recheck_hasher = Option.isSome a.recheck_hasher →
        back z = {z with total_bytes := a.total_bytes} := by
  induction xs generalizing a with
  | nil =>
    change ∃ back, updates a [] = ok (advanceSink a [],back) ∧ _
    rw [sink_empty,updates]
    exact ⟨_,rfl,fun _ _ => rfl⟩
  | cons x xs ih =>
    have eq : messageBytes (x::xs) = x.val ++ messageBytes xs := List.flatMap_cons
    rw [eq,List.length_append] at h
    have lim : a.total_bytes.val+x.val.length < 2^64 := by omega
    let b := advanceSink a x.val
    have count : b.total_bytes.val = a.total_bytes.val+x.val.length := num_val _ _ lim
    have same : Option.isSome b.recheck_hasher = Option.isSome a.recheck_hasher := by
      simp [b,advanceSink]
    obtain ⟨f,e,k⟩ := ih b (by omega)
    refine ⟨fun v => sinkBack a b (f v),?_,?_⟩
    · rw [updates,eq,sink_update_correct,sinkResult,ite_eq_left lim,← sink_join a _ _ lim]
      simp only [bind_ok,Aeneas.Std.uncurry]
      erw [e,bind_ok]
      rfl
    · intro z hz
      dsimp only
      rw [k z (hz.trans same.symm)]
      exact sink_back_ok a {z with total_bytes := b.total_bytes} _ hz

end Blincs.Direct
#print axioms Blincs.Direct.sink_empty
#print axioms Blincs.Direct.sink_join
#print axioms Blincs.Direct.sink_back_ok
#print axioms Blincs.Direct.updates_correct
