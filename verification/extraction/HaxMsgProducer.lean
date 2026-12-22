import HaxMsgFeed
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


abbrev MessageProducer (S E : Type) := Producer S Sink (core.result.Result Unit E)

def startSink (k : Input) (second : Option Input) : Sink :=
  ⟨⟨k,[]⟩,Option.map (fun key => ⟨key,[]⟩) second,0#u64⟩

noncomputable def chunkProducer (E : Type) : MessageProducer MessageChunks E :=
  ⟨fun xs a => do
    let (b,back) ← updates a xs
    ok (core.result.Result.Ok (),b,back)⟩

/-- A successful producer supplies its byte sequence once. This contract
    includes both counters and all write-back values visible to the caller. -/
def Emits (g : MessageProducer S E) (u : S) (bs : List U8) : Prop :=
  bs.length < 2^64 ∧ ∀ k second,
    let a := startSink k second
    ∃ b back, g.call_once u a = ok (core.result.Result.Ok (),b,back) ∧
      b.total_bytes = un64 bs.length ∧
      (back b).hasher = ⟨k,bs⟩ ∧
      (back b).recheck_hasher = Option.map (fun key => ⟨key,bs⟩) second

def Rejects (g : MessageProducer S E) (u : S) (k : Input) (second : Option Input) (e : E) : Prop :=
  ∃ b back, g.call_once u (startSink k second) = ok (core.result.Result.Err e,b,back)

theorem chunk_emits (E : Type) (xs : MessageChunks) (size : (messageBytes xs).length < 2^64) :
    Emits (chunkProducer E) xs (messageBytes xs) := by
  refine ⟨size,?_⟩
  intro k second
  let a := startSink k second
  obtain ⟨back,run,release⟩ := updates_correct a xs (by
    change 0 + _ < _
    rw [Nat.zero_add]
    exact size)
  let b := advanceSink a (messageBytes xs)
  have same : Option.isSome b.recheck_hasher = Option.isSome a.recheck_hasher := by
    simp [b,advanceSink]
  refine ⟨b,back,?_,?_,?_,?_⟩
  · change Aeneas.Std.bind (updates a xs)
      (fun p => ok (core.result.Result.Ok (),p.1,p.2)) = _
    rw [run,bind_ok]
  · change num .U64 (0+_) = _
    rw [Nat.zero_add]
  · rw [release b same]
    rfl
  · rw [release b same]
    cases second <;> rfl

noncomputable def errorProducer (E : Type) : MessageProducer E E :=
  ⟨fun e a => ok (core.result.Result.Err e,a,id)⟩

theorem error_rejects (E : Type) (e : E) (k : Input) (second : Option Input) :
    Rejects (errorProducer E) e k second e :=
  ⟨_,_,rfl⟩

end Blincs.Direct
#print axioms Blincs.Direct.chunk_emits
#print axioms Blincs.Direct.error_rejects
