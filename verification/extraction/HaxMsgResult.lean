import HaxMsgHash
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


theorem hash_message_failed (g : MessageProducer S E) (u : S) (k : Input)
    (e : E) (err : Rejects g u k none e) :
    hash_message_with g k u = ok (core.result.Result.Err e) := by
  obtain ⟨b,bk,call⟩ := err
  simp only [hash_message_with,blake3_servil_core.initialize,bind_ok,Hasher.new,
    Sink.new,Aeneas.Std.uncurry]
  unfold startSink at call
  simp only [Option.map_none] at call
  erw [call,bind_ok]
  simp only [bind_ok,Aeneas.Std.uncurry,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

theorem recheck_failed (g : MessageProducer S E) (u : S) (k salt : Input)
    (e : E) (err : Rejects g u k (some salt) e) :
    blincs_verify.__internal.hash_message_with_recheck g k salt u =
      ok (core.result.Result.Err e) := by
  obtain ⟨b,bk,call⟩ := err
  simp only [blincs_verify.__internal.hash_message_with_recheck,blake3_servil_core.initialize,bind_ok,Hasher.new,
    Sink.new,Aeneas.Std.uncurry]
  unfold startSink at call
  simp only [Option.map_some] at call
  erw [call,bind_ok]
  simp only [bind_ok,Aeneas.Std.uncurry,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

/-- Repartitioning between passes preserves the length and recheck digest. -/
theorem rust_recheck (k salt : Input) (xs ys : MessageChunks) (eq : messageBytes xs = messageBytes ys)
    (h : (messageBytes xs).length < 2^64) :
    ∃ d n out, blincs_verify.__internal.hash_message_with (chunkProducer Unit) salt xs =
        ok (core.result.Result.Ok (d,n)) ∧
      blincs_verify.__internal.hash_message_with_recheck (chunkProducer Unit) k salt ys =
        ok (core.result.Result.Ok out) ∧ out.recheck_salt = d ∧ out.total_bytes = n ∧
      out.digest = messageHash k (messageBytes xs) ∧ n.val = (messageBytes xs).length := by
  rw [export_hash_correct _ _ _ _ (chunk_emits Unit xs h),
    hash_message_with_recheck_correct _ _ _ _ _ (chunk_emits Unit ys (by rw [← eq];exact h)),← eq]
  exact ⟨_,_,_,rfl,rfl,rfl,rfl,rfl,num_val _ _ h⟩

end Blincs.Direct
#print axioms Blincs.Direct.hash_message_failed
#print axioms Blincs.Direct.recheck_failed
#print axioms Blincs.Direct.rust_recheck
