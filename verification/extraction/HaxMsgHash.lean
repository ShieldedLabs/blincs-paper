import HaxMsgProducer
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

variable {U M : Type}

def messageHash (k : Input) (bs : List U8) := inputOf (digest (bytesOf k) (nativeBytes bs))

theorem hash_message_with_correct (g : MessageProducer U M) (u : U) (k : Input)
    (bs : List U8) (em : Emits g u bs) :
    hash_message_with g k u =
      ok (core.result.Result.Ok (messageHash k bs,un64 bs.length)) := by
  obtain ⟨b,back,call,size,primary,none⟩ := em.2 k none
  simp only [hash_message_with,blake3_servil_core.initialize,bind_ok,Hasher.new,
    Sink.new,Aeneas.Std.uncurry]
  unfold startSink at call
  simp only [Option.map_none] at call none
  erw [call,bind_ok]
  simp only [bind_ok,Aeneas.Std.uncurry,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,none,primary,size,Hasher.finalize,Hash.as_bytes]
  rfl

theorem export_hash_correct (g : MessageProducer U M) (u : U) (k : Input)
    (bs : List U8) (em : Emits g u bs) :
    blincs_verify.__internal.hash_message_with g k u =
      ok (core.result.Result.Ok (messageHash k bs,un64 bs.length)) := by
  rw [blincs_verify.__internal.hash_message_with,hash_message_with_correct g u k bs em]

theorem hash_message_with_recheck_correct (g : MessageProducer U M) (u : U) (k salt : Input)
    (bs : List U8) (em : Emits g u bs) :
    blincs_verify.__internal.hash_message_with_recheck g k salt u =
      ok (core.result.Result.Ok {
        digest := messageHash k bs
        recheck_salt := messageHash salt bs
        total_bytes := un64 bs.length }) := by
  obtain ⟨b,back,call,size,primary,second⟩ := em.2 k (some salt)
  simp only [blincs_verify.__internal.hash_message_with_recheck,blake3_servil_core.initialize,bind_ok,Hasher.new,
    Sink.new,Aeneas.Std.uncurry]
  unfold startSink at call
  simp only [Option.map_some] at call second
  erw [call,bind_ok]
  simp only [bind_ok,Aeneas.Std.uncurry,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,second,primary,size,Hasher.finalize,Hash.as_bytes]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.hash_message_with_correct
#print axioms Blincs.Direct.export_hash_correct
#print axioms Blincs.Direct.hash_message_with_recheck_correct
