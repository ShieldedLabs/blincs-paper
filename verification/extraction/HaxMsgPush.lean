import HaxMsgLoop
import HaxMsgCount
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


def advanceSink (a : Sink) (xs : List U8) : Sink :=
  ⟨a.hasher.add xs, Option.map (fun b : Hasher => b.add xs) a.recheck_hasher, num .U64 (a.total_bytes.val+xs.length)⟩

def sinkBack (start finish : Sink) (arg : Sink) : Sink :=
  ⟨arg.hasher,
    match finish.recheck_hasher with
    | none => none
    | some b => some (match arg.recheck_hasher with | some c => c | _ => b),
    start.total_bytes⟩

def sinkResult (a : Sink) (s : Slice U8) : RustM (Sink × (Sink → Sink)) :=
  if a.total_bytes.val+s.val.length < 2^64 then
    let b := advanceSink a s.val
    ok (b,sinkBack a b)
  else fail .panic

theorem sink_push_correct (a : Sink) (s : Slice U8) : Sink.push a s = sinkResult a s := by
  have l : s.len.val = s.val.length := rfl
  simp only [Sink.push,core.slice.Slice.len,rust_primitives.slice.slice_length,bind_ok,
    usize_to_u64,core.result.Result.ok,core.option.Option.and_then,
    Sink.push.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
    checked_count,l,sinkResult]
  split
  · cases a with
    | mk h b n =>
      cases b <;> simp only [core.option.Option.expect,bind_ok,recheck_chunks,recheck_bytes,
        Aeneas.Std.uncurry,Hasher.update,advanceSink]
      all_goals rfl'
  · simp only [core.option.Option.expect,core.panicking.internal.panic,bind_fail]

theorem sink_update_correct (a : Sink) (s : Slice U8) : Sink.update a s = sinkResult a s := by
  rw [Sink.update,sink_push_correct,sinkResult]
  split
  · cases a with
    | mk h b n =>
      cases b <;> simp only [bind_ok,Aeneas.Std.uncurry,advanceSink,sinkBack]
      all_goals rfl
  · rw [bind_fail]

theorem sink_update_overflow (a : Sink) (s : Slice U8)
    (h : 2^64 ≤ a.total_bytes.val+s.val.length) : Sink.update a s = fail .panic := by
  rw [sink_update_correct,sinkResult,ite_eq_right (not_lt.mpr h)]

end Blincs.Direct
#print axioms Blincs.Direct.sink_push_correct
#print axioms Blincs.Direct.sink_update_correct
#print axioms Blincs.Direct.sink_update_overflow
