import HaxLevels
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2Prob Sample blake3_servil_core throughput

abbrev Read16 (S E : Type) := BlincsViews.Reader S (Slice U8) (core.result.Result Unit E)

variable {S E : Type}

/-- State and exact bytes supplied by each successful 16-byte read.
    The caller can choose any suffix and any state transition. -/
inductive Reads16 (f : Read16 S E) : S → List ShortBlock → S → Prop where
  | stop (s : S) : Reads16 f s [] s
  | more {s t u : S} {x : ShortBlock} {xs : List ShortBlock}
      (h : ∀ buf : ShortBlock, f.call_mut s buf.to_slice =
        ok (core.result.Result.Ok (),t,x.to_slice))
      (rest : Reads16 f t xs u) : Reads16 f s (x::xs) u

def Fails16 (f : Read16 S E) (s : S) (e : E) (u : S) : Prop :=
  ∀ buf : ShortBlock, ∃ write, f.call_mut s buf.to_slice =
    ok (core.result.Result.Err e,u,write)

theorem replace_all (x buf : ShortBlock) : buf.from_slice x.to_slice = x := by
  apply Aeneas.Std.Array.ext
  erw [Array.from_slice_val _ _ (by rw [slice_val,x.property]),slice_val]

theorem ht_stop (M : Type) (f : Read16 S E) (s : S) (p : Seed)
    (l : U8) (t : U32) (it : Levels) (h : Nat) (g : levels h 0 it)
    (cur sib : ShortBlock) (i : Usize) (pair : Input) :
    stream_ht_path_loop.body M f (keyed p) l t it cur s i sib pair =
      ok (.done (core.result.Result.Ok cur,s)) := by
  have z := advance_stop h it g
  unfold advance at z
  simp only [stream_ht_path_loop.body,z,bind_ok,Aeneas.Std.uncurry]

theorem ht_reader_error (M : Type) (f : Read16 S E) (s u : S) (p : Seed)
    (l : U8) (t : U32) (it it' : Levels) (h : Nat)
    (g : advance it = ok (some (us (h+1)),it'))
    (cur sib : ShortBlock) (i : Usize) (pair : Input) (e : E) (bad : Fails16 f s e u) :
    stream_ht_path_loop.body M f (keyed p) l t it cur s i sib pair =
      ok (.done (core.result.Result.Err (StreamVerifyError.Reader e),u)) := by
  obtain ⟨w,b⟩ := bad sib
  unfold advance at g
  simp only [stream_ht_path_loop.body,g,bind_ok,Aeneas.Std.uncurry,
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,b]
  simp only [core.result.Result.map_err,
    P.Insts.CoreOpsFunctionFnOnceTupleRStreamVerifyError.call_once,
    StreamVerifyError.Reader.constructor,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from,bind_ok]

end Blincs.Direct
#print axioms Blincs.Direct.replace_all
#print axioms Blincs.Direct.ht_stop
#print axioms Blincs.Direct.ht_reader_error
