import RustFors
import HaxRequests
import HaxSharedIter
import HaxQuad
import HaxStackAddress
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

abbrev ForsState (S : Type) := SharedIt U16 × S × Roots × ShortBlock × ShortBlock × Input
abbrev ForsDone (S E M : Type) := core.result.Result ShortBlock (StreamVerifyError E M) × S
abbrev ForsStep (S E M : Type) := ControlFlow (ForsState S) (ForsDone S E M)

noncomputable def forsWalk (M : Type) (reader : InputReader S E) (th : TreeHasher)
    (j : U32) (i : Usize) (t : U8) (it : SharedIt U16) (roots : Roots) (x : ShortBlock) :
    Nat → Levels → S → ShortBlock → Usize → ShortBlock → Input → RustM (ForsStep S E M)
  | n, iter, src, cur, idx, sib, pair => do
    let (o, next) ← advance iter
    match o with
    | none =>
      let a ← Array.update roots i cur
      ok (cont (it, src, a, x, sib, pair))
    | some h =>
      match n with
      | 0 => fail .panic
      | n+1 =>
        let (s, back) ← core.array.Array.as_mut_slice sib
        let (r, dst, buf) ← reader.call_mut src s
        let v ← core.result.Result.map_err (P.Insts.CoreOpsFunctionFnOnceTupleRStreamVerifyError E M)
          r (StreamVerifyError.Reader.constructor M)
        let cf ← core.result.Result.Insts.CoreOpsTry_traitTry.branch v
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let sib1 := back buf
          let b ← lift (idx &&& 1#usize)
          let pair1 ← order_pair pair cur sib1 (b != 0#usize)
          let idx1 ← idx >>> 1#i32
          let data ← core.array.Array.as_slice pair1
          let r5 ← core.U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from h
          let u ← core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r5 (toStr "h <= 11")
          let r6 ← core.U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from idx1
          let k ← core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r6 (toStr "u < 1024")
          let ctr ← t_fors_node j t u k
          let parent ← compress_at_n th data ctr
          forsWalk M reader th j i t it roots x n next dst parent idx1 sib1 pair1
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
            (Array Std.U8 16#usize) (core.convert.From.Blanket (StreamVerifyError E M)) residual
          ok (done (r5, dst))

noncomputable def forsBody (M : Type) (reader : InputReader S E) (th : TreeHasher) (j : U32)
    (iter : SharedIt U16) (src : S) (roots : Roots) (sec sib : ShortBlock) (pair : Input) :
    RustM (ForsStep S E M) := do
  let (o,it) ← sharedNext U16 iter
  match o with
  | none =>
    let a ← fold_fors_quad th j roots
    ok (done (core.result.Result.Ok a,src))
  | some p =>
    let (i,fidx) := p
    let r ← core.U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from i
    let t ← core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug r (toStr "i < 16")
    let (s,back) ← core.array.Array.as_mut_slice sec
    let (r1,dst,buf) ← reader.call_mut src s
    let v ← core.result.Result.map_err (P.Insts.CoreOpsFunctionFnOnceTupleRStreamVerifyError E M)
      r1 (StreamVerifyError.Reader.constructor M)
    let cf ← core.result.Result.Insts.CoreOpsTry_traitTry.branch v
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let x := back buf
      let data ← core.array.Array.as_slice x
      let ctr ← t_fors_leaf j t fidx
      let y ← compress_at_n th data ctr
      let idx ← core.Usize.Insts.CoreConvertFromU16.from fidx
      let a ← core.ops.range.RangeInclusive.new 1#usize FORS_A
      forsWalk M reader th j i t it roots x 11 a dst y idx sib pair
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
        (Array Std.U8 16#usize) (core.convert.From.Blanket (StreamVerifyError E M)) residual
      ok (done (r3, dst))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem fors_compact (M : Type) (reader : InputReader S E) :
    stream_fors_loop.body M reader = forsBody M reader := by
  funext th j it s r x y z
  rfl'

end Blincs.Direct
#print axioms Blincs.Direct.fors_compact
