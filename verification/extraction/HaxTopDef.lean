import HaxTopId
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
variable {U M : Type}
open Capped

abbrev Verdict (E M : Type) := core.result.Result Unit (StreamVerifyError E M)
abbrev TreeNos := Std.Array U32 3#usize
abbrev Leaves := Std.Array U16 3#usize

/-- The generated propagation of a Rust result with the ? operator. -/
noncomputable def proceed {X : Type} (v : core.result.Result X (StreamVerifyError E M))
    (next : X → RustM (Verdict E M)) : RustM (Verdict E M) := do
  let cf ← core.result.Result.Insts.CoreOpsTry_traitTry.branch v
  match cf with
  | core.ops.control_flow.ControlFlow.Continue x => next x
  | core.ops.control_flow.ControlFlow.Break e =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual
      Unit (core.convert.From.Blanket (StreamVerifyError E M)) e

noncomputable def lastLayers (M : Type) (f : InputReader S E) (th : TreeHasher)
    (ts : TreeNos) (ls : Leaves) (root : ShortBlock) :
    Nat → SharedIt Usize → ShortBlock → S → RustM (Verdict E M)
  | n,it,v,s => do
    let (o,next) ← sharedNext Usize it
    match o with
    | none =>
      let b ← ct_eq_16 v root
      if b then ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err StreamVerifyError.InvalidImprint)
    | some p =>
      match n with
      | 0 => fail .panic
      | n+1 =>
        let (l,height) := p
        let cast ← core.U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from l
        let u ← core.result.Result.expect core.num.error.TryFromIntError.Insts.CoreFmtDebug cast (toStr "l < 3")
        let t ← Array.index_usize ts l
        let i ← Array.index_usize ls l
        let (r,a) ← stream_wots_layer M f th u t i v s
        proceed r fun w => do
          let (z,b) ← stream_ht_path M f th u t i height w a
          proceed z fun y => lastLayers M f th ts ls root n next y b

noncomputable def beginLayers (M : Type) (f : InputReader S E) (th : TreeHasher)
    (ts : TreeNos) (ls : Leaves) (root v : ShortBlock) (src : S) : RustM (Verdict E M) := do
  let s ← core.array.Array.as_slice (Array.make 3#usize [H_L0,H_L1,H_L2])
  let i ← core.slice.Slice.iter s
  let a ← core.iter.traits.iterator.Iterator.enumerate.default
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT Usize) i
  lastLayers M f th ts ls root 3 a v src

noncomputable def afterMessage (M : Type) (f : InputReader S E) (th : TreeHasher)
    (root : ShortBlock) (src : S) (msg : Input) : RustM (Verdict E M) := do
  let s ← core.array.Array.as_slice msg
  let i ← t_h_msg_fin
  let h ← TreeHasher.compress_at th s i
  let x ← blake3_servil_core.Hash.as_bytes h
  let (v,j) ← parse_selector x
  let (ts,ls) ← ht_coords j
  let (r,a) ← stream_fors M f th j v src
  proceed r fun y => beginLayers M f th ts ls root y a

noncomputable def afterRand (f : InputReader S E) (g : MessageProducer U M) (th : TreeHasher)
    (root : ShortBlock) (src : S) (u : U) (salt : Input) : RustM (Verdict E M) := do
  let s ← core.array.Array.as_slice salt
  let i ← t_k_msg
  let h ← TreeHasher.compress_at th s i
  let k ← blake3_servil_core.Hash.as_bytes h
  let r ← hash_message_with g k u
  let v ← core.result.Result.map_err (P.Insts.CoreOpsFunctionFnOnceTupleMStreamVerifyError E M)
    r (StreamVerifyError.Message.constructor E)
  proceed v fun z => afterMessage M f th root src z.1

noncomputable def verifyTop (f : InputReader S E) (g : MessageProducer U M) (id : SignetId)
    (src : S) (u : U) : RustM (Verdict E M) := do
  let (p,root) ← SignetId.split id
  let a ← TreeHasher.new (Mode.Keyed p)
  let th ← TreeHasher.on_this_core a
  let r ← core.array.repeat 32#usize core.U8.Insts.CoreCloneClone 0#u8
  let (s,back) ← core.array.Array.as_mut_slice r
  let (z,t,w) ← f.call_mut src s
  let v ← core.result.Result.map_err (P.Insts.CoreOpsFunctionFnOnceTupleRStreamVerifyError E M)
    z (StreamVerifyError.Reader.constructor M)
  proceed v fun _ => afterRand f g th root t u (back w)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem verify_decompose (f : InputReader S E) (g : MessageProducer U M) :
    SignetId.verify_streaming f g = verifyTop f g := by
  funext id src u
  rfl'

theorem proceed_ok {X : Type} (x : X) (k : X → RustM (Verdict E M)) :
    proceed (core.result.Result.Ok x) k = k x := by
  simp only [proceed,core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,bind_ok]

theorem proceed_err {X : Type} (e : StreamVerifyError E M) (k : X → RustM (Verdict E M)) :
    proceed (core.result.Result.Err e) k = ok (core.result.Result.Err e) := by
  simp only [proceed,core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,bind_ok,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from]

end Blincs.Direct
#print axioms Blincs.Direct.verify_decompose
#print axioms Blincs.Direct.proceed_ok
#print axioms Blincs.Direct.proceed_err
