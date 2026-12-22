import HaxForsDef
import HaxChunkInit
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

theorem supplies_node {f : InputReader S E} {s t : S} {x : ShortBlock}
    (h : Supplies f s x.val t) (buf : ShortBlock) :
    f.call_mut s buf.to_slice = ok (core.result.Result.Ok (),t,x.to_slice) := by
  obtain ⟨w,b,z⟩ := h buf.to_slice (by rw [slice_val,buf.property,x.property])
  have eq : w = x.to_slice := by apply Slice.ext; rw [z,slice_val]
  rw [b,eq]

theorem faults_node {f : InputReader S E} {s t : S} {e : E} {x : ShortBlock}
    (h : ReadFault f s x.val.length e t) : Fails16 f s e t := by
  intro buf
  exact h buf.to_slice (by rw [slice_val,buf.property,x.property])

theorem fors_walk_error (M : Type) (f : InputReader S E) (p : Seed)
    (j : U32) (i : Usize) (t : U8) (it : SharedIt U16) (r : Roots) (x : ShortBlock)
    (n : Nat) (a a' : Levels) (h : Nat) (g : advance a = ok (some (us (h+1)),a'))
    (s u : S) (e : E) (bad : Fails16 f s e u) (cur : ShortBlock) (k : Usize)
    (sib : ShortBlock) (pair : Input) :
    forsWalk M f (keyed p) j i t it r x (n+1) a s cur k sib pair =
      ok (done (core.result.Result.Err (StreamVerifyError.Reader e),u)) := by
  obtain ⟨w,b⟩ := bad sib
  rw [forsWalk]
  simp only [g,bind_ok,Aeneas.Std.uncurry,
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,b]
  simp only [core.result.Result.map_err,
    P.Insts.CoreOpsFunctionFnOnceTupleRStreamVerifyError.call_once,
    StreamVerifyError.Reader.constructor,
    core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
    core.convert.From.Blanket.from,bind_ok]

def forsParent (p : Seed) (j t h i : Nat) (cur x : Node) : Node :=
  let (a,b) := if (i &&& 1) != 0 then (x,cur) else (cur,x)
  suite.forsNode p j t (h+1) (i >>> 1) a b

theorem fors_hash (p : Seed) (j : U32) (t : U8) (h i : Nat) (cur x : ShortBlock)
    (pair : Input) (ctr : U64)
    (hx : pair.val = if i &&& 1 != 0 then x.val ++ cur.val else cur.val ++ x.val)
    (hc : ctr.val = tForsNode j.val t.val (h+1) (i >>> 1)) :
    ∃ out, compress_at_n (keyed p) pair.to_slice ctr = ok out ∧
      nodeOf out = forsParent p j.val t.val h i (nodeOf cur) (nodeOf x) := by
  obtain ⟨out,z,g⟩ := compress_at_n_correct p pair.to_slice ctr
    (by rw [slice_val,pair.property];simp)
  refine ⟨out,z,?_⟩
  rw [g,hc,slice_val,hx,forsParent]
  split <;> rw [native_append] <;> rfl

theorem fors_read (M : Type) (f : InputReader S E) (p : Seed)
    (j : U32) (i : Usize) (t : U8) (it : SharedIt U16) (r : Roots) (x : ShortBlock)
    (n : Nat) (a a' : Levels) (h k : Nat) (g : advance a = ok (some (us (h+1)),a'))
    (s u : S) (cur b sib : ShortBlock) (pair : Input) (q : Supplies f s b.val u)
    (hj : j.val < 2^30) (ht : t.val < 16) (hh : h < 11) (hk : k < 2^11) :
    ∃ nextPair out,
      forsWalk M f (keyed p) j i t it r x (n+1) a s cur (us k) sib pair =
        forsWalk M f (keyed p) j i t it r x n a' u out (us (k >>> 1)) b nextPair ∧
      nodeOf out = forsParent p j.val t.val h k (nodeOf cur) (nodeOf b) := by
  have u1 := Nat.shiftRight_le k 1
  have ih := usval k (by omega)
  have jh := usval (k >>> 1) (by omega)
  have nh := usval (h+1) (by omega)
  obtain ⟨cp,z,pr⟩ := order_pair_correct pair cur b (k &&& 1 != 0)
  obtain ⟨v,c⟩ := fors_address j t (h+1) (k >>> 1) hj ht (by omega) (by omega)
  obtain ⟨out,e,eq⟩ := fors_hash p j t h k cur b cp _ pr c
  refine ⟨cp,out,?_,eq⟩
  rw [forsWalk]
  simp only [g,bind_ok,Aeneas.Std.uncurry,
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,
    Array.to_slice_mut,supplies_node q sib,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    lift,replace_all,child_bit,ih,z,half_index,
    core.array.Array.as_slice,rust_primitives.slice.array_as_slice]
  erw [n8 _ (by omega),bind_ok,nh,core.result.Result.expect,bind_ok,
    n16 _ (by omega),bind_ok,jh,core.result.Result.expect,bind_ok,v,bind_ok,e,bind_ok]

end Blincs.Direct
#print axioms Blincs.Direct.supplies_node
#print axioms Blincs.Direct.faults_node
#print axioms Blincs.Direct.fors_walk_error
#print axioms Blincs.Direct.fors_hash
#print axioms Blincs.Direct.fors_read
