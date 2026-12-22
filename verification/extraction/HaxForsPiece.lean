import HaxForsWalk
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

structure ForsPiece where
  idx : U16
  bound : idx.val < 2^11
  secret : ShortBlock
  auth : List ShortBlock
  size : auth.length = 11

def ForsPiece.chunks (w : ForsPiece) :=
  w.secret.val :: w.auth.map fun x => x.val

def ForsPiece.leaf (w : ForsPiece) (p : Seed) (j t : Nat) : Node :=
  suite.forsLeaf p j t w.idx.val (nodeOf w.secret)

def ForsPiece.root (w : ForsPiece) (p : Seed) (j t : Nat) : Node :=
  Stream.path (suite.forsNode p j t) 0 w.idx.val (w.leaf p j t) (w.auth.map nodeOf)

theorem fors_leaf (p : Seed) (j : U32) (t : U8) (w : ForsPiece)
    (hj : j.val < 2^30) (ht : t.val < 16) :
    ∃ ctr y, t_fors_leaf j t w.idx = ok ctr ∧
      compress_at_n (keyed p) w.secret.to_slice ctr = ok y ∧
      nodeOf y = w.leaf p j.val t.val := by
  obtain ⟨ctr,q,v,_⟩ := t_fors_leaf_correct (BitVec.ofNat 30 j.val) (BitVec.ofNat 4 t.val)
    (BitVec.ofNat 11 w.idx.val)
  erw [widened j _ hj,widened t 4 ht,widened w.idx _ w.bound] at q
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt w.bound] at v
  obtain ⟨y,a,g⟩ := compress_at_n_correct p w.secret.to_slice ctr
    (by rw [slice_val,w.secret.property];simp)
  refine ⟨ctr,y,q,a,?_⟩
  rw [g,v,slice_val]
  rfl

theorem fors_piece (M : Type) (f : InputReader S E) (p : Seed) (j : U32) (hj : j.val < 2^30)
    (w : ForsPiece) (a it : SharedIt U16)
    (nt : sharedNext U16 a = ok (some (a.count,w.idx),it))
    (hi : a.count.val < 16) (s : S) (res : Except (E × S) S) (read : Requests f s w.chunks res)
    (r : Roots) (sec sib : ShortBlock) (pair : Input) :
    recordsRoot M a.count it r w.secret (w.root p j.val a.count.val) res
      (stream_fors_loop.body M f (keyed p) j a s r sec sib pair) := by
  have ht : (un8 a.count.val).val = a.count.val := num_val _ _ (show a.count.val < 256 by omega)
  rw [fors_compact]
  simp only [forsBody,nt,bind_ok,Aeneas.Std.uncurry,n8 _ (by omega : a.count.val < 256),
    core.result.Result.expect,core.array.Array.as_mut_slice,
    rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut]
  cases read with
  | fault bad =>
    obtain ⟨buf,b⟩ := faults_node bad sec
    simp only [recordsRoot,b,bind_ok,Aeneas.Std.uncurry]
    simp only [core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleRStreamVerifyError.call_once,
      StreamVerifyError.Reader.constructor,
      core.result.Result.Insts.CoreOpsTry_traitTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultNeverE.from_residual,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResultInfallibleE.from_residual,
      core.convert.From.Blanket.from,bind_ok]
  | @more _ u _ _ _ first rest =>
    obtain ⟨ctr,y,q,v,val⟩ := fors_leaf p j (un8 a.count.val) w hj (by omega)
    have init : levels 0 w.auth.length ⟨1#usize,FORS_A,false⟩ := by
      have eq : FORS_A = us 11 := by
        apply UScalar.eq_of_val_eq
        rw [usval _ (by decide)]
        unfold FORS_A
        rfl
      rw [w.size,eq];exact initial_levels _
    have h := fors_walk M f p j a.count _ it r w.secret hj (show (un8 a.count.val).val < 16 by omega)
      hi w.auth _ 0 w.idx.val init (by rw [w.size]) w.bound u res rest y sib pair
    rw [w.size,val,ht] at h
    simp only [supplies_node first sec,bind_ok,Aeneas.Std.uncurry,core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry_traitTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,replace_all,
      core.array.Array.as_slice,rust_primitives.slice.array_as_slice,q,v,zext_leaf,
      core.ops.range.RangeInclusive.new]
    exact h

end Blincs.Direct
#print axioms Blincs.Direct.fors_leaf
#print axioms Blincs.Direct.fors_piece
