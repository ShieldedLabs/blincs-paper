import HaxReads
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2Prob Sample blake3_servil_core throughput SlincsV2S1

def parent (p : Seed) (l t h i : Nat) (cur x : Node) : Node :=
  let (a,b) := if (i &&& 1) != 0 then (x,cur) else (cur,x)
  suite.htNode p l t (h+1) (i >>> 1) a b

theorem ht_hash (p : Seed) (l : U8) (t : U32) (h i : Nat) (cur x : ShortBlock)
    (pair : Input) (ctr : U64)
    (hx : pair.val = if i &&& 1 != 0 then x.val ++ cur.val else cur.val ++ x.val)
    (hc : ctr.val = tHtNode l.val t.val (h+1) (i >>> 1)) :
    ∃ out, compress_at_n (keyed p) pair.to_slice ctr = ok out ∧
      nodeOf out = parent p l.val t.val h i (nodeOf cur) (nodeOf x) := by
  obtain ⟨out,z,g⟩ := compress_at_n_correct p pair.to_slice ctr
    (by rw [slice_val,pair.property];simp)
  refine ⟨out,z,?_⟩
  rw [g,hc,slice_val,hx,parent]
  split <;> rw [native_append] <;> rfl

theorem ht_read {S E : Type} (M : Type) (f : Read16 S E) (s u : S) (p : Seed)
    (l : U8) (t : U32) (it it' : Levels) (h i : Nat)
    (g : advance it = ok (some (us (h+1)),it'))
    (cur x sib : ShortBlock) (pair : Input)
    (b : f.call_mut s sib.to_slice = ok (core.result.Result.Ok (),u,x.to_slice))
    (hl : l.val < 4) (ht : t.val < 2^22) (hh : h < 14) (hi : i < 2^14) :
    ∃ nextPair out,
      stream_ht_path_loop.body M f (keyed p) l t it cur s (us i) sib pair =
        ok (.cont (it',out,u,us (i >>> 1),x,nextPair)) ∧
      nodeOf out = parent p l.val t.val h i (nodeOf cur) (nodeOf x) := by
  have u1 := Nat.shiftRight_le i 1
  have ih := usval i (by omega)
  have jh := usval (i >>> 1) (by omega)
  have nh := usval (h+1) (by omega)
  obtain ⟨cp,r,pr⟩ := order_pair_correct pair cur x (i &&& 1 != 0)
  obtain ⟨ctr,v,c⟩ := ht_valid l t (h+1) (i >>> 1) hl ht (by omega) (by omega)
  obtain ⟨out,e,eq⟩ := ht_hash p l t h i cur x cp ctr pr c
  refine ⟨cp,out,?_,eq⟩
  unfold advance at g
  simp only [stream_ht_path_loop.body,g,bind_ok,Aeneas.Std.uncurry,
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,
    Array.to_slice_mut,b,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry_traitTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitTryTResultInfallibleE.branch,
    lift,replace_all,child_bit,ih,r,half_index,
    core.array.Array.as_slice,rust_primitives.slice.array_as_slice]
  erw [n8 _ (by omega),bind_ok,nh,core.result.Result.expect,bind_ok,
    n16 _ (by omega),bind_ok,jh,core.result.Result.expect,bind_ok,v,bind_ok,e,bind_ok]

end Blincs.Direct
#print axioms Blincs.Direct.ht_hash
#print axioms Blincs.Direct.ht_read
