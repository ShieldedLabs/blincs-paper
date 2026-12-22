import HaxFSignLoop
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
open blincs.compact BlincsNodes blincs.one_time
variable {H : Usize}
open blincs.few_time

theorem signer_fields (a : blincs.SignetId) (p : Seed) (r : Node)
    (eq : nativeBytes a.bytes.val = concreteEncVK (p,r)) :
    a.p = ok (inputOf p) ∧ a.root = ok (shortOf r) := by
  obtain ⟨id,x,y,h,_,hp,hr,d⟩ := id_decode a.bytes
  rw [from_bytes_correct,RustM.ok.injEq] at h
  subst id
  rw [eq,concrete_vk_rt,Option.some.injEq,Prod.mk.injEq] at d
  rw [d.1,d.2,input_of_value,short_inverse]
  exact ⟨hp,hr⟩

theorem signer_engine (a : blincs.SignetId) (p : Seed) (d : CompactDispatch)
    (hp : a.p = ok (inputOf p)) : a.engine d = ok (engineFor p) := by
  rw [blincs.SignetId.engine,hp,bind_ok,new_core_correct,input_value]

/-- The 16 selected indices can be any in-range words. The caller
    supplies the 30-bit tree index and the public seed of the key. -/
theorem fors_sign_compact_correct (s : FSeries) (a : blincs.SignetId) (out : FrameBuf)
    (hp : a.p = ok (inputOf s.p)) :
    fors_sign_compact s.sk a s.j s.frame.indices out =
      ok (shortOf s.frame.key,putBytes out 32 s.frame.wire) := by
  have e := sign_trees s out
  unfold sharedIt emptyNode at e
  simp only [fors_sign_compact,signer_engine _ _ _ hp,bind_ok,new_buf,repeat_nodes,
    core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
    core.slice.Slice.iter,rust_primitives.sequence.seq_from_slice,
    core.iter.traits.iterator.Iterator.enumerate.default,core.iter.adapters.enumerate.Enumerate.new]
  erw [bind_ok,bind_ok,e,bind_ok]
  dsimp only [Aeneas.Std.uncurry]
  erw [signer_fold s,bind_ok]
  rw [FSeries.out,series_wire]

theorem fors_record_region (w : ForsFrame) (out : FrameBuf) :
    (putBytes out 32 w.wire).val = out.val.take 32 ++ w.wire ++ out.val.drop 3104 := by
  rw [put_exact _ _ _ (by rw [fors_size];decide),fors_size]

theorem fors_readback (w : ForsFrame) (out : FrameBuf) :
    ((putBytes out 32 w.wire).val.drop 32).take 3072 = w.wire := by
  have len : (out.val.take 32).length = 32 := by rw [List.length_take,out.property];rfl
  rw [fors_record_region,List.append_assoc,List.drop_append,List.drop_of_length_le len.le,len,
    Nat.sub_self,List.drop_zero,List.nil_append]
  exact (congrArg (fun n => (w.wire ++ out.val.drop 3104).take n) (fors_size w).symm).trans List.take_left

theorem fors_sign_stream (s : FSeries) (a : blincs.SignetId) (out : FrameBuf)
    (hp : a.p = ok (inputOf s.p)) (tail : List U8) :
    ∃ key signed, fors_sign_compact s.sk a s.j s.frame.indices out = ok (key,signed) ∧
      stream_fors Unit streamReader (keyed s.p) s.j s.frame.indices
        ((signed.val.drop 32).take 3072 ++ tail) =
          ok (core.result.Result.Ok key,tail) := by
  refine ⟨_,_,fors_sign_compact_correct s a out hp,?_⟩
  rw [fors_readback]
  exact stream_fors_correct Unit streamReader s.frame _ _ (request_bytes s.frame.frames tail)

theorem signer_hasher (e : HashEngine) : HashEngine.impl.hasher e = ok e.hasher := rfl
theorem signer_fold_all (w : ForsFrame) (r : Roots) (h : HasRoots w r 16) :
    blincs.few_time.fold_fors_quad (engineFor w.p) w.j r = ok (shortOf w.key) := by
  rw [blincs.few_time.fold_fors_quad,signer_hasher,bind_ok,blincs_verify.__internal.fold_fors_quad]
  exact fors_all w r h

end Blincs.Direct
#print axioms Blincs.Direct.signer_hasher
#print axioms Blincs.Direct.signer_fold_all
#print axioms Blincs.Direct.signer_fields
#print axioms Blincs.Direct.signer_engine
#print axioms Blincs.Direct.fors_sign_compact_correct
#print axioms Blincs.Direct.fors_record_region
#print axioms Blincs.Direct.fors_readback
#print axioms Blincs.Direct.fors_sign_stream
