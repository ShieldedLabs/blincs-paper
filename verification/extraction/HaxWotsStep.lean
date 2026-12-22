import HaxWotsBatch
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time

open ControlFlow

theorem wots_chain_counter (a : WotsAt) (q : Fin 16) :
    blincs_verify.__internal.t_wots_chain a.l a.t a.b (un8 (q.val*4)) 0#u8 = ok (a.start q) := by
  have z : (un8 (q.val*4)).val = q.val*4 := num_val _ _ (show q.val*4 < 256 by omega)
  rw [wchain_addr a _ _ (by rw [z];omega) (by decide),z];rfl

theorem wots_group_counter (a : WotsAt) (q : Fin 16) :
    a.ctr 0 0 + un64 (un8 q.val).val = ok (a.ctr 0 q.val) := by
  have e : (un8 q.val).val = q.val := num_val _ _ (show q.val < 256 by omega)
  have z : (un64 (un8 q.val).val).val = q.val := by
    rw [e];exact num_val _ _ (show q.val < 2^64 by omega)
  rw [wquad_lane a 0 (by decide) _ (by rw [z];exact q.isLt),z]

theorem wots_index (i : Usize) (h : i.val < 16) (k : Usize) (hk : k.val ≤ 4) :
    core.U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (us (i.val*k.val)) =
      ok (core.result.Result.Ok (un8 (i.val*k.val))) := by
  have z : i.val*k.val ≤ 15*4 := Nat.mul_le_mul (by omega) hk
  have e := usval (i.val*k.val) (by omega)
  rw [n8 _ (by rw [e];omega),e]

def storeNode (b : NodesIt → NodesIt) (nb : NodesBack) (i : Usize) (z : ShortBlock) :=
  fun t => b (nb t (core.option.Option.Some (i,z)))

theorem wots_pk_step (a : WotsAt) (sk : SecretKey) (p : Seed)
    (it j : NodesIt) (b : NodesIt → NodesIt) (nb : NodesBack) (w o : Intermediate)
    (slot : ShortBlock) (nt : BlincsNodes.next it = ok (core.option.Option.Some (it.count,slot),j,nb))
    (hh : it.count.val < 16) :
    ∃ z w' o', wots_pk_single_loop.body sk (engineFor p) a.l a.t a.b (a.ctr 0 0) it b w o =
      ok (cont (j,storeNode b nb it.count z,w',o')) ∧
      nodeOf z = a.lowNode sk p ⟨it.count.val,hh⟩ := by
  let q : Fin 16 := ⟨it.count.val,hh⟩
  obtain ⟨v,u,y,f,g,r,each⟩ := wots_batch a sk p q w o
  obtain ⟨blk,flat,wire⟩ := flat_four o u y r
  obtain ⟨z,hash,node⟩ := wots_quad_call a p 0 q.val (by decide) hh blk y wire
  refine ⟨z,w.from_slice v,o.from_slice u,?_,?_⟩
  · have h2 : it.count.val*(2#usize).val < 2^32 := by change _ * 2 < _;omega
    have h4 : it.count.val*(4#usize).val < 2^32 := by change _ * 4 < _;omega
    simp only [wots_pk_single_loop.body,nt,bind_ok,Aeneas.Std.uncurry,core.option.Option.Some,
      n8 it.count (by omega),core.result.Result.expect,times _ _ h2,times _ _ h4,
      wots_index it.count hh 2#usize (by decide),wots_index it.count hh 4#usize (by decide),
      core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,
      core.array.Array.as_slice,rust_primitives.slice.array_as_slice,export_steps,u8_into32,u8_into64]
    erw [f,bind_ok,wots_chain_counter a q,bind_ok,g,bind_ok,flat,bind_ok,
      wots_group_counter a q,bind_ok,hash,bind_ok]
    rfl
  · rw [node,each,each,each,each];rfl

end Blincs.Direct
#print axioms Blincs.Direct.wots_chain_counter
#print axioms Blincs.Direct.wots_group_counter
#print axioms Blincs.Direct.wots_index
#print axioms Blincs.Direct.wots_pk_step
