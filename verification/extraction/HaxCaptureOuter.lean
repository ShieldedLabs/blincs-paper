import HaxCaptureGroup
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

theorem capture_group (u : Capture) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (it j : NodesIt) (b : NodesIt → NodesIt) (nb : NodesBack) (a o : Intermediate)
    (slot : ShortBlock) (nt : BlincsNodes.next it = ok (core.option.Option.Some (it.count,slot),j,nb))
    (hh : it.count.val < 16) (s : Slice U8) (h : Captured u it.count.val 0 0 s) :
    ∃ z t a' o', wots_sign_capture_single_loop0.body u.sk (engineFor u.p) u.a.l u.a.t u.a.b
        v (u.a.ctr 0 0) it b s a o = ok (cont (j,storeNode b nb it.count z,t,a',o')) ∧
      nodeOf z = u.a.lowNode u.sk u.p ⟨it.count.val,hh⟩ ∧ Captured u (it.count.val+1) 0 0 t := by
  let q : Fin 16 := ⟨it.count.val,hh⟩
  obtain ⟨start,init,hd⟩ := capture_init u q a
  obtain ⟨r,a',o',run,last,prev⟩ := capture_rounds u v hv q it.count rfl 0 4 rfl
    (a.from_slice start) o true (by decide) hd s h
  obtain ⟨t,scan,ht⟩ := capture_last u v hv q it.count rfl a' last r prev
  obtain ⟨blk,z,flat,hash,node⟩ := capture_final u q a' last
  refine ⟨z,t,a',o',?_,node,ht⟩
  have h2 : it.count.val*(2#usize).val < 2^32 := by change _ * 2 < _;omega
  have h4 : it.count.val*(4#usize).val < 2^32 := by change _ * 4 < _;omega
  simp only [wots_sign_capture_single_loop0.body,nt,bind_ok,Aeneas.Std.uncurry,core.option.Option.Some,
    n8 it.count (by omega),core.result.Result.expect,times _ _ h2,times _ _ h4,
    wots_index it.count hh 2#usize (by decide),wots_index it.count hh 4#usize (by decide),
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,
    core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
      core.slice.Slice.iter,rust_primitives.sequence.seq_from_slice,
      core.iter.traits.iterator.Iterator.enumerate.default,core.iter.adapters.enumerate.Enumerate.new,export_steps,u8_into64]
  erw [init,bind_ok,run,bind_ok]
  simp only [Aeneas.Std.uncurry,massert,ite_true,bind_ok]
  erw [bind_ok,bind_ok,scan,bind_ok,flat,bind_ok,wots_group_counter u.a q,bind_ok,hash,bind_ok]
  rfl

end Blincs.Direct
#print axioms Blincs.Direct.capture_group
