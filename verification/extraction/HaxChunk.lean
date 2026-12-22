import HaxChunkFold
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


/-- Verification uses a 16-chain scratch buffer for a 256-byte piece
    of one WOTS signature. Initial scratch values are unrestricted. -/
theorem verify_wots_chunk16_correct (u : WotsChunk) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (j : Usize) (hj : j.val = u.j.val) (g x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots) (c : Ctr4) :
    ∃ out r y a b q, verify_wots_chunk16 (keyed u.p) u.a.l u.a.t u.a.b v j
        g x t idx o c = ok (out,r,y,a,b,q,u.ctrs) ∧
      nodeOf ∘ nodes16 r = u.endpoint g ∧
      nodeOf out = Stream.mid (u.a.hash4 u.p) u.j (u.endpoint g) := by
  have lq : j.val*(4#usize).val < 2^32 := by simp;omega
  have lc : j.val*(16#usize).val < 2^32 := by simp;omega
  have hq : (us (j.val*(4#usize).val)).val = u.j.val*4 := by rw [usval _ lq,hj];rfl
  have hc : (us (j.val*(16#usize).val)).val = u.base := by rw [usval _ lc,hj];rfl
  let w : Intermediate := Array.repeat 4#usize emptyNode
  obtain ⟨r,y,a,b,q,run,tip⟩ := chunk_chains u v hv _ hc g x t idx o
  obtain ⟨it,back,cr,cv⟩ := chunk_ctrs u _ hq c
  obtain ⟨s,bs,rem,tmp,z,out,f,h,e,batch,flat,last,result⟩ := chunk_fold u r w
  refine ⟨out,r,y,a,b,q,?_,tip,by rw [result,tip]⟩
  rw [hj] at run cr
  simp only [verify_wots_chunk16,times _ _ lq,times _ _ lc,run,bind_ok,Aeneas.Std.uncurry,
    core.array.Array.as_mut_slice,rust_primitives.slice.array_as_mut_slice,Array.to_slice_mut,
    core.slice.Slice.iter_mut,rust_primitives.sequence.seq_from_slice_mut,
    BlincsWord.enumerate,core.iter.adapters.enumerate.Enumerate.new,
    core.array.Array.as_slice,rust_primitives.slice.array_as_slice,new_buf,repeat_nodes,
    n8 j (by omega),hj,core.result.Result.expect,vquad_address u.a 1#u8 u.j.val (by decide) (by omega)]
  erw [cr,bind_ok]
  simp only [Aeneas.Std.uncurry,cv,f,h,e,massert,ite_true,bind_ok]
  erw [batch,bind_ok,flat,bind_ok,last,bind_ok]

end Blincs.Direct
#print axioms Blincs.Direct.verify_wots_chunk16_correct
