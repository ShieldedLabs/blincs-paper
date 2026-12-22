import HaxChunkPack
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


theorem gather_slot (u : WotsChunk) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (base : Usize) (hb : base.val = u.base) (s d : U8) (hs : s.val < 4) (hd : d.val = 4-s.val)
    (g : Roots) (it j : SharedIt ShortBlock) (i : Fin 16) (hi : it.count.val = i.val)
    (nt : sharedNext ShortBlock it = ok (some (it.count,nodes16 g i),j))
    (x : Roots) (t : Counters16) (idx : ShortBlock) (n : Usize)
    (hn : n.val = (u.lanes s.val i.val).length)
    (h : Gathered u s.val g (u.lanes s.val i.val) x t idx) :
    ∃ y a b m, verify_wots_chunk16_loop0_loop0.body u.a.l u.a.t u.a.b v base s d it x t idx n =
      ok (cont (j,y,a,b,m)) ∧ m.val = (u.lanes s.val (i.val+1)).length ∧
        Gathered u s.val g (u.lanes s.val (i.val+1)) y a b := by
  have lim : base.val+it.count.val < 2^32 := by rw [hb,hi,WotsChunk.base];omega
  let c := us (base.val+it.count.val)
  have hc : c.val = (u.chain i).val := by rw [show c.val = _ from usval _ lim,hb,hi];rfl
  obtain ⟨z,r,hz⟩ := digit_at u.msg v hv c (u.chain i) hc
  have sel := chunk_selected u s d hs hd i z hz
  unfold sharedNext at nt
  rw [lanes_more]
  by_cases test : z ≥ d
  · rw [ite_eq_left (sel.mp test)]
    have lt := lanes_len u s.val i.val
    have add : n.val + (1#usize).val < 2^32 := by simp;omega
    obtain ⟨y,a,b,w1,w2,w3,gn⟩ := gather_snoc u s.val g _ x t idx h n hn (by omega) i
    refine ⟨y,a,b,us (n.val+(1#usize).val),?_,?_,gn⟩
    · simp only [verify_wots_chunk16_loop0_loop0.body,nt,bind_ok,Aeneas.Std.uncurry,plus _ _ lim]
      erw [r,bind_ok,ite_eq_left test,w1,bind_ok,n8 c (by omega),bind_ok,hc,
        core.result.Result.expect,bind_ok,chunk_ctr u s hs i,bind_ok,w2,bind_ok,
        n8 it.count (by omega),bind_ok,hi,core.result.Result.expect,bind_ok,w3,
        bind_ok,plus _ _ add,bind_ok]
    · rw [usval _ add,hn,List.length_append];rfl
  · rw [ite_eq_right (mt sel.mpr test)]
    refine ⟨x,t,idx,n,?_,hn,h⟩
    simp only [verify_wots_chunk16_loop0_loop0.body,nt,bind_ok,Aeneas.Std.uncurry,plus _ _ lim]
    erw [r,bind_ok,ite_eq_right test]

end Blincs.Direct
#print axioms Blincs.Direct.gather_slot
