import HaxChunkGather
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


theorem gather_scan (u : WotsChunk) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (base : Usize) (hb : base.val = u.base) (s d : U8) (hs : s.val < 4) (hd : d.val = 4-s.val)
    (g : Roots)
    (it : SharedIt ShortBlock) (xs : List ShortBlock) (shape : unvisited it = xs)
    (len : it.count.val + xs.length = 16)
    (data : ∀ i : Fin 16, it.count.val ≤ i.val →
      xs[i.val-it.count.val]? = some (nodes16 g i))
    (x : Roots) (t : Counters16) (idx : ShortBlock) (n : Usize)
    (hn : n.val = (u.lanes s.val it.count.val).length)
    (h : Gathered u s.val g (u.lanes s.val it.count.val) x t idx) :
    ∃ y a b m, verify_wots_chunk16_loop0_loop0 it u.a.l u.a.t u.a.b v x t idx base s d n =
      ok (y,a,b,m) ∧ m.val = (u.lanes s.val 16).length ∧
        Gathered u s.val g (u.lanes s.val 16) y a b := by
  induction xs generalizing it x t idx n with
  | nil =>
    obtain ⟨j,nt⟩ := shared_done it shape
    unfold sharedNext at nt
    rw [List.length_nil,Nat.add_zero] at len
    rw [len] at hn h
    refine ⟨x,t,idx,n,?_,hn,h⟩
    rw [verify_wots_chunk16_loop0_loop0,loop.eq_def]
    simp only [Aeneas.Std.uncurry,verify_wots_chunk16_loop0_loop0.body,nt,bind_ok]
  | cons hd0 xs ih =>
    rw [List.length_cons] at len
    let i : Fin 16 := ⟨it.count.val,by omega⟩
    have first := data i le_rfl
    rw [show i.val-it.count.val = 0 from Nat.sub_self _,List.getElem?_cons_zero,
      Option.some.injEq] at first
    subst hd0
    obtain ⟨j,nt,more,cnt⟩ := shared_more it _ xs shape (by omega)
    obtain ⟨y,a,b,m,r,hm,gn⟩ := gather_slot u v hv base hb s d hs hd g it j i rfl nt x t idx n hn h
    have tail : ∀ k : Fin 16, j.count.val ≤ k.val →
        xs[k.val-j.count.val]? = some (nodes16 g k) := by
      intro k hk
      have v0 := data k (by omega)
      rw [show k.val-it.count.val = k.val-j.count.val+1 by omega,List.getElem?_cons_succ] at v0
      exact v0
    obtain ⟨q,o,w,e,run,he,go⟩ := ih j more (by omega) tail y a b m
      (by rw [cnt];exact hm) (by rw [cnt];exact gn)
    refine ⟨q,o,w,e,?_,he,go⟩
    rw [verify_wots_chunk16_loop0_loop0,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [r,bind_ok];exact run

theorem gather_chunk (u : WotsChunk) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (base : Usize) (hb : base.val = u.base) (s d : U8) (hs : s.val < 4) (hd : d.val = 4-s.val)
    (g : Roots) (x : Roots) (t : Counters16) (idx : ShortBlock) :
    ∃ y a b m, verify_wots_chunk16_loop0_loop0 (sharedIt g.to_slice) u.a.l u.a.t u.a.b
        v x t idx base s d 0#usize = ok (y,a,b,m) ∧ m.val = (u.lanes s.val 16).length ∧
        Gathered u s.val g (u.lanes s.val 16) y a b := by
  refine gather_scan u v hv base hb s d hs hd g (sharedIt g.to_slice) g.val (arr_val g)
    (by rw [g.property];rfl) ?_ x t idx 0#usize rfl ?_
  · intro i _
    change g.val[i.val-0]? = _
    rw [Nat.sub_zero];exact nodes_at g i
  · change Gathered _ _ _ [] _ _ _
    intro k i e
    simp at e

end Blincs.Direct
#print axioms Blincs.Direct.gather_scan
#print axioms Blincs.Direct.gather_chunk
