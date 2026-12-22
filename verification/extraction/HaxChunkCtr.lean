import HaxWordIter
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


def WotsChunk.quad (u : WotsChunk) (k : Nat) := u.a.ctr 0 (u.j.val*4+k)
def WotsChunk.ctrs (u : WotsChunk) : Ctr4 :=
  Array.make 4#usize [u.quad 0,u.quad 1,u.quad 2,u.quad 3]

theorem vquad_address (a : WotsAt) (l : U8) (j : Nat) (hl : l.val < 4) (hj : j < 16) :
    t_wots_quad a.l a.t a.b l (un8 j) = ok (a.ctr l.val j) := by
  have v : (un8 j).val = j := num_val _ _ (show j < 256 by omega)
  have z := wquad_addr a l (un8 j) hl (by rw [v];exact hj)
  rw [blincs_verify.__internal.t_wots_quad,v] at z
  exact z

def storeWord (b : WordIt → WordIt) (nb : WordBack) (i : Usize) (z : U64) :=
  fun t => b (nb t (core.option.Option.Some (i,z)))

theorem chunk_word (u : WotsChunk) (base : Usize) (hb : base.val = u.j.val*4)
    (it j : WordIt) (b : WordIt → WordIt) (nb : WordBack) (x : U64)
    (nt : BlincsWord.next it = ok (core.option.Option.Some (it.count,x),j,nb))
    (hi : it.count.val < 4) :
    verify_wots_chunk16_loop1.body u.a.l u.a.t u.a.b base it b =
      ok (cont (j,storeWord b nb it.count (u.quad it.count.val))) := by
  have bound : base.val+it.count.val < 16 := by omega
  have lim : base.val+it.count.val < 2^32 := by omega
  have v := usval _ lim
  simp only [verify_wots_chunk16_loop1.body,nt,core.option.Option.Some,bind_ok,Aeneas.Std.uncurry,
    plus _ _ lim,n8 (us (base.val+it.count.val)) (by omega),v,core.result.Result.expect,
    vquad_address u.a 0#u8 _ (by decide) bound]
  rw [hb]
  rfl

theorem chunk_words (u : WotsChunk) (base : Usize) (hb : base.val = u.j.val*4)
    (it : WordIt) (b : WordIt → WordIt) (xs : List U64)
    (h : wordTail it = xs) (len : it.count.val+xs.length = 4) :
    ∃ t b' v, verify_wots_chunk16_loop1 it b u.a.l u.a.t u.a.b base = ok (t,b') ∧ b' t = b v ∧
      (wordTail v).length = xs.length ∧ ∀ q : Fin 4, it.count.val ≤ q.val →
      (wordTail v)[q.val-it.count.val]? = some (u.quad q.val) := by
  induction xs generalizing it b with
  | nil =>
    refine ⟨it,b,it,?_,rfl,by rw [h],?_⟩
    · rw [verify_wots_chunk16_loop1,loop.eq_def]
      simp only [Aeneas.Std.uncurry,verify_wots_chunk16_loop1.body,words_done it h,
        bind_ok,core.option.Option.None]
    · intro q hq
      rw [List.length_nil] at len;omega
  | cons x xs ih =>
    rw [List.length_cons] at len
    have hi : it.count.val < 4 := by omega
    obtain ⟨j,nb,nt,hj,idx,back⟩ := words_more it x xs h hi
    have step := chunk_word u base hb it j b nb x nt hi
    let z := u.quad it.count.val
    obtain ⟨t,b',v,run,eq,lv,all⟩ := ih j (storeWord b nb it.count z) hj (by omega)
    have prep := back v z (by omega)
    refine ⟨t,b',nb v (core.option.Option.Some (it.count,z)),?_,eq,
      by rw [prep,List.length_cons,lv,List.length_cons],?_⟩
    · rw [verify_wots_chunk16_loop1,loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      erw [step,bind_ok];exact run
    · intro q hq
      rw [prep]
      by_cases same : q.val = it.count.val
      · rw [same,Nat.sub_self];rfl
      · rw [show q.val-it.count.val = (q.val-j.count.val)+1 by omega,List.getElem?_cons_succ]
        exact all q (by omega)

def wordIt (m : Ctr4) : WordIt := ⟨m.to_slice,0#usize⟩

theorem chunk_ctrs (u : WotsChunk) (base : Usize) (hb : base.val = u.j.val*4)
    (m : Ctr4) :
    ∃ t b, verify_wots_chunk16_loop1 (wordIt m) (fun e => e) u.a.l u.a.t u.a.b base =
        ok (t,b) ∧ m.from_slice (b t).iter = u.ctrs := by
  have h : wordTail (wordIt m) = m.val := arr_val _
  obtain ⟨t,b,v,r,eq,lv,all⟩ := chunk_words u base hb (wordIt m) (fun e => e) m.val h
    (by rw [m.property];rfl)
  refine ⟨t,b,r,?_⟩
  have l : (show Slice U64 from v.iter).val.length = (4#usize).val := lv.trans m.property
  have e : (m.from_slice v.iter).val = wordTail v := Array.from_slice_val m v.iter l
  have vec : u.ctrs.val = List.ofFn (fun i : Fin 4 => u.quad i.val) := by
    simp only [WotsChunk.ctrs,Array.make_val,List.ofFn_succ,List.ofFn_zero];rfl
  rw [eq]
  apply Aeneas.Std.Array.ext
  change (m.from_slice v.iter).val = _
  rw [e,vec]
  apply List.ext_getElem (by rw [lv,m.property,List.length_ofFn];rfl)
  intro k hk hk'
  let i : Fin 4 := ⟨k,by rw [List.length_ofFn] at hk';exact hk'⟩
  have x := all i (Nat.zero_le _)
  change (wordTail v)[k-0]? = some (u.quad k) at x
  rw [Nat.sub_zero,List.getElem?_eq_getElem hk,Option.some.injEq] at x
  rw [List.getElem_ofFn];exact x

end Blincs.Direct
#print axioms Blincs.Direct.chunk_ctrs
#print axioms Blincs.Direct.vquad_address
#print axioms Blincs.Direct.chunk_word
#print axioms Blincs.Direct.chunk_words
