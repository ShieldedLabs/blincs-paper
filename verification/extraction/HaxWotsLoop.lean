import HaxWotsStep
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time

theorem wots_pk_loop (a : WotsAt) (sk : SecretKey) (p : Seed)
    (it : NodesIt) (b : NodesIt → NodesIt) (w o : Intermediate) (xs : List ShortBlock)
    (h : pending it = xs) (len : it.count.val + xs.length = 16) :
    ∃ t, wots_pk_single_loop it b sk (engineFor p) a.l a.t a.b w o (a.ctr 0 0) = ok (b t) ∧
      (pending t).length = xs.length ∧ ∀ q : Fin 16, it.count.val ≤ q.val → ∃ z,
        (pending t)[q.val-it.count.val]? = some z ∧ nodeOf z = a.lowNode sk p q := by
  induction xs generalizing it b w o with
  | nil =>
    refine ⟨it,?_,by rw [h],?_⟩
    · rw [wots_pk_single_loop,loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      simp only [wots_pk_single_loop.body,nodes_done it h,bind_ok,Aeneas.Std.uncurry,
        core.option.Option.None]
    · intro q hq;simp only [List.length_nil] at len;omega
  | cons x xs ih =>
    rw [List.length_cons] at len
    have hi : it.count.val < 16 := by omega
    obtain ⟨j,nb,nt,hj,idx,back⟩ := nodes_more it x xs h hi
    obtain ⟨z,w',o',step,node⟩ := wots_pk_step a sk p it j b nb w o x nt hi
    obtain ⟨t,run,lt,all⟩ := ih j (storeNode b nb it.count z) w' o' hj (by omega)
    have prep := back t z (by omega)
    refine ⟨nb t (core.option.Option.Some (it.count,z)),?_,by rw [prep,List.length_cons,lt,List.length_cons],?_⟩
    · rw [wots_pk_single_loop,loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      erw [step,bind_ok]
      exact run
    · intro q hq
      rw [prep]
      by_cases eq : q.val = it.count.val
      · have e : q = ⟨it.count.val,hi⟩ := Fin.ext eq
        refine ⟨z,?_,by rw [e];exact node⟩
        rw [eq,Nat.sub_self];rfl
      · obtain ⟨u,r,g⟩ := all q (by omega)
        refine ⟨u,?_,g⟩
        rw [show q.val-it.count.val = (q.val-j.count.val)+1 by omega,List.getElem?_cons_succ]
        exact r

def wotsIt (m : Roots) : NodesIt := ⟨m.to_slice,0#usize⟩

theorem wots_pk_all (a : WotsAt) (sk : SecretKey) (p : Seed)
    (w o : Intermediate) (m : Roots) :
    ∃ t, wots_pk_single_loop (wotsIt m) (fun e => e) sk (engineFor p) a.l a.t a.b w o
        (a.ctr 0 0) = ok t ∧
      (nodeOf ∘ nodes16 (m.from_slice t.iter)) = a.lowNode sk p := by
  have h : pending (wotsIt m) = m.val := arr_val _
  obtain ⟨t,r,lt,all⟩ := wots_pk_loop a sk p (wotsIt m) (fun e => e) w o m.val h
    (by rw [m.property];rfl)
  refine ⟨t,r,?_⟩
  funext q
  obtain ⟨z,hz,g⟩ := all q (Nat.zero_le _)
  change (pending t)[q.val-0]? = some z at hz
  rw [Nat.sub_zero] at hz
  have l : (show Slice ShortBlock from t.iter).val.length = (16#usize).val := lt.trans m.property
  have e : (m.from_slice t.iter).val = pending t := Array.from_slice_val m t.iter l
  change nodeOf (nodes16 _ q) = _
  have d : nodes16 (m.from_slice t.iter) q = z := by
    rw [← e,List.getElem?_eq_getElem (by rw [(m.from_slice t.iter).property];exact q.isLt),
      Option.some.injEq] at hz
    exact hz
  rw [d,g]

end Blincs.Direct
#print axioms Blincs.Direct.wots_pk_loop
#print axioms Blincs.Direct.wots_pk_all
