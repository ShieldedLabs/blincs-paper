import HaxCaptureOuter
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


theorem capture_loop (u : Capture) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (it : NodesIt) (b : NodesIt → NodesIt) (w o : Intermediate) (xs : List ShortBlock)
    (s : Slice U8) (written : Captured u it.count.val 0 0 s)
    (h : pending it = xs) (len : it.count.val + xs.length = 16) :
    ∃ t out, wots_sign_capture_single_loop0 it b u.sk (engineFor u.p) u.a.l u.a.t u.a.b s v w o
        (u.a.ctr 0 0) = ok (out,b t) ∧ out.val = u.wire ∧
      (pending t).length = xs.length ∧ ∀ q : Fin 16, it.count.val ≤ q.val → ∃ z,
        (pending t)[q.val-it.count.val]? = some z ∧ nodeOf z = u.a.lowNode u.sk u.p q := by
  induction xs generalizing it b w o s with
  | nil =>
    refine ⟨it,s,?_,?_,by rw [h],?_⟩
    · rw [wots_sign_capture_single_loop0,loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      simp only [wots_sign_capture_single_loop0.body,nodes_done it h,bind_ok,Aeneas.Std.uncurry,
        core.option.Option.None]
    · rw [List.length_nil,Nat.add_zero] at len
      rw [len] at written
      exact captured_done _ _ written
    · intro q hq;simp only [List.length_nil] at len;omega
  | cons x xs ih =>
    rw [List.length_cons] at len
    have hi : it.count.val < 16 := by omega
    obtain ⟨j,nb,nt,hj,idx,back⟩ := nodes_more it x xs h hi
    obtain ⟨z,s',w',o',step,node,updated⟩ := capture_group u v hv it j b nb w o x nt hi s written
    obtain ⟨t,out,run,final,lt,all⟩ := ih j (storeNode b nb it.count z) w' o' s'
      (by rw [idx];exact updated) hj (by omega)
    have prep := back t z (by omega)
    refine ⟨nb t (core.option.Option.Some (it.count,z)),out,?_,final,by rw [prep,List.length_cons,lt,List.length_cons],?_⟩
    · rw [wots_sign_capture_single_loop0,loop.eq_def]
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

theorem capture_all (u : Capture) (v : Dig) (hv : v.val.map UScalar.val = wotsMtBytes u.msg)
    (w o : Intermediate) (m : Roots) (s : Slice U8) (len : s.val.length = 1024) :
    ∃ t out, wots_sign_capture_single_loop0 (wotsIt m) (fun e => e) u.sk (engineFor u.p)
        u.a.l u.a.t u.a.b s v w o (u.a.ctr 0 0) = ok (out,t) ∧ out.val = u.wire ∧
      (nodeOf ∘ nodes16 (m.from_slice t.iter)) = u.a.lowNode u.sk u.p := by
  have h : pending (wotsIt m) = m.val := arr_val _
  obtain ⟨t,out,r,final,lt,all⟩ := capture_loop u v hv (wotsIt m) (fun e => e) w o m.val s
    (captured_init u s len) h (by rw [m.property];rfl)
  refine ⟨t,out,r,final,?_⟩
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
#print axioms Blincs.Direct.capture_loop
#print axioms Blincs.Direct.capture_all
