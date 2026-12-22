import HaxKeep
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

theorem bit_bool (b : Bool) : (oneIf b != 0#usize) = b := by cases b <;> rfl

abbrev UpdateState := CounterRange × Dig × Dig × Usize

noncomputable def rewriteStep (v : U8) (pm : U64) (t : CounterRange)
    (d a : Dig) (p : Usize) : RustM (ControlFlow UpdateState (Dig × Dig)) := do
  let (o,t') ← nextRange t
  match o with
  | none => ok (.done (d,a))
  | some i =>
    let x ← Array.index_usize a i
    let w ← pm >>> i
    let j ← lift (w &&& 1#u64)
    let bit ← core.Usize.Insts.CoreConvertFromBool.from (j != 0#u64)
    let idx ← core.Usize.Insts.CoreConvertFromU8.from x
    let y ← if bit != 0#usize then ok v else Array.index_usize d idx
    let d' ← Array.update d idx y
    let a' ← Array.update a p x
    let k ← 1#usize - bit
    let p' ← p + k
    ok (.cont (t',d',a',p'))

noncomputable def rewriteLoop (v : U8) (iter : CounterRange) (pm : U64)
    (d a : Dig) (p : Usize) : RustM (Dig × Dig) :=
  loop (fun (t,d,a,p) => rewriteStep v pm t d a p) (iter,d,a,p)

theorem first_eq : wots_mt_unrank_loop1 = rewriteLoop 1#u8 := by rfl'
theorem second_eq : wots_mt_unrank_loop2 = rewriteLoop 2#u8 := by rfl'

theorem rewrite_step (v : U8) (pm : U64) (i n : Nat) (d a : Dig) (pre : List U8) (x : U8) (xs : List U8)
    (h : Stored a pre) (rest : Remaining a i (x::xs)) (safe : x.val < 64)
    (le : pre.length ≤ i) (lt : i < n) (hi : n ≤ 64) :
    let bit := pm.val.testBit i
    let pre' := pushIf pre x (!bit)
    ∃ d' a', rewriteStep v pm (rg i n) d a (us pre.length) =
      ok (.cont (rg (i+1) n,d',a',us pre'.length)) ∧
      d'.val = setOne v x bit d.val ∧ Stored a' pre' ∧ Remaining a' (i+1) xs := by
  have bo : i < 64 := by omega
  obtain ⟨e,t⟩ := remaining_read a i x xs rest bo
  obtain ⟨y,d',ey,ed,rd⟩ := digit_write d v x (pm.val.testBit i) safe
  obtain ⟨a',ea,hp,r⟩ := remaining_write a i x (!pm.val.testBit i) pre xs t h le bo
  refine ⟨d',a',?_,rd,hp,r⟩
  simp only [rewriteStep,range_more i n lt (by omega),bind_ok,Aeneas.Std.uncurry,e,bit_read _ i bo,
    lift,to_index,ea,push_len]
  erw [bit_test pm i,oneIf_ok,bind_ok,bit_bool,ey,bind_ok,ed,bind_ok,minus_bit,bind_ok,
    plus_bit _ _ (by omega),bind_ok]

theorem rewrite_end (v : U8) (pm : U64) (n : Nat) (d a : Dig) (p : Usize) :
    rewriteStep v pm (rg n n) d a p = ok (.done (d,a)) := by
  simp only [rewriteStep,range_stop,bind_ok,Aeneas.Std.uncurry]

theorem rewrite_run (v : U8) (pm : U64) (i n : Nat) (d a : Dig) (pre xs : List U8)
    (h : Stored a pre) (rest : Remaining a i xs) (safe : SafeList xs)
    (le : pre.length ≤ i) (fin : i+xs.length = n) (hi : n ≤ 64) :
    ∃ d' a', rewriteLoop v (rg i n) pm d a (us pre.length) = ok (d',a') ∧
      d'.val = paint v (select pm.val true i xs) d.val ∧
      Stored a' (pre ++ select pm.val false i xs) := by
  induction xs generalizing i d a pre with
  | nil =>
    have eq : i = n := by simpa using fin
    subst i
    refine ⟨d,a,?_,rfl,by simpa only [select,List.append_nil] using h⟩
    rw [rewriteLoop,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [rewrite_end,bind_ok]
  | cons x xs ih =>
    rw [List.length_cons] at fin
    have hx := safe x (by simp)
    obtain ⟨d',a',e,dv,p,r⟩ := rewrite_step v pm i n d a pre x xs h rest hx le (by omega) hi
    have next : (pushIf pre x (!pm.val.testBit i)).length ≤ i+1 := by
      rw [push_len]
      cases pm.val.testBit i <;> simp <;> omega
    obtain ⟨d'',a'',t,dv',p'⟩ := ih (i+1) d' a' _ p r
      (fun z hz => safe z (List.mem_cons_of_mem _ hz)) next (by omega)
    rw [dv,paint_step] at dv'
    rw [join_leave] at p'
    refine ⟨d'',a'',?_,dv',p'⟩
    rw [rewriteLoop,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [e,bind_ok]
    exact t

theorem rewrite_ok (v : U8) (pm : U64) (n : Usize) (d a : Dig) (xs : List U8)
    (h : Stored a xs) (safe : SafeList xs) (len : xs.length = n.val) (hi : n.val ≤ 64) :
    ∃ d' a', rewriteLoop v ⟨0#usize,n⟩ pm d a 0#usize = ok (d',a') ∧
      d'.val = paint v (yes pm.val xs) d.val ∧ Stored a' (no pm.val xs) := by
  have ht := rewrite_run v pm 0 n.val d a [] xs (empty_stored _) (saved a xs h) safe
    (by simp) (by omega) hi
  have hn : us n.val = n := UScalar.eq_of_val_eq (Nat.mod_eq_of_lt n.bv.isLt)
  simpa only [rg,hn,List.length_nil,zero_us,List.nil_append,yes,no] using ht

end Blincs.Direct
#print axioms Blincs.Direct.rewrite_run
#print axioms Blincs.Direct.rewrite_ok
#print axioms Blincs.Direct.bit_bool
#print axioms Blincs.Direct.first_eq
#print axioms Blincs.Direct.second_eq
#print axioms Blincs.Direct.rewrite_step
#print axioms Blincs.Direct.rewrite_end
