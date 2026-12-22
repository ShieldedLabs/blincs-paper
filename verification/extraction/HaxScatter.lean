import HaxTake
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

abbrev Hold (y n : Usize) (S : Type) := Buf y → Buf n → Usize → Usize → S

/- All three extracted partition loops implement this one transition.
   The tuple layout, output arity and buffer lengths can differ. -/
noncomputable def scatter {y n : Usize} {S R : Type}
    (pm : U64) (pack : Reader → Hold y n S) (collect : Hold y n R)
    (t : Reader) (a : Buf y) (b : Buf n) (ip iq : Usize) : RustM (ControlFlow S R) := do
  let (o, t1) ← readNext t
  match o with
  | none => ok (.done (collect a b ip iq))
  | some p =>
    let (i,x) := p
    let w ← pm >>> i
    let v ← lift (w &&& 1#u64)
    let bit ← core.Usize.Insts.CoreConvertFromBool.from (v != 0#u64)
    let a' ← Array.update a ip x
    let ip' ← ip + bit
    let b' ← Array.update b iq x
    let gap ← 1#usize - bit
    let iq' ← iq + gap
    ok (.cont (pack t1 a' b' ip' iq'))

section
variable {y n : Usize} {S R : Type} (pm : U64) (pack : Reader → Hold y n S)
  (collect : Hold y n R)

theorem scatter_step (i : Nat) (t : Reader) (x : U8) (xs : List U8) (ready : Ready t i (x::xs))
    (hi : i < 64) (a : Buf y) (b : Buf n) (p q : List U8)
    (ap : Stored a p) (bq : Stored b q)
    (pLt : p.length < y.val) (qLt : q.length < n.val)
    (sy : y.val ≤ 64) (sn : n.val ≤ 64) :
    let p' := pushIf p x (pm.val.testBit i)
    let q' := pushIf q x (!pm.val.testBit i)
    ∃ u a' b', scatter pm pack collect t a b (us p.length) (us q.length) =
      ok (.cont (pack u a' b' (us p'.length) (us q'.length))) ∧
      Ready u (i+1) xs ∧ Stored a' p' ∧ Stored b' q' := by
  obtain ⟨u,step,f⟩ := take_more t i x xs ready hi
  obtain ⟨a',ea,sa⟩ := push_store a p x (pm.val.testBit i) ap pLt
  obtain ⟨b',eb,sb⟩ := push_store b q x (!pm.val.testBit i) bq qLt
  refine ⟨u,a',b',?_,f,sa,sb⟩
  simp only [scatter,step,bind_ok,Aeneas.Std.uncurry,bit_read _ i hi,lift,push_len,ea,eb]
  erw [bit_test pm i,oneIf_ok,bind_ok,plus_bit _ _ (by omega),bind_ok,
    minus_bit,bind_ok,plus_bit _ _ (by omega),bind_ok]

theorem scatter_stop (i : Nat) (t : Reader) (ready : Ready t i [])
    (a : Buf y) (b : Buf n) (ip iq : Usize) :
    scatter pm pack collect t a b ip iq = ok (.done (collect a b ip iq)) := by
  simp only [scatter,take_empty t i ready,bind_ok,Aeneas.Std.uncurry]

end
/-- The predicates on the final output lengths budget one spare slot
    on each side. Earlier writes are bounded by the same budget. -/
theorem scatter_run {y n : Usize} {S R : Type}
    (pm : U64) (pack : Reader → Hold y n S) (collect : Hold y n R)
    (body : S → RustM (ControlFlow S R))
    (same : ∀ t a b ip iq, body (pack t a b ip iq) = scatter pm pack collect t a b ip iq)
    (outY outN : List U8) (ltY : outY.length < y.val) (ltN : outN.length < n.val)
    (sy : y.val ≤ 64) (sn : n.val ≤ 64)
    (i : Nat) (t : Reader) (xs : List U8) (ready : Ready t i xs) (limit : i+xs.length ≤ 64)
    (a : Buf y) (b : Buf n) (p q : List U8) (ap : Stored a p) (bq : Stored b q)
    (gy : p ++ select pm.val true i xs = outY)
    (gn : q ++ select pm.val false i xs = outN) :
    ∃ u v, loop body (pack t a b (us p.length) (us q.length)) =
      ok (collect u v (us outY.length) (us outN.length)) ∧ Stored u outY ∧ Stored v outN := by
  induction xs generalizing i t a b p q with
  | nil =>
    simp only [select,List.append_nil] at gy gn
    subst p q
    refine ⟨a,b,?_,ap,bq⟩
    rw [loop.eq_def,same,scatter_stop pm pack collect i t ready]
    erw [bind_ok]
  | cons x xs ih =>
    rw [List.length_cons] at limit
    have ly := congrArg List.length gy
    have ln := congrArg List.length gn
    rw [List.length_append] at ly ln
    obtain ⟨u,a',b',e,r,sa,sb⟩ := scatter_step pm pack collect i t x xs ready
      (by omega) a b p q ap bq (by omega) (by omega) sy sn
    obtain ⟨v,w,f,sv,sw⟩ := ih (i+1) u r (by omega) a' b' _ _ sa sb
      (by rw [join_take,gy]) (by rw [join_leave,gn])
    refine ⟨v,w,?_,sv,sw⟩
    rw [loop.eq_def,same,e]
    erw [bind_ok]
    exact f

theorem split_run {y n : Usize} {S R : Type}
    (pm : U64) (pack : Reader → Hold y n S) (collect : Hold y n R)
    (body : S → RustM (ControlFlow S R))
    (same : ∀ t a b ip iq, body (pack t a b ip iq) = scatter pm pack collect t a b ip iq)
    (xs : List U8) (t : Reader) (ready : Ready t 0 xs) (limit : xs.length ≤ 64)
    (ltY : (yes pm.val xs).length < y.val) (ltN : (no pm.val xs).length < n.val)
    (sy : y.val ≤ 64) (sn : n.val ≤ 64) (a : Buf y) (b : Buf n) :
    ∃ u v, loop body (pack t a b 0#usize 0#usize) =
      ok (collect u v (us (yes pm.val xs).length) (us (no pm.val xs).length)) ∧
      Stored u (yes pm.val xs) ∧ Stored v (no pm.val xs) :=
  scatter_run pm pack collect body same _ _ ltY ltN sy sn
    0 t xs ready (by omega) a b [] [] (empty_stored _) (empty_stored _) rfl rfl

end Blincs.Direct
#print axioms Blincs.Direct.scatter_run
#print axioms Blincs.Direct.split_run
#print axioms Blincs.Direct.scatter_step
#print axioms Blincs.Direct.scatter_stop
