import HaxRewrite
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

theorem last_step (t : Reader) (i : Nat) (x : U8) (xs : List U8)
    (pm : U64) (d : Dig) (h : Ready t i (x::xs)) (hx : x.val < 64) (hi : i < 64) :
    ∃ u e, wots_mt_unrank_loop3.body pm t d = ok (.cont (u,e)) ∧
      Ready u (i+1) xs ∧ e.val = setOne 3#u8 x (pm.val.testBit i) d.val := by
  obtain ⟨u,g,r⟩ := take_more t i x xs h hi
  obtain ⟨z,e,write,eq,s⟩ := digit_write d 3#u8 x (pm.val.testBit i) hx
  refine ⟨u,e,?_,r,s⟩
  unfold readNext at g
  simp only [wots_mt_unrank_loop3.body,g,bind_ok,Aeneas.Std.uncurry,bit_read pm i hi,lift,to_index]
  erw [bit_test pm i,write,bind_ok,eq,bind_ok]

theorem last_end (t : Reader) (i : Nat) (pm : U64) (d : Dig) (h : Ready t i []) :
    wots_mt_unrank_loop3.body pm t d = ok (.done d) := by
  have g := take_empty t i h
  unfold readNext at g
  simp only [wots_mt_unrank_loop3.body,g,bind_ok,Aeneas.Std.uncurry]

theorem last_run (pm : U64) (t : Reader) (i : Nat) (xs : List U8) (d : Dig)
    (r : Ready t i xs) (safe : SafeList xs) (hi : i+xs.length ≤ 64) :
    ∃ e, wots_mt_unrank_loop3 t pm d = ok e ∧
      e.val = paint 3#u8 (select pm.val true i xs) d.val := by
  induction xs generalizing t i d with
  | nil =>
    refine ⟨d,?_,rfl⟩
    rw [wots_mt_unrank_loop3,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [last_end t i pm d r,bind_ok]
  | cons x xs ih =>
    rw [List.length_cons] at hi
    obtain ⟨u,e,p,ru,v⟩ := last_step t i x xs pm d r (safe x (by simp)) (by omega)
    obtain ⟨z,q,w⟩ := ih u (i+1) e ru (fun y hy => safe y (List.mem_cons_of_mem _ hy)) (by omega)
    refine ⟨z,?_,by rw [w,v,paint_step]⟩
    rw [wots_mt_unrank_loop3,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [p,bind_ok]
    exact q

end Blincs.Direct
#print axioms Blincs.Direct.last_step
#print axioms Blincs.Direct.last_end
#print axioms Blincs.Direct.last_run
