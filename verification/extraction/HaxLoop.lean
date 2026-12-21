import HaxWindow
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify BlincsIter
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem active (x : Input) (it it' : Counted) (back : Counted → Counted) (z : U16)
    (write : putBack) (hi : it.count.val < 16)
    (hn : BlincsIter.next it = ok (core.option.Option.Some (it.count,z),it',write)) :
    parse_selector_loop.body x it back =
      ok (.cont (it',fun t => back (write t (core.option.Option.Some (it.count,word x it.count.val))))) := by
  have ae : FORS_A.val = 11 := by rw [FORS_A]; simp
  have bt : it.count.val * FORS_A.val < 2^32 := by rw [ae];omega
  have bt' : it.count.val * 11 < 2^32 := by omega
  let b := (it.count.val*11) >>> 3
  have hb : b < 21 := by unfold b; rw [Nat.shiftRight_eq_div_pow]; omega
  have hv : (us b).val = b := usval _ (by omega)
  have p1 : (us b).val + (1#usize).val < 2^32 := by rw [hv];simp;omega
  have p2 : (us b).val + (2#usize).val < 2^32 := by rw [hv];simp;omega
  have h1 : (us (b+1)).val = b+1 := usval _ (by omega)
  have h2 : (us (b+2)).val = b+2 := usval _ (by omega)
  rw [parse_selector_loop.body,hn]
  erw [bind_ok]
  simp only [Aeneas.Std.uncurry,core.option.Option.Some]
  simp only [bind_ok,times _ _ bt,ae,offset,usval _ bt',lift,
    core.U32.Insts.CoreConvertFromU8.from,shift8,shift16,
    shiftLow,fors_mask,core.U32.Insts.CoreConvertFromU16.from]
  erw [read_ok x (us b) (by omega),plus _ _ p1,plus _ _ p2]
  erw [hv,show (1#usize).val=1 by simp,show (2#usize).val=2 by simp]
  simp only [bind_ok]
  erw [read_ok x (us (b+1)) (by omega),read_ok x (us (b+2)) (by omega),h1,h2]
  simp only [bind_ok]
  erw [combine x it.count.val, narrow_ok _ (window_bound _ _)]
  simp only [bind_ok,core.result.Result.expect]
  rfl

theorem exhausted (x : Input) (it : Counted) (back : Counted → Counted) (h : data it = []) :
    parse_selector_loop.body x it back = ok (.done (back it)) := by
  simp only [parse_selector_loop.body,next_empty it h,bind_ok,Aeneas.Std.uncurry,core.option.Option.None]

theorem run (x : Input) (it : Counted) (back : Counted → Counted) (n : Nat)
    (len : (data it).length = n) (count : it.count.val + n = 16) :
    ∃ t, parse_selector_loop it back x = ok (back t) ∧
      data t = List.ofFn (fun i : Fin n => word x (it.count.val + i.val)) := by
  induction n generalizing it back with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero len
    refine ⟨it,?_,by simp [e]⟩
    rw [parse_selector_loop,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [exhausted x it back e,bind_ok]
  | succ n ih =>
    obtain ⟨z,u,write,hn,hl,hc,hw⟩ := next_step it (by omega) (by omega)
    let f := fun t => back (write t (core.option.Option.Some (it.count,word x it.count.val)))
    obtain ⟨t,ht,dt⟩ := ih u f (by omega) (by omega)
    refine ⟨write t (core.option.Option.Some (it.count,word x it.count.val)),?_,?_⟩
    · rw [parse_selector_loop,loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      erw [active x it u back z write (by omega) hn]
      erw [bind_ok]
      simp only [parse_selector_loop] at ht
      exact ht
    · rw [hw _ _ (by rw [dt,List.length_ofFn]; omega),dt,List.ofFn_succ]
      simp only [hc,Fin.val_zero,Nat.add_zero,Fin.val_succ]
      congr 2
      funext i
      congr 1; omega

end Blincs.Direct
#print axioms Blincs.Direct.exhausted
#print axioms Blincs.Direct.run
#print axioms Blincs.Direct.active
