import HaxEnumerate
import HaxRewrite
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets
open BlincsBytesIter

def defaultDigit (m i : Nat) : U8 := if m.testBit i then 0#u8 else 4#u8
def defaults (m i n : Nat) := (List.range' i n).map (defaultDigit m)

theorem defaults_len (m i n : Nat) : (defaults m i n).length = n := by simp [defaults]
theorem defaults_more (m i n : Nat) :
    defaults m i (n+1) = defaultDigit m i :: defaults m (i+1) n := by
  rw [defaults,List.range'_succ,List.map_cons];rfl

theorem mut_step (pm : U64) (a : Dig) (t u : Counted)
    (back : Counted → Counted) (x : U8) (w : byteBack) (pre : List U8)
    (okStep : BlincsBytesIter.next t = ok (some (t.count,x),u,w))
    (hi : t.count.val < 64) (s : Stored a pre) (le : pre.length ≤ t.count.val) :
    let i := t.count.val
    let pre' := pushIf pre (un8 i) (!pm.val.testBit i)
    let update := fun e => back (w e (some (t.count,defaultDigit pm.val i)))
    ∃ b, wots_mt_unrank_loop0.body pm t back a (us pre.length) =
      ok (.cont (u,update,b,us pre'.length)) ∧ Stored b pre' := by
  obtain ⟨b,e,h⟩ := push_store a pre (un8 t.count.val) (!pm.val.testBit t.count.val) s
    (by simp;omega)
  have eq : t.count = us t.count.val := UScalar.eq_of_val_eq (usval _ (by omega)).symm
  have shift := bit_read pm _ hi
  rw [← eq] at shift
  refine ⟨b,?_,h⟩
  simp only [wots_mt_unrank_loop0.body,okStep,bind_ok,Aeneas.Std.uncurry,shift,lift,
    n8 t.count (by omega),core.result.Result.expect,e,push_len]
  erw [bit_test pm t.count.val,oneIf_ok,bind_ok,bit_bool]
  cases z : pm.val.testBit t.count.val <;>
    simp only [bind_ok,Aeneas.Std.uncurry,Bool.false_eq_true,ite_false,ite_true,minus_bit,
      plus_bit pre.length _ (by omega),defaultDigit,z,core.option.Option.Some]

theorem mut_stop (pm : U64) (a : Dig) (t : Counted) (back : Counted → Counted) (p : Usize)
    (h : byteData t = []) :
    wots_mt_unrank_loop0.body pm t back a p = ok (.done (a,back t)) := by
  simp only [wots_mt_unrank_loop0.body,bytes_empty t h,bind_ok,Aeneas.Std.uncurry,core.option.Option.None]

theorem mut_run (pm : U64) (t : Counted) (back : Counted → Counted) (a : Dig)
    (pre : List U8) (n : Nat) (h : Stored a pre) (le : pre.length ≤ t.count.val)
    (len : (byteData t).length = n) (cnt : t.count.val + n = 64) :
    ∃ b out, wots_mt_unrank_loop0 t back pm a (us pre.length) = ok (b,back out) ∧
      byteData out = defaults pm.val t.count.val n ∧
      Stored b (pre ++ select pm.val false t.count.val (channels t.count.val n)) := by
  induction n generalizing t back a pre with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero len
    refine ⟨a,t,?_,by rw [e];rfl,by simpa only [channels,List.range'_zero,List.map_nil,
      select,List.append_nil] using h⟩
    rw [wots_mt_unrank_loop0,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [mut_stop pm a t back _ e,bind_ok]
  | succ n ih =>
    obtain ⟨x,u,w,g,l,c,z⟩ := bytes_step t (by omega) (by omega)
    obtain ⟨b,e,hb⟩ := mut_step pm a t u back x w pre g (by omega) h le
    let f := fun y => back (w y (some (t.count,defaultDigit pm.val t.count.val)))
    have new_len : (pushIf pre (un8 t.count.val) (!pm.val.testBit t.count.val)).length ≤ u.count.val := by
      rw [push_len]
      cases pm.val.testBit t.count.val <;> simp <;> omega
    obtain ⟨a',out,eq_out,bytes,stored⟩ := ih u f b _ hb new_len (by omega) (by omega)
    refine ⟨a',w out (some (t.count,defaultDigit pm.val t.count.val)),?_,?_,?_⟩
    · rw [wots_mt_unrank_loop0,loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      erw [e,bind_ok]
      exact eq_out
    · erw [z _ _ (by rw [bytes,defaults_len]; omega),bytes,c,defaults_more]
    · rw [chans,← join_leave,← c]
      exact stored

noncomputable def firstReader : Counted :=
  ⟨(Array.repeat 64#usize 4#u8).to_slice,0#usize⟩

theorem mut_full (pm : U64) :
    ∃ a t, wots_mt_unrank_loop0 firstReader (fun e => e) pm (Array.repeat 64#usize 0#u8) 0#usize =
      ok (a,t) ∧ byteData t = defaults pm.val 0 64 ∧ Stored a (no pm.val (channels 0 64)) := by
  have h : (byteData firstReader).length = 64 := by
    unfold byteData firstReader
    dsimp only
    erw [slice_val,Array.property];simp
  have g := mut_run pm firstReader (fun e => e) (Array.repeat 64#usize 0#u8) [] 64
    (empty_stored _) (Nat.zero_le _) h rfl
  simpa only [show firstReader.count.val = 0 by rfl,List.nil_append,zero_us,List.length_nil,no] using g

end Blincs.Direct
#print axioms Blincs.Direct.mut_run
#print axioms Blincs.Direct.mut_full
#print axioms Blincs.Direct.defaults_len
#print axioms Blincs.Direct.defaults_more
#print axioms Blincs.Direct.mut_step
#print axioms Blincs.Direct.mut_stop
