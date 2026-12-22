import HaxFlags
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Blincs.Buckets

def pushIf (l : List U8) (x : U8) (b : Bool) := if b then l ++ [x] else l

theorem push_len (l : List U8) (x : U8) (b : Bool) :
    (pushIf l x b).length = l.length+b.toNat := by cases b <;> simp [pushIf]

theorem join_take (pm i : Nat) (ys : List U8) (x : U8) (xs : List U8) :
    pushIf ys x (pm.testBit i) ++ select pm true (i+1) xs =
      ys ++ select pm true i (x::xs) := by
  cases h : pm.testBit i <;> simp [h,pushIf,select]

theorem join_leave (pm i : Nat) (ys : List U8) (x : U8) (xs : List U8) :
    pushIf ys x (!pm.testBit i) ++ select pm false (i+1) xs =
      ys ++ select pm false i (x::xs) := by
  cases h : pm.testBit i <;> simp [h,pushIf,select]

theorem push_store {n : Usize} (a : Buf n) (xs : List U8) (x : U8) (keep : Bool)
    (h : Stored a xs) (lt : xs.length < n.val) :
    ∃ b, Array.update a (us xs.length) x = ok b ∧ Stored b (pushIf xs x keep) := by
  obtain ⟨b,e,hn,hy⟩ := write_prefix a xs x h lt
  exact ⟨b,e,by cases keep <;> [exact hn; exact hy]⟩

def channels (i n : Nat) : List U8 := (List.range' i n).map un8

theorem chans (i n : Nat) : channels i (n+1) = un8 i :: channels (i+1) n := by
  rw [channels,List.range'_succ,List.map_cons];rfl

theorem channel_count (i n : Nat) : (channels i n).length = n := by
  simp [channels]

theorem zero_us : us 0 = 0#usize := by rfl
theorem last_us : us 64 = 64#usize := UScalar.eq_of_val_eq (by rw [usval _ (by decide)];simp)

theorem fill_step (pm : U64) (i : Nat) (a : Buf 42#usize) (xs : List U8)
    (h : Stored a xs) (le : xs.length ≤ 41) (hi : i < 64) :
    let ys := pushIf xs (un8 i) (!pm.val.testBit i)
    ∃ b, wots_mt_unrank_active_loop.body pm (rg i 64) a (us xs.length) =
      ok (.cont (rg (i+1) 64,b,us ys.length)) ∧ Stored b ys := by
  have lt : xs.length < (42#usize).val := by simp;omega
  obtain ⟨b,e,st⟩ := push_store a xs (un8 i) (!pm.val.testBit i) h lt
  refine ⟨b,?_,st⟩
  rw [wots_mt_unrank_active_loop.body]
  have g := range_more i 64 hi (by decide)
  unfold nextRange at g
  erw [g,bind_ok]
  simp only [Aeneas.Std.uncurry,bit_read _ i hi,lift,bind_ok,as_byte i hi,
    core.result.Result.expect,e,push_len]
  erw [bit_eq pm i,oneIf_ok,bind_ok,plus_bit _ _ (by omega),bind_ok]

theorem fill_stop (pm : U64) (a : Buf 42#usize) (n : Usize) :
    wots_mt_unrank_active_loop.body pm (rg 64 64) a n = ok (.done (a,n)) := by
  rw [wots_mt_unrank_active_loop.body]
  have g := range_stop 64
  unfold nextRange at g
  erw [g,bind_ok]
  rfl

theorem fill_run (pm : U64) (i n : Nat) (a : Buf 42#usize) (xs ys : List U8)
    (h : Stored a xs) (sum : i+n=64) (len : ys.length = 41)
    (goal : xs ++ select pm.val false i (channels i n) = ys) :
    ∃ b, wots_mt_unrank_active_loop (rg i 64) pm a (us xs.length) =
      ok (b,41#usize) ∧ Stored b ys := by
  induction n generalizing i a xs with
  | zero =>
    have eq : i = 64 := by omega
    subst i
    have t : xs = ys := by simpa only [channels,List.range'_zero,List.map_nil,select,List.append_nil] using goal
    subst xs
    refine ⟨a,?_,h⟩
    rw [wots_mt_unrank_active_loop,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [fill_stop,bind_ok,len]
    have hu : us 41 = 41#usize := UScalar.eq_of_val_eq (by rw [usval _ (by decide)];simp)
    rw [hu]
  | succ n ih =>
    have le : xs.length ≤ 41 := by
      have k := congrArg List.length goal
      rw [List.length_append] at k
      omega
    obtain ⟨b,e,t⟩ := fill_step pm i a xs h le (by omega)
    rw [chans] at goal
    obtain ⟨c,f,u⟩ := ih (i+1) b _ t (by omega) (by rw [join_leave];exact goal)
    refine ⟨c,?_,u⟩
    rw [wots_mt_unrank_active_loop,loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [e,bind_ok]
    exact f

theorem first (pm : U64) (h : (no pm.val (channels 0 64)).length = 41)
    (a : Buf 42#usize) :
    ∃ b, wots_mt_unrank_active_loop ⟨0#usize,64#usize⟩ pm a 0#usize =
      ok (b,41#usize) ∧ Stored b (no pm.val (channels 0 64)) := by
  have g := fill_run pm 0 64 a [] _ (empty_stored a) rfl h rfl
  simpa only [rg,last_us,List.length_nil,zero_us] using g

end Blincs.Direct
#print axioms Blincs.Direct.fill_run
#print axioms Blincs.Direct.first
#print axioms Blincs.Direct.push_len
#print axioms Blincs.Direct.join_take
#print axioms Blincs.Direct.join_leave
#print axioms Blincs.Direct.push_store
#print axioms Blincs.Direct.chans
#print axioms Blincs.Direct.channel_count
#print axioms Blincs.Direct.fill_step
#print axioms Blincs.Direct.fill_stop
