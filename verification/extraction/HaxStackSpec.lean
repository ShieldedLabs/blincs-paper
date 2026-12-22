import HaxStackTrace
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open blincs.compact BlincsNodes

def ParentContract (p : Seed) (a : Address) (f : Cache.Hash Node) (height : Nat) : Prop :=
  ∀ h rem i, 0 < h → h + rem = height → i < 2^rem → ∀ x y : Node,
    (halves (short p (x.val ++ y.val) (a h i).val)).1 = f h i x y

def PushEffects (d : Pushed) (h n : Nat) (before after : Stack.Frames Node n) : Prop :=
  Fits d.slots d.root n after ∧
    ∀ l u, l ≤ n → replayAt d.events (h+l) u (Stack.lookup n before l u) =
      Stack.lookup n after l u

theorem fits_cons (n : Nat) (y : ShortBlock) (ys : List ShortBlock) (r : ShortBlock)
    (f : Stack.Frame Node) (t : Stack.Frames Node n) :
    Fits (y::ys) r (n+1) (f,t) ↔ nodeOf y = f.pending ∧ Fits ys r n t := by
  simp only [Fits,frameSlots,Stack.peek,List.map_cons,List.cons.injEq,and_assoc]

theorem write_here (h i : Usize) (x : ShortBlock) (u : Nat) (f : Stack.Frame Node) :
    writtenAt h.val u (f.written u) (h,i,x) =
      (Stack.visit f i.val (nodeOf x)).written u := by
  simp [writtenAt,Stack.visit,eq_comm]

theorem merge_correct (p : Seed) (a : Address) (f : Cache.Hash Node) (d : Nat)
    (contract : ParentContract p a f d) (h i : Usize) (n : Nat)
    (depth : h.val + (n+1) = d) (limit : d ≤ 16) (hi : i.val < 2^(n+1)) (y x : ShortBlock) :
    nodeOf (mergeAt p a (nextLevel h) i y x) =
      f (h.val+1) (i.val >>> 1) (nodeOf y) (nodeOf x) := by
  rw [mergeAt,merge_bytes,next_level_val _ (by omega),up_val]
  apply contract _ n _ (by omega) (by omega)
  rw [Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_succ] at hi
  omega

theorem slot_agreement (p : Seed) (a : Address) (f : Cache.Hash Node) (d : Nat)
    (contract : ParentContract p a f d) (limit : d ≤ 16) (n : Nat)
    (h i : Usize) (depth : h.val+n = d) (hi : i.val < 2^n)
    (xs : List ShortBlock) (r x : ShortBlock) (frames : Stack.Frames Node n)
    (fit : Fits xs r n frames) :
    PushEffects (pushSlots p a r xs h i x) h.val n frames
      (Stack.push f n h.val i.val (nodeOf x) frames) := by
  induction n generalizing h i xs x with
  | zero =>
    have l : xs = [] := List.eq_nil_of_length_eq_zero fit.len
    subst xs
    change Stack.Frame Node at frames
    rw [pushSlots,Stack.push,PushEffects]
    refine ⟨⟨rfl,rfl⟩,?_⟩
    rintro (_|l) u le
    · exact write_here h i x u frames
    · omega
  | succ n ih =>
    change Stack.Frame Node × Stack.Frames Node n at frames
    rcases frames with ⟨fr,t⟩
    obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
      have := fit.len;intro e;rw [e,List.length_nil] at this;omega)
    obtain ⟨vy,rest⟩ := (fits_cons ..).mp fit
    rw [pushSlots,Stack.push]
    by_cases even : i.val &&& 1 = 0
    · rw [ite_eq_left even,ite_eq_left even,PushEffects]
      refine ⟨(fits_cons ..).mpr ⟨rfl,rest⟩,?_⟩
      rintro (_|l) u le
      · exact write_here h i x u fr
      · simp [replayAt,writtenAt,Stack.lookup]
    · rw [ite_eq_right even,ite_eq_right even]
      let z := mergeAt p a (nextLevel h) i y x
      have m : nodeOf z = f (h.val+1) (i.val >>> 1) fr.pending (nodeOf x) := by
        rw [← vy];exact merge_correct p a f d contract h i n depth limit hi y x
      have nh := next_level_val h (by omega)
      have ui : (upIndex i).val < 2^n := by
        rw [up_val,Nat.shiftRight_eq_div_pow]
        rw [Nat.pow_succ] at hi;omega
      have step := ih (nextLevel h) (upIndex i) (by omega) ui ys z t rest
      rw [PushEffects,nh,up_val,m] at step
      refine ⟨(fits_cons ..).mpr ⟨vy,step.1⟩,?_⟩
      rintro (_|l) u le
      · change replayAt (pushSlots p a r ys (nextLevel h) (upIndex i) z).events h.val u
            (writtenAt h.val u (fr.written u) (h,i,x)) = _
        rw [earlier_untouched _ _ _ _ _ _ _ (by rw [rest.len];omega) _ _ (by omega)]
        exact write_here h i x u fr
      · rw [Stack.lookup,Stack.lookup]
        change replayAt (pushSlots p a r ys (nextLevel h) (upIndex i) z).events (h.val+(l+1)) u
          (writtenAt _ u (Stack.lookup n t l u) (h,i,x)) = _
        have e : writtenAt (h.val+(l+1)) u (Stack.lookup n t l u) (h,i,x) = Stack.lookup n t l u :=
          by simp [writtenAt]
        rw [e,show h.val+(l+1) = h.val+1+l by omega]
        exact step.2 l u (by omega)

end Blincs.Direct
#print axioms Blincs.Direct.fits_cons
#print axioms Blincs.Direct.write_here
#print axioms Blincs.Direct.merge_correct
#print axioms Blincs.Direct.slot_agreement
