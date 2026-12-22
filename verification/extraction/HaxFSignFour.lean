import HaxFSignStep
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open ControlFlow


variable {S E : Type}
open blincs.compact BlincsNodes blincs.one_time
variable {H : Usize}
open blincs.few_time

/-- Walk a shared Rust enumeration of a finite vector. The invariant
    can include the entire remaining computation and all output state. -/
theorem shared_all {X A : Type} {n : Nat} (small : n < 2^32) (x : Fin n → X) (s : Slice X)
    (xs : s.val = List.ofFn x) (run : Nat → SharedIt X → A) (res : A)
    (step : ∀ (k : Fin n) (it j : SharedIt X), it.count.val = k.val →
      sharedNext X it = ok (some (it.count,x k),j) → run k.val it = run (k.val+1) j)
    (last : ∀ (it j : SharedIt X), sharedNext X it = ok (none,j) → run n it = res) :
    run 0 (sharedIt s) = res := by
  have pref (k : Nat) (hk : k ≤ n) : ∃ it : SharedIt X, run 0 (sharedIt s) = run k it ∧
      it.count.val = k ∧ unvisited it = (List.ofFn x).drop k := by
    induction k with
    | zero => exact ⟨sharedIt s,rfl,rfl,xs⟩
    | succ k ih =>
      obtain ⟨it,eq,e,g⟩ := ih (by omega)
      rw [List.drop_eq_getElem_cons (by rw [List.length_ofFn];omega),List.getElem_ofFn] at g
      obtain ⟨j,nt,tail,cnt⟩ := shared_more it _ _ g (by omega)
      exact ⟨j,eq.trans (step ⟨k,hk⟩ it j e nt),by omega,tail⟩
  obtain ⟨it,eq,_,g⟩ := pref n le_rfl
  rw [List.drop_of_length_le (by rw [List.length_ofFn])] at g
  obtain ⟨j,nt⟩ := shared_done it g
  exact eq.trans (last it j nt)

theorem raw_four (u : FSign) (out : FrameBuf) (q : Nat) (hq : q < 512)
    (s : Slice ShortBlock) (hs : s.val = fourNodes (u.raw4 q)) :
    RawLoop (sharedIt s) (u.image out (q*4) (q*4)) u.target u.base (us (q*4)) =
      ok (u.image out (q*4+4) (q*4)) := by
  rw [← four_list] at hs
  refine shared_all (by decide : 4 < 2^32) (u.raw4 q) s hs (rawAt u out q)
    (ok (u.image out (q*4+4) (q*4))) (raw_next u out q hq) ?_
  intro it j nt
  unfold sharedNext at nt
  rw [rawAt,RawLoop,fors_sign_compact_loop0_loop0_loop0,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [fors_sign_compact_loop0_loop0_loop0.body]
  erw [nt,bind_ok,bind_ok]

theorem leaf_four (u : FSign) (out : FrameBuf) (q : Nat) (hq : q < 512)
    (s : Slice ShortBlock) (hs : s.val = fourNodes (u.leaf4 q)) :
    LeafLoop (sharedIt s) u.j (u.image out (q*4+4) (q*4)) (engineFor u.p) u.t u.target u.base
      (u.stack (q*4)).state (us (q*4)) =
      ok (u.image out (q*4+4) (q*4+4),(u.stack (q*4+4)).state) := by
  rw [← four_list] at hs
  refine shared_all (by decide : 4 < 2^32) (u.leaf4 q) s hs (leafAt u out q)
    (ok (u.image out (q*4+4) (q*4+4),(u.stack (q*4+4)).state)) (leaf_next u out q hq) ?_
  intro it j nt
  unfold sharedNext at nt
  rw [leafAt,LeafLoop,fors_sign_compact_loop0_loop0_loop1,loop.eq_def]
  dsimp only [Aeneas.Std.uncurry]
  rw [fors_sign_compact_loop0_loop0_loop1.body]
  erw [nt,bind_ok,bind_ok]

end Blincs.Direct
#print axioms Blincs.Direct.shared_all
#print axioms Blincs.Direct.raw_four
#print axioms Blincs.Direct.leaf_four
