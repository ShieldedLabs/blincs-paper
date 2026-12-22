import HaxCaptureScan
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

def WotsAt.stepCtr (a : WotsAt) (q : Fin 16) (s : Nat) := un64 (a.addr (q.val*4) s)

theorem capture_counter (a : WotsAt) (q : Fin 16) (s : U8) (hs : s.val < 4) :
    blincs_verify.__internal.t_wots_chain a.l a.t a.b (un8 (q.val*4)) s =
      ok (a.stepCtr q s.val) := by
  have z : (un8 (q.val*4)).val = q.val*4 := num_val _ _ (show q.val*4 < 256 by omega)
  rw [wchain_addr a _ _ (by rw [z];omega) hs,z];rfl

theorem capture_start (a : WotsAt) (q : Fin 16) (s : Nat) (hs : s < 4) :
    (a.stepCtr q s).val = a.addr (q.val*4) 0+s := by
  have val : (a.stepCtr q s).val = a.addr (q.val*4) s :=
    num_val _ _ (wchain_bound a (q.val*4) s (by omega) hs)
  have e := wchain_linear a q.val 0 s
  rw [Nat.zero_mul,Nat.zero_add,Nat.add_zero] at e
  exact val.trans e.symm

theorem step_lane (a : WotsAt) (q : Fin 16) (i : Fin 4) (s : Nat) (hs : s < 4) :
    (BlincsViews.offset (a.stepCtr q s) (i.val*4+0)).val = a.addr (chainNo q i).val s := by
  apply offset_exact
  · have linear : ∀ (z x y : Nat), z+x+(y+0) = z+(y+x) := by intros;omega
    exact (congrArg (fun n => n+(i.val*4+0)) (capture_start a q s hs)).trans
      ((linear _ _ _).trans (wchain_linear a q.val i.val s))
  · exact wchain_bound a _ _ (chainNo q i).isLt hs

theorem capture_room (a : WotsAt) (q : Fin 16) (s : Nat) :
    (a.stepCtr q s).val%4+1 ≤ 4 := Nat.mod_lt _ (by decide)

theorem advance_lane (u : Capture) (q : Fin 16) (i : Fin 4) (s : Nat) (hs : s < 4)
    (x : ShortBlock) (hx : nodeOf x = u.point s (chainNo q i)) :
    nodeOf ((keyed u.p).chain (u.a.stepCtr q s) 4#u32 i.val (1#u32).val x) =
      u.point (s+1) (chainNo q i) := by
  have e : u.point (s+1) (chainNo q i) =
      u.a.step u.p (chainNo q i) s (nodeOf x) := by
    rw [hx,Capture.point,chainIter_split,Nat.zero_add];rfl
  rw [e]
  simp only [TreeHasher.chain,show (1#u32).val = 1 by rfl,chainIter,keyed,first_half,
    show (4#u32).val = 4 by rfl,step_lane _ _ _ _ hs]
  rfl

theorem four_at (y : Fin 4 → ShortBlock) (i : Fin 4) : (fourNodes y)[i.val]? = some (y i) := by
  have e : fourNodes y = List.ofFn y := by simp only [List.ofFn_succ,List.ofFn_zero];rfl
  rw [e,List.getElem?_ofFn,dite_eq_left i.isLt]

theorem advance_group (u : Capture) (q : Fin 16) (s : Nat) (hs : s < 4)
    (a b : Intermediate) (data : HoldsGroup u q s a) :
    ∃ t, HashEngine.compress_chains_16_strided (engineFor u.p) a.to_slice
      (u.a.stepCtr q s) 4#u32 1#u32 b.to_slice = ok t ∧
      HoldsGroup u q (s+1) (b.from_slice t) := by
  have size : a.to_slice.val.length = 4 := by rw [arr_val,a.property];rfl
  have sz : a.to_slice.val.length = b.to_slice.val.length := by rw [size,arr_val,b.property];rfl
  obtain ⟨t,e,r⟩ := compress_chains_16_strided_correct u.p _ (u.a.stepCtr q s) 4#u32 1#u32 _
    sz (capture_room u.a q s)
  obtain ⟨y,hy,g⟩ := strided_four u.p _ size (u.a.stepCtr q s) 1#u32
  have z := r.trans hy
  have l : t.val.length = (4#usize).val := by rw [z];rfl
  refine ⟨t,e,?_⟩
  intro i
  obtain ⟨x,hit,val⟩ := data i
  refine ⟨y i,by rw [Array.from_slice_val _ _ l,z,four_at],?_⟩
  rw [g i x (by rw [arr_val,hit])]
  exact advance_lane u q i s hs x val

end Blincs.Direct
#print axioms Blincs.Direct.capture_counter
#print axioms Blincs.Direct.capture_start
#print axioms Blincs.Direct.step_lane
#print axioms Blincs.Direct.capture_room
#print axioms Blincs.Direct.advance_lane
#print axioms Blincs.Direct.four_at
#print axioms Blincs.Direct.advance_group
