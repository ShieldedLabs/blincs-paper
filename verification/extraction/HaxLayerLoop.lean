import HaxLayerState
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

theorem layer_loop (M : Type) (f : InputReader S E) (w : WotsFrame) (v : Dig)
    (hv : v.val.map UScalar.val = wotsMtBytes (nodeOf w.digest)) (m : Intermediate)
    (it : NodesIt) (b : NodesIt → NodesIt) (xs : List ShortBlock)
    (h : pending it = xs) (len : it.count.val+xs.length = 4) (stored : Filled w it b)
    (s : S) (res : Except (E × S) S) (read : Requests f s (w.frames.drop it.count.val) res)
    (g x : Roots) (t : Counters16) (idx : ShortBlock) (o : Roots) (c : Ctr4) :
    stream_wots_layer_loop M f m.from_slice (fun y => y) (fun y => y.iter) it b
        (keyed w.p) w.a.l w.a.t w.a.b s v g x t idx o c =
      ok (streamOutcome M (shortOf w.key) res) := by
  induction xs generalizing it b s g x t idx o c with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at len
    have drop {X : Type} (d : Fin 4 → X) : (List.ofFn d).drop it.count.val = [] := by
      rw [List.drop_eq_nil_of_le (by rw [List.length_ofFn,len])]
    have fin := stored it (by rw [h,drop])
    rw [WotsFrame.frames,drop] at read
    cases read
    have final := layer_stop M f w v m it b s h fin g x t idx o c
    unfold stream_wots_layer_loop;rw [loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [final,bind_ok];rfl
  | cons x0 xs ih =>
    rw [List.length_cons] at len
    let j : Fin 4 := ⟨it.count.val,by omega⟩
    obtain ⟨next,nb,nt,hj,num,back⟩ := nodes_more it x0 xs h (by omega)
    rw [WotsFrame.frames,show it.count.val = j.val from rfl,layer_drop] at read
    cases read with
    | fault bad =>
      rw [frame_size] at bad
      have step := layer_fault M f w v m it next b nb x0 nt s _ _ bad g x t idx o c
      unfold stream_wots_layer_loop;rw [loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      erw [step,bind_ok];rfl
    | more piece rest =>
      obtain ⟨r,y,a,b',q,d,step⟩ := layer_step M f w v hv m it next b nb x0 j rfl nt
        s _ piece g x t idx o c
      have filled := layer_filled w it next b nb j rfl num back stored
      have run := ih next _ hj (by omega) filled _ (by rw [num];exact rest) r y a b' q d
      unfold stream_wots_layer_loop;rw [loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      erw [step,bind_ok]
      exact run

end Blincs.Direct
#print axioms Blincs.Direct.layer_loop
