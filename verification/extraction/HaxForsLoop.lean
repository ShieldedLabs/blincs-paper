import HaxForsFrame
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

theorem fors_loop (M : Type) (f : InputReader S E) (w : ForsFrame)
    (a : SharedIt U16) (xs : List U16)
    (h : unvisited a = xs) (len : a.count.val + xs.length = 16)
    (ix : xs = (List.ofFn w.index).drop a.count.val)
    (s : S) (res : Except (E × S) S) (read : Requests f s (w.remaining a.count.val) res)
    (r : Roots) (stored : HasRoots w r a.count.val) (sec sib : ShortBlock) (pair : Input) :
    stream_fors_loop M f a (keyed w.p) w.j s r sec sib pair =
      ok (streamOutcome M (shortOf w.key) res) := by
  induction xs generalizing a s r sec sib pair with
  | nil =>
    rw [List.length_nil,Nat.add_zero] at len
    rw [len] at stored
    rw [ForsFrame.remaining,len,List.drop_eq_nil_of_le (by rw [List.length_ofFn]),List.flatMap_nil] at read
    cases read
    have z := fors_done M f w a h s r stored sec sib pair
    unfold stream_fors_loop
    rw [loop.eq_def]
    dsimp only [Aeneas.Std.uncurry]
    erw [z,bind_ok];rfl
  | cons x xs ih =>
    rw [List.length_cons] at len
    let i : Fin 16 := ⟨a.count.val,by omega⟩
    rw [show a.count.val = i.val from rfl,fors_drop,List.cons.injEq] at ix
    obtain ⟨rfl,rest⟩ := ix
    obtain ⟨next,nt,us,n⟩ := shared_more a (w.index i) xs h (by omega)
    rw [show a.count.val = i.val from rfl,fors_remaining] at read
    rcases request_split read with ⟨u,piece,more⟩|⟨e,u,bad,rfl⟩
    · obtain ⟨y,b,c,step,wr⟩ := fors_piece M f w.p w.j w.bound (w.piece i) a next nt i.isLt
        s _ piece r sec sib pair
      have ready := store_root w r y i stored wr
      have run := ih next us (by omega) (by rw [n];exact rest) u (by rw [n];exact more)
        y (by rw [n];exact ready) (w.piece i).secret b c
      unfold stream_fors_loop
      rw [loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      erw [step,bind_ok]
      exact run
    · have step := fors_piece M f w.p w.j w.bound (w.piece i) a next nt i.isLt s _ bad r sec sib pair
      unfold recordsRoot at step
      unfold stream_fors_loop
      rw [loop.eq_def]
      dsimp only [Aeneas.Std.uncurry]
      erw [step,bind_ok];rfl

theorem stream_fors_correct (M : Type) (f : InputReader S E) (w : ForsFrame)
    (s : S) (res : Except (E × S) S) (read : Requests f s w.frames res) :
    stream_fors M f (keyed w.p) w.j w.indices s =
      ok (streamOutcome M (shortOf w.key) res) := by
  let it := sharedIt w.indices.to_slice
  let r : Roots := Array.repeat 16#usize emptyNode
  have data : unvisited it = List.ofFn w.index := by
    change w.indices.to_slice.val = _
    rw [arr_val,ForsFrame.indices,Array.make_val]
  have z : it.count.val = 0 := rfl
  have good := fors_loop M f w it _ data (by rw [z,List.length_ofFn]) (by rw [z,List.drop_zero])
    s res read r (by rw [z];intro i h;omega) emptyNode emptyNode (Array.repeat 32#usize 0#u8)
  simp only [stream_fors,new_buf,repeat_nodes,bind_ok,
    core.array.Array.as_slice,rust_primitives.slice.array_as_slice,
    core.slice.Slice.iter,rust_primitives.sequence.seq_from_slice,
    core.iter.traits.iterator.Iterator.enumerate.default,core.iter.adapters.enumerate.Enumerate.new]
  erw [bind_ok,bind_ok]
  exact good

end Blincs.Direct
#print axioms Blincs.Direct.fors_loop
#print axioms Blincs.Direct.stream_fors_correct
