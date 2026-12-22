import HaxFieldList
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

theorem put_join (out : FrameBuf) (off : Nat) (xs ys : List U8)
    (fit : off+xs.length+ys.length ≤ 6656) :
    putBytes (putBytes out off xs) (off+xs.length) ys = putBytes out off (xs++ys) := by
  apply Std.Array.ext
  have before : (out.val.take off ++ xs).length = off+xs.length := by
    rw [List.length_append,List.length_take,out.property];change min off 6656 + _ = _;omega
  rw [put_exact _ _ _ fit,put_exact _ _ _ (by omega),put_exact out off _ (by rw [List.length_append];omega),
    List.take_append_of_le_length (by omega),List.take_of_length_le (by omega),
    List.drop_append,List.drop_of_length_le (by omega),List.nil_append,before,List.drop_drop,List.length_append]
  rw [show off+xs.length+(off+xs.length+ys.length-(off+xs.length)) = off+(xs.length+ys.length) by omega,
    List.append_assoc (out.val.take off) xs ys]

theorem put_empty (out : FrameBuf) (off : Nat) (lim : off ≤ 6656) :
    putBytes out off [] = out := by
  apply Std.Array.ext
  rw [put_exact _ _ _ lim,List.append_nil,List.length_nil,Nat.add_zero,List.take_append_drop]

structure FSeries where
  sk : SecretKey
  p : Seed
  j : U32
  hj : j.val < 2^30
  idx : Fin 16 → U16
  bound : ∀ i, (idx i).val < 2048

def FSeries.tree (s : FSeries) (i : Fin 16) : FSign :=
  ⟨s.sk,s.p,s.j,s.hj,i,s.idx i,s.bound i⟩
def FSeries.frame (s : FSeries) : ForsFrame := ⟨s.p,s.j,s.hj,fun i => (s.tree i).piece⟩
def FSeries.chunk (s : FSeries) (i : Fin 16) := wire16 (s.tree i).parts
def FSeries.bytes (s : FSeries) (n : Nat) := ((List.ofFn s.chunk).take n).flatten
def FSeries.out (s : FSeries) (a : FrameBuf) (n : Nat) := putBytes a 32 (s.bytes n)

theorem series_next (s : FSeries) (i : Fin 16) :
    s.bytes (i.val+1) = s.bytes i.val ++ s.chunk i := by
  rw [FSeries.bytes,FSeries.bytes,List.take_succ_eq_append_getElem
    (by rw [List.length_ofFn];exact i.isLt),List.getElem_ofFn,List.flatten_append]
  simp

theorem series_size (s : FSeries) (n : Nat) (h : n ≤ 16) : (s.bytes n).length = n*192 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series_next s ⟨n,h⟩,List.length_append,FSeries.chunk,wire16_len,parts_length]
    have := ih (by omega)
    change (s.bytes n).length+12*16 = _
    omega

theorem series_output (s : FSeries) (out : FrameBuf) (i : Fin 16) :
    (s.tree i).record (s.out out i.val) = s.out out (i.val+1) := by
  have v := series_size s i.val (by omega)
  have e : (s.tree i).start*16 = 32+(s.bytes i.val).length := by
    change (2+i.val*12)*16 = _;omega
  rw [record_bytes,e,FSeries.out,FSeries.out,series_next,put_join]
  · rfl
  rw [wire16_len,parts_length];omega

theorem series_wire (s : FSeries) : s.bytes 16 = s.frame.wire := by
  rw [FSeries.bytes,List.take_of_length_le (by rw [List.length_ofFn]),ForsFrame.wire,
    ForsFrame.frames,ForsFrame.remaining,List.drop_zero,List.flatMap_def,List.flatten_flatten,
    List.map_ofFn,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  exact piece_bytes _

end Blincs.Direct
#print axioms Blincs.Direct.put_join
#print axioms Blincs.Direct.put_empty
#print axioms Blincs.Direct.series_next
#print axioms Blincs.Direct.series_size
#print axioms Blincs.Direct.series_output
#print axioms Blincs.Direct.series_wire
