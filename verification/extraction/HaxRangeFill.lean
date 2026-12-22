import HaxRangeShape
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput

def pairBlocks (k : Seed) (start n : Nat) : List Input :=
  List.ofFn fun i : Fin n => inputOf (short k [] (start+i.val))

theorem pair_len (k : Seed) (start n : Nat) : (pairBlocks k start n).length = n :=
  List.length_ofFn

theorem range_blocks (k : Seed) (t : U64) (n : Nat) (h : t.val+n ≤ 2^64) :
    (List.ofFn fun i : Fin n => (keyed k).block [] (BlincsViews.offset t i.val)) =
      pairBlocks k t.val n := by
  unfold pairBlocks
  apply congrArg List.ofFn
  funext i
  have e : (BlincsViews.offset t i.val).val = t.val+i.val := by
    change (t.val+i.val)%2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  change inputOf (short k [] (BlincsViews.offset t i.val).val) = _
  rw [e]

theorem compress_counter_range_empty_32_correct (k : Seed) (t : U64) (out : Slice Input)
    (h : t.val+out.val.length ≤ 2^64) :
    ∃ v, HashEngine.compress_counter_range_empty_32 (engineFor k) t out = ok v ∧
      v.val = pairBlocks k t.val out.val.length := by
  obtain ⟨v,e,r⟩ := checked_fits (pairBlocks k t.val out.val.length)
    (by rw [pair_len];exact out.property)
  refine ⟨v,?_,r⟩
  have z : (Aeneas.Std.Array.empty U8).to_slice.val = [] := by rfl'
  simp only [HashEngine.compress_counter_range_empty_32,core.array.Array.as_slice,
    rust_primitives.slice.array_as_slice,bind_ok,engineFor,TreeHasher.compress_counter_range,
    z,List.length_nil,Nat.zero_le,ite_true,range_blocks k t _ h,e]

theorem fill_dual_prf_correct (sk : SecretKey) (t : U64) (out : Slice ShortBlock)
    (n : Nat) (even : out.val.length = n*2) (fit : n*32 ≤ Usize.max)
    (h : t.val+n ≤ 2^64) :
    ∃ v, sk.fill_dual_prf t out = ok v ∧ sk.fill_dual_prf_core t out = ok v ∧
      v.val = expandPairs (pairBlocks (bytesOf sk.sk_seed) t.val n) := by
  obtain ⟨s,es,vs⟩ := flat_mut out (by omega)
  have len : s.val.length = n*32 := by rw [vs,wire16_len];omega
  obtain ⟨b,rem,eb,lb,vr,empty⟩ := chunk_mut s n len
  obtain ⟨v,ev,vv⟩ := compress_counter_range_empty_32_correct (bytesOf sk.sk_seed) t b
    (by rw [lb];exact h)
  rw [lb] at vv
  have vl : v.val.length = n := by rw [vv,pair_len]
  rw [fill_modes]
  let z := restoreNodes out (restoreBytes s (v,rem))
  have done : sk.fill_dual_prf t out = ok z := by
    simp only [SecretKey.fill_dual_prf,es,bind_ok,Aeneas.Std.uncurry,eb,empty,massert,
      ite_true,core.slice.Slice.len,rust_primitives.slice.slice_length,
      ← apply_ite RustM.ok,new_correct,ev,z]
  refine ⟨z,done,done,?_⟩
  rw [← vv]
  exact write_pairs _ _ _ _ (by rw [vl,len]) (by rw [vl,even]) vr

end Blincs.Direct
#print axioms Blincs.Direct.pair_len
#print axioms Blincs.Direct.range_blocks
#print axioms Blincs.Direct.compress_counter_range_empty_32_correct
#print axioms Blincs.Direct.fill_dual_prf_correct
