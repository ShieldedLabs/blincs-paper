import HaxRangeLanes
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput

def forsSecrets (k : Seed) (j tree start i : Nat) : Node :=
  let pos := tree*2048 + start*2 + i
  suite.prfFors k j ⟨pos / 2048 % 16,by omega⟩ (pos%2048)

theorem fors_lane (k : Seed) (j tree start i : Nat)
    (h : tree*2048 + start*2 + i < 16*2048) :
    Capped.lane i (short k [] (tForsPrf j tree start + i/2)) = forsSecrets k j tree start i := by
  let pos := tree*2048 + start*2 + i
  have eq : tForsPrf j tree start + i/2 = tForsPrf j (pos/2048%16) (pos%2048/2) := by
    unfold tForsPrf payForsPrf pos;omega
  have par : pos%2048%2 = i%2 := by unfold pos;omega
  change _ = Capped.lane (pos%2048) (short k [] (tForsPrf j (pos/2048%16) (pos%2048/2)))
  rw [eq,Capped.lane,Capped.lane,par]

theorem fors_prf_range_correct (sk : SecretKey) (j : BitVec 30) (tree : BitVec 4)
    (start : BitVec 10) (out : Slice ShortBlock) (n : Nat)
    (size : out.val.length = n*2)
    (room : tree.toNat * 1024 + start.toNat + n ≤ 16*1024) :
    ∃ v, sk.fors_prf_range ⟨j.setWidth 32⟩ ⟨tree.setWidth 8⟩ ⟨start.setWidth 16⟩ out = ok v ∧
      sk.fors_prf_range_core ⟨j.setWidth 32⟩ ⟨tree.setWidth 8⟩ ⟨start.setWidth 16⟩ out = ok v ∧
      AllNodes v (n*2) (forsSecrets (bytesOf sk.sk_seed) j.toNat tree.toNat start.toNat) := by
  obtain ⟨t,e,v,_⟩ := t_fors_prf_correct j tree start
  have noWrap : t.val+n ≤ 2^64 := by
    rw [v,tForsPrf,payForsPrf];have := j.isLt;omega
  simp only [SecretKey.fors_prf_range,SecretKey.fors_prf_range_core,e,bind_ok]
  apply fill_lanes sk t out n size (Nat.le_trans (by omega : n*32 ≤ 2^32-1) space) noWrap
  intro i hi
  rw [v]
  exact fors_lane _ _ _ _ _ (by omega)

end Blincs.Direct
#print axioms Blincs.Direct.fors_lane
#print axioms Blincs.Direct.fors_prf_range_correct
