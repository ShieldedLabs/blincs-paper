import HaxRangeLanes
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput

def wotsSecrets (k : Seed) (layer : Fin 3) (tree leaf start i : Nat) : Node :=
  let pos := leaf*64 + start*2 + i
  suite.prfWots k layer tree (pos/64) ⟨pos%64,by omega⟩

theorem wots_lane (k : Seed) (layer : Fin 3) (tree leaf start i : Nat) :
    Capped.lane i (short k [] (tWotsPrf layer.val tree leaf start + i/2)) =
      wotsSecrets k layer tree leaf start i := by
  let pos := leaf*64 + start*2 + i
  have eq : tWotsPrf layer.val tree leaf start + i/2 =
      tWotsPrf layer.val tree (pos/64) (pos%64/2) := by
    unfold tWotsPrf payWotsPrf pos;omega
  have par : pos%64%2 = i%2 := by unfold pos;omega
  change _ = Capped.lane (pos%64) (short k [] (tWotsPrf layer.val tree (pos/64) (pos%64/2)))
  rw [eq,Capped.lane,Capped.lane,par]

theorem wots_prf_range_correct (sk : SecretKey) (l : BitVec 2) (hl : l.toNat < 3)
    (tree : BitVec 22) (leaf : BitVec 14) (start : BitVec 5) (out : Slice ShortBlock) (n : Nat)
    (size : out.val.length = n*2)
    (room : leaf.toNat * 32 + start.toNat + n ≤ 2^14*32) :
    ∃ v, sk.wots_prf_range ⟨l.setWidth 8⟩ ⟨tree.setWidth 32⟩ ⟨leaf.setWidth 16⟩
        ⟨start.setWidth 8⟩ out = ok v ∧
      sk.wots_prf_range_core ⟨l.setWidth 8⟩ ⟨tree.setWidth 32⟩ ⟨leaf.setWidth 16⟩
        ⟨start.setWidth 8⟩ out = ok v ∧
      AllNodes v (n*2)
        (wotsSecrets (bytesOf sk.sk_seed) ⟨l.toNat,hl⟩ tree.toNat leaf.toNat start.toNat) := by
  obtain ⟨t,e,v,_⟩ := t_wots_prf_correct l tree leaf start
  have noWrap : t.val+n ≤ 2^64 := by
    rw [v,tWotsPrf,payWotsPrf];have := tree.isLt;omega
  simp only [SecretKey.wots_prf_range,SecretKey.wots_prf_range_core,e,bind_ok]
  apply fill_lanes sk t out n size (Nat.le_trans (by omega : n*32 ≤ 2^32-1) space) noWrap
  intro i _
  rw [v]
  exact wots_lane (bytesOf sk.sk_seed) ⟨l.toNat,hl⟩ tree.toNat leaf.toNat start.toNat i

end Blincs.Direct
#print axioms Blincs.Direct.wots_lane
#print axioms Blincs.Direct.wots_prf_range_correct
