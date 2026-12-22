import HaxRangeFors
import HaxRangeWots
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput

theorem host_fors_chunk (sk : SecretKey) (j : BitVec 30) (base : BitVec 4)
    (room : base.toNat + 4 ≤ 16) (out : Slice ShortBlock) (size : out.val.length = 8192) :
    ∃ v, sk.fors_prf_range ⟨j.setWidth 32⟩ ⟨base.setWidth 8⟩ 0#u16 out = ok v ∧
      v.val.length = 8192 ∧ ∀ (r : Fin 4) (g : Fin 2048), ∃ y,
        v.val[r.val*2048+g.val]? = some y ∧
        nodeOf y = suite.prfFors (bytesOf sk.sk_seed) j.toNat ⟨base.toNat+r.val,by omega⟩ g.val := by
  obtain ⟨v,h,_,len,all⟩ := fors_prf_range_correct sk j base 0 out 4096 size (by simp;omega)
  refine ⟨v,h,len,?_⟩
  intro r g
  obtain ⟨y,e,t⟩ := all (r.val*2048+g.val) (by omega)
  refine ⟨y,e,t.trans ?_⟩
  simp only [forsSecrets,show (0 : BitVec 10).toNat = 0 by rfl,Nat.zero_mul,Nat.add_zero]
  congr 1
  · apply Fin.ext;dsimp;omega
  · omega

theorem host_wots_tile (sk : SecretKey) (l : BitVec 2) (hl : l.toNat < 3)
    (tree : BitVec 22) (base : BitVec 14) (count : Nat) (room : base.toNat + count ≤ 2^14)
    (out : Slice ShortBlock) (size : out.val.length = count*64) :
    ∃ v, sk.wots_prf_range ⟨l.setWidth 8⟩ ⟨tree.setWidth 32⟩ ⟨base.setWidth 16⟩ 0#u8 out = ok v ∧
      v.val.length = count*64 ∧ ∀ (r : Fin count) (c : Fin 64), ∃ y,
        v.val[r.val*64+c.val]? = some y ∧
        nodeOf y = suite.prfWots (bytesOf sk.sk_seed) ⟨l.toNat,hl⟩ tree.toNat (base.toNat+r.val) c := by
  obtain ⟨v,h,_,len,all⟩ := wots_prf_range_correct sk l hl tree base 0 out (count*32)
    (by omega) (by simp;omega)
  refine ⟨v,h,by omega,?_⟩
  intro r c
  obtain ⟨y,e,t⟩ := all (r.val*64+c.val) (by omega)
  refine ⟨y,e,t.trans ?_⟩
  simp only [wotsSecrets,show (0 : BitVec 5).toNat = 0 by rfl,Nat.zero_mul,Nat.add_zero]
  congr 1
  · omega
  · apply Fin.ext;dsimp;omega

theorem compact_fors_group (sk : SecretKey) (j : BitVec 30) (tree : BitVec 4)
    (start : BitVec 10) (room : start.toNat + 2 ≤ 1024)
    (out : Slice ShortBlock) (size : out.val.length = 4) :
    ∃ v, sk.fors_prf_range_core ⟨j.setWidth 32⟩ ⟨tree.setWidth 8⟩ ⟨start.setWidth 16⟩ out = ok v ∧
      v.val.length = 4 ∧ ∀ i : Fin 4, ∃ y, v.val[i.val]? = some y ∧
        nodeOf y = suite.prfFors (bytesOf sk.sk_seed) j.toNat ⟨tree.toNat,tree.isLt⟩
          (start.toNat*2+i.val) := by
  have ht := tree.isLt
  obtain ⟨v,_,h,len,all⟩ := fors_prf_range_correct sk j tree start out 2 size (by omega)
  refine ⟨v,h,len,?_⟩
  intro i
  obtain ⟨y,e,t⟩ := all i.val i.isLt
  refine ⟨y,e,t.trans ?_⟩
  dsimp only [forsSecrets]
  congr 1
  · apply Fin.ext;dsimp;omega
  · omega

theorem compact_wots_group (sk : SecretKey) (l : BitVec 2) (hl : l.toNat < 3)
    (tree : BitVec 22) (leaf : BitVec 14) (start : BitVec 5) (room : start.toNat + 2 ≤ 32)
    (out : Slice ShortBlock) (size : out.val.length = 4) :
    ∃ v, sk.wots_prf_range_core ⟨l.setWidth 8⟩ ⟨tree.setWidth 32⟩ ⟨leaf.setWidth 16⟩
        ⟨start.setWidth 8⟩ out = ok v ∧
      v.val.length = 4 ∧ ∀ i : Fin 4, ∃ y, v.val[i.val]? = some y ∧
        nodeOf y = suite.prfWots (bytesOf sk.sk_seed) ⟨l.toNat,hl⟩ tree.toNat leaf.toNat
          ⟨start.toNat*2+i.val,by omega⟩ := by
  have hf := leaf.isLt
  obtain ⟨v,_,h,len,all⟩ := wots_prf_range_correct sk l hl tree leaf start out 2 size (by omega)
  refine ⟨v,h,len,?_⟩
  intro i
  obtain ⟨y,e,t⟩ := all i.val i.isLt
  refine ⟨y,e,t.trans ?_⟩
  dsimp only [wotsSecrets]
  congr 1
  · omega
  · apply Fin.ext;dsimp;omega

end Blincs.Direct
#print axioms Blincs.Direct.host_fors_chunk
#print axioms Blincs.Direct.host_wots_tile
#print axioms Blincs.Direct.compact_fors_group
#print axioms Blincs.Direct.compact_wots_group
