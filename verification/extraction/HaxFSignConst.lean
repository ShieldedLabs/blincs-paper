import HaxFSignSeries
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

theorem fors_records : blincs_verify.__internal.FORS_RECORD_LEN = ok (us 192) := by
  rw [blincs_verify.__internal.FORS_RECORD_LEN,blincs_verify.FORS_RECORD_LEN,blincs_verify.FORS_A,N]
  erw [plus _ _ (by decide),bind_ok,times _ _ (by rw [usval _ (by decide)];decide),
    usval _ (by decide)]
  rfl

theorem fors_quads : FORS_QUADS_PER_TREE = ok (us 512) := by
  rw [FORS_QUADS_PER_TREE,FORS_T,fors_height,bind_ok,sub_count _ (by decide)]
  erw [bind_ok,checked_div _ _ (by decide),usval _ (by decide)]
  rfl

theorem fors_record_base (s : FSeries) (k : Usize) (i : Fin 16) (cnt : k.val = i.val) :
    ∃ v, k * us 192 = ok v ∧ 32#usize + v = ok (s.tree i).base := by
  have fit := usval 192 (by decide)
  have small := usval (i.val*192) (by omega)
  refine ⟨us (i.val*192),?_,?_⟩
  · rw [times _ _ (by rw [fit];omega),fit,cnt]
  rw [plus _ _ (by change 32+_ < 2^32;omega),small]
  change ok (us (32+i.val*192)) = ok (us ((2+i.val*12)*16))
  rw [show 32+i.val*192 = (2+i.val*12)*16 by omega]

theorem init_quad (u : FSign) (out : FrameBuf) (w y : Intermediate) :
    fors_sign_compact_loop0_loop0 ⟨0#usize,us 512⟩ u.sk u.j out (engineFor u.p) u.t u.target u.base
      ⟨Array.repeat 11#usize emptyNode,emptyNode⟩ w y =
        ok (u.record out,(u.stack 2048).state) := by
  have beginOut : u.image out 0 0 = out := by
    change u.prior out 0 = _
    simp [FSign.prior]
  have v := sign_quads u out w y
  rw [quadAt,show 0*4 = 0 by rfl,beginOut] at v
  exact v

end Blincs.Direct
#print axioms Blincs.Direct.fors_records
#print axioms Blincs.Direct.fors_quads
#print axioms Blincs.Direct.fors_record_base
#print axioms Blincs.Direct.init_quad
