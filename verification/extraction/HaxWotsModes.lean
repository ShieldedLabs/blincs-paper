import HaxWotsEngine
open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM blincs_verify
namespace Blincs.Direct
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open SlincsV2S1 SlincsV2Prob Sample SlincsV2EndToEnd blincs engine params
open BlincsViews blake3_servil_core throughput
open blincs.one_time

theorem wots_range_modes : SecretKey.wots_prf_range_core = SecretKey.wots_prf_range := by
  funext sk l t f b v
  simp only [SecretKey.wots_prf_range_core,SecretKey.wots_prf_range,fill_modes]

theorem wots_body_modes : wots_pk_single_core_loop.body = wots_pk_single_loop.body := by
  funext sk p l t f b i g q w
  simp only [wots_pk_single_core_loop.body,wots_pk_single_loop.body,wots_range_modes]
  rfl

theorem wots_loop_modes : wots_pk_single_core_loop = wots_pk_single_loop := by
  funext i g sk p l t f q w b
  simp only [wots_pk_single_core_loop,wots_pk_single_loop,wots_body_modes]

theorem wots_modes : wots_pk_single_core = wots_pk_single := by
  funext sk p l t f
  simp only [wots_pk_single_core,wots_pk_single,wots_loop_modes]

end Blincs.Direct
#print axioms Blincs.Direct.wots_range_modes
#print axioms Blincs.Direct.wots_body_modes
#print axioms Blincs.Direct.wots_loop_modes
#print axioms Blincs.Direct.wots_modes
