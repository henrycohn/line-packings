module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part239.Row30205Box239.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part239.Row30205Box239.Bounds

/-! # Gram and frame checks on coherence interval 239
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box239_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram22_left.bind (run signs 32 0xb0a7b096ba86a8948673706387b260b2a96298629062a051a2b076a0b2a0ba70821082ba60ba60b992b681b690b6b2962196b096ba86a586a28672b5b165a8949184825476b365b360b370937083a072905260b1b091a05197b0b2a0ba70a97098309230))).map Grid.toRows)
private def box239_gram23_run0 : Option (Grid 12) := box239_gram23_run0Rows.map Grid.ofRows
private theorem box239_gram23_run0_eq : (box239_gram22_left.bind (run signs 32 0xb0a7b096ba86a8948673706387b260b2a96298629062a051a2b076a0b2a0ba70821082ba60ba60b992b681b690b6b2962196b096ba86a586a28672b5b165a8949184825476b365b360b370937083a072905260b1b091a05197b0b2a0ba70a97098309230)) = box239_gram23_run0 := by decide +kernel

private def box239_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram23_run0.bind (run signs 18 0xb0a7b096ba86a8948673706387b260b2a96298629062a051a2b076a0b2a0ba70821082ba))).map Grid.toRows)
private def box239_gram23_run32 : Option (Grid 12) := box239_gram23_run32Rows.map Grid.ofRows
private theorem box239_gram23_run32_eq : (box239_gram23_run0.bind (run signs 18 0xb0a7b096ba86a8948673706387b260b2a96298629062a051a2b076a0b2a0ba70821082ba)) = box239_gram23_run32 := by decide +kernel

private theorem box239_gram23_run : box239_gram22_left.bind (run signs 50 0xb0a7b096ba86a8948673706387b260b2a96298629062a051a2b076a0b2a0ba70821082ba60ba60b992b681b690b6b2962196b096ba86a586a28672b5b165a8949184825476b365b360b370937083a072905260b1b091a05197b0b2a0ba70a97098309230) = box239_gram23_run32 :=
  run_from_eq signs 32 18 0xb0a7b096ba86a8948673706387b260b2a96298629062a051a2b076a0b2a0ba70821082ba60ba60b992b681b690b6b2962196b096ba86a586a28672b5b165a8949184825476b365b360b370937083a072905260b1b091a05197b0b2a0ba70a97098309230 box239_gram23_run0_eq (box239_gram23_run32_eq)

def box239_gram23 : Tree 12 := .close 50 0xb0a7b096ba86a8948673706387b260b2a96298629062a051a2b076a0b2a0ba70821082ba60ba60b992b681b690b6b2962196b096ba86a586a28672b5b165a8949184825476b365b360b370937083a072905260b1b091a05197b0b2a0ba70a97098309230
theorem box239_gram23_checked : box239_gram23.checkToFrom signs ((TwelveFrame.finish placements) bounds239) box239_gram22_left = true :=
  Tree.checkToFrom_close_eq box239_gram23_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
