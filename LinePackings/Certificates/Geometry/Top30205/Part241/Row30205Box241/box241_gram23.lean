module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part241.Row30205Box241.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part241.Row30205Box241.Bounds

/-! # Gram and frame checks on coherence interval 241
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box241_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram22_left.bind (run signs 32 0xba60b62060ba60b990b6b296b096ba86a894867360b298629062a051ba70a97060ba60b992b682b690b6b296b096ba86a58676b365b360b37083a072905260b1a051b2a0ba70))).map Grid.toRows)
private def box241_gram23_run0 : Option (Grid 12) := box241_gram23_run0Rows.map Grid.ofRows
private theorem box241_gram23_run0_eq : (box241_gram22_left.bind (run signs 32 0xba60b62060ba60b990b6b296b096ba86a894867360b298629062a051ba70a97060ba60b992b682b690b6b296b096ba86a58676b365b360b37083a072905260b1a051b2a0ba70)) = box241_gram23_run0 := by decide +kernel

private def box241_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram23_run0.bind (run signs 3 0xba60b62060ba))).map Grid.toRows)
private def box241_gram23_run32 : Option (Grid 12) := box241_gram23_run32Rows.map Grid.ofRows
private theorem box241_gram23_run32_eq : (box241_gram23_run0.bind (run signs 3 0xba60b62060ba)) = box241_gram23_run32 := by decide +kernel

private theorem box241_gram23_run : box241_gram22_left.bind (run signs 35 0xba60b62060ba60b990b6b296b096ba86a894867360b298629062a051ba70a97060ba60b992b682b690b6b296b096ba86a58676b365b360b37083a072905260b1a051b2a0ba70) = box241_gram23_run32 :=
  run_from_eq signs 32 3 0xba60b62060ba60b990b6b296b096ba86a894867360b298629062a051ba70a97060ba60b992b682b690b6b296b096ba86a58676b365b360b37083a072905260b1a051b2a0ba70 box241_gram23_run0_eq (box241_gram23_run32_eq)

def box241_gram23 : Tree 12 := .close 35 0xba60b62060ba60b990b6b296b096ba86a894867360b298629062a051ba70a97060ba60b992b682b690b6b296b096ba86a58676b365b360b37083a072905260b1a051b2a0ba70
theorem box241_gram23_checked : box241_gram23.checkToFrom signs ((TwelveFrame.finish placements) bounds241) box241_gram22_left = true :=
  Tree.checkToFrom_close_eq box241_gram23_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
