module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part319.Row30205Box319.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part319.Row30205Box319.Bounds

/-! # Gram and frame checks on coherence interval 319
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box319_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box319_gram127_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box319_gram147_run0 : Option (Grid 12) := box319_gram147_run0Rows.map Grid.ofRows
private theorem box319_gram147_run0_eq : (box319_gram127_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box319_gram147_run0 := by decide +kernel

private theorem box319_gram147_run : box319_gram127_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box319_gram147_run0 :=
  box319_gram147_run0_eq

def box319_gram147 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box319_gram147_checked : box319_gram147.checkToFrom signs ((TwelveFrame.finish placements) bounds319) box319_gram127_right = true :=
  Tree.checkToFrom_close_eq box319_gram147_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
