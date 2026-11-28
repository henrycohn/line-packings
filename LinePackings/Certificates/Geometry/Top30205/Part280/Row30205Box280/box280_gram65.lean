module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part280.Row30205Box280.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part280.Row30205Box280.Bounds

/-! # Gram and frame checks on coherence interval 280
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box280_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box280_gram49_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box280_gram65_run0 : Option (Grid 12) := box280_gram65_run0Rows.map Grid.ofRows
private theorem box280_gram65_run0_eq : (box280_gram49_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box280_gram65_run0 := by decide +kernel

private theorem box280_gram65_run : box280_gram49_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box280_gram65_run0 :=
  box280_gram65_run0_eq

def box280_gram65 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box280_gram65_checked : box280_gram65.checkToFrom signs ((TwelveFrame.finish placements) bounds280) box280_gram49_right = true :=
  Tree.checkToFrom_close_eq box280_gram65_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
