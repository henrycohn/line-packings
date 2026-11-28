module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part279.Row30205Box279.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part279.Row30205Box279.Bounds

/-! # Gram and frame checks on coherence interval 279
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box279_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box279_gram49_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box279_gram65_run0 : Option (Grid 12) := box279_gram65_run0Rows.map Grid.ofRows
private theorem box279_gram65_run0_eq : (box279_gram49_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box279_gram65_run0 := by decide +kernel

private theorem box279_gram65_run : box279_gram49_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box279_gram65_run0 :=
  box279_gram65_run0_eq

def box279_gram65 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box279_gram65_checked : box279_gram65.checkToFrom signs ((TwelveFrame.finish placements) bounds279) box279_gram49_right = true :=
  Tree.checkToFrom_close_eq box279_gram65_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
