module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part316.Row30205Box316.Bounds

/-! # Gram and frame checks on coherence interval 316
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box316_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box316_gram111_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box316_gram131_run0 : Option (Grid 12) := box316_gram131_run0Rows.map Grid.ofRows
private theorem box316_gram131_run0_eq : (box316_gram111_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box316_gram131_run0 := by decide +kernel

private theorem box316_gram131_run : box316_gram111_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box316_gram131_run0 :=
  box316_gram131_run0_eq

def box316_gram131 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box316_gram131_checked : box316_gram131.checkToFrom signs ((TwelveFrame.finish placements) bounds316) box316_gram111_right = true :=
  Tree.checkToFrom_close_eq box316_gram131_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
