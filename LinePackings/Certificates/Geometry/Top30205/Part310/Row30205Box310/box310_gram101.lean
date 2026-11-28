module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part310.Row30205Box310.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part310.Row30205Box310.Bounds

/-! # Gram and frame checks on coherence interval 310
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box310_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box310_gram81_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box310_gram101_run0 : Option (Grid 12) := box310_gram101_run0Rows.map Grid.ofRows
private theorem box310_gram101_run0_eq : (box310_gram81_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box310_gram101_run0 := by decide +kernel

private theorem box310_gram101_run : box310_gram81_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box310_gram101_run0 :=
  box310_gram101_run0_eq

def box310_gram101 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box310_gram101_checked : box310_gram101.checkToFrom signs ((TwelveFrame.finish placements) bounds310) box310_gram81_right = true :=
  Tree.checkToFrom_close_eq box310_gram101_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
