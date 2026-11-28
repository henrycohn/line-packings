module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part304.Row30205Box304.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part304.Row30205Box304.Bounds

/-! # Gram and frame checks on coherence interval 304
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box304_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box304_gram69_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box304_gram85_run0 : Option (Grid 12) := box304_gram85_run0Rows.map Grid.ofRows
private theorem box304_gram85_run0_eq : (box304_gram69_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box304_gram85_run0 := by decide +kernel

private theorem box304_gram85_run : box304_gram69_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box304_gram85_run0 :=
  box304_gram85_run0_eq

def box304_gram85 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box304_gram85_checked : box304_gram85.checkToFrom signs ((TwelveFrame.finish placements) bounds304) box304_gram69_right = true :=
  Tree.checkToFrom_close_eq box304_gram85_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
