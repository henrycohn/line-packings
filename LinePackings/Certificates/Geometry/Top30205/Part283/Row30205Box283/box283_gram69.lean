module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part283.Row30205Box283.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part283.Row30205Box283.Bounds

/-! # Gram and frame checks on coherence interval 283
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box283_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box283_gram53_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230))).map Grid.toRows)
private def box283_gram69_run0 : Option (Grid 12) := box283_gram69_run0Rows.map Grid.ofRows
private theorem box283_gram69_run0_eq : (box283_gram53_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230)) = box283_gram69_run0 := by decide +kernel

private theorem box283_gram69_run : box283_gram53_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230) = box283_gram69_run0 :=
  box283_gram69_run0_eq

def box283_gram69 : Tree 12 := .close 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230
theorem box283_gram69_checked : box283_gram69.checkToFrom signs ((TwelveFrame.finish placements) bounds283) box283_gram53_right = true :=
  Tree.checkToFrom_close_eq box283_gram69_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
