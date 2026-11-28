module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part285.Row30205Box285.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part285.Row30205Box285.Bounds

/-! # Gram and frame checks on coherence interval 285
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box285_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box285_gram53_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box285_gram69_run0 : Option (Grid 12) := box285_gram69_run0Rows.map Grid.ofRows
private theorem box285_gram69_run0_eq : (box285_gram53_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box285_gram69_run0 := by decide +kernel

private theorem box285_gram69_run : box285_gram53_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box285_gram69_run0 :=
  box285_gram69_run0_eq

def box285_gram69 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box285_gram69_checked : box285_gram69.checkToFrom signs ((TwelveFrame.finish placements) bounds285) box285_gram53_right = true :=
  Tree.checkToFrom_close_eq box285_gram69_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
