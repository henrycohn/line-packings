module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part298.Row30205Box298.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part298.Row30205Box298.Bounds

/-! # Gram and frame checks on coherence interval 298
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box298_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box298_gram59_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230))).map Grid.toRows)
private def box298_gram75_run0 : Option (Grid 12) := box298_gram75_run0Rows.map Grid.ofRows
private theorem box298_gram75_run0_eq : (box298_gram59_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230)) = box298_gram75_run0 := by decide +kernel

private theorem box298_gram75_run : box298_gram59_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230) = box298_gram75_run0 :=
  box298_gram75_run0_eq

def box298_gram75 : Tree 12 := .close 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230
theorem box298_gram75_checked : box298_gram75.checkToFrom signs ((TwelveFrame.finish placements) bounds298) box298_gram59_right = true :=
  Tree.checkToFrom_close_eq box298_gram75_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
