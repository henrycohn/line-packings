module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part296.Row30205Box296.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part296.Row30205Box296.Bounds

/-! # Gram and frame checks on coherence interval 296
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box296_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box296_gram57_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230))).map Grid.toRows)
private def box296_gram73_run0 : Option (Grid 12) := box296_gram73_run0Rows.map Grid.ofRows
private theorem box296_gram73_run0_eq : (box296_gram57_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230)) = box296_gram73_run0 := by decide +kernel

private theorem box296_gram73_run : box296_gram57_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230) = box296_gram73_run0 :=
  box296_gram73_run0_eq

def box296_gram73 : Tree 12 := .close 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658231908230
theorem box296_gram73_checked : box296_gram73.checkToFrom signs ((TwelveFrame.finish placements) bounds296) box296_gram57_right = true :=
  Tree.checkToFrom_close_eq box296_gram73_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
