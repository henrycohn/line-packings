module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part301.Row30205Box301.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part301.Row30205Box301.Bounds

/-! # Gram and frame checks on coherence interval 301
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box301_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box301_gram63_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658282303120))).map Grid.toRows)
private def box301_gram79_run0 : Option (Grid 12) := box301_gram79_run0Rows.map Grid.ofRows
private theorem box301_gram79_run0_eq : (box301_gram63_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658282303120)) = box301_gram79_run0 := by decide +kernel

private theorem box301_gram79_run : box301_gram63_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658282303120) = box301_gram79_run0 :=
  box301_gram79_run0_eq

def box301_gram79 : Tree 12 := .close 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658282303120
theorem box301_gram79_checked : box301_gram79.checkToFrom signs ((TwelveFrame.finish placements) bounds301) box301_gram63_right = true :=
  Tree.checkToFrom_close_eq box301_gram79_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
