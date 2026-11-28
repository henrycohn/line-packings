module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part267.Row30205Box267.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part267.Row30205Box267.Bounds

/-! # Gram and frame checks on coherence interval 267
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box267_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box267_gram50_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658282303120))).map Grid.toRows)
private def box267_gram60_run0 : Option (Grid 12) := box267_gram60_run0Rows.map Grid.ofRows
private theorem box267_gram60_run0_eq : (box267_gram50_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658282303120)) = box267_gram60_run0 := by decide +kernel

private theorem box267_gram60_run : box267_gram50_right.bind (run signs 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658282303120) = box267_gram60_run0 :=
  box267_gram60_run0_eq

def box267_gram60 : Tree 12 := .close 16 0x821021b992b6b286b2658265b165918465b361b3865381536153658282303120
theorem box267_gram60_checked : box267_gram60.checkToFrom signs ((TwelveFrame.finish placements) bounds267) box267_gram50_right = true :=
  Tree.checkToFrom_close_eq box267_gram60_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
