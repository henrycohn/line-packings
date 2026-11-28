module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part269.Row30205Box269.Bounds

/-! # Gram and frame checks on coherence interval 269
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box269_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box269_gram47_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box269_gram61_run0 : Option (Grid 12) := box269_gram61_run0Rows.map Grid.ofRows
private theorem box269_gram61_run0_eq : (box269_gram47_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box269_gram61_run0 := by decide +kernel

private theorem box269_gram61_run : box269_gram47_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box269_gram61_run0 :=
  box269_gram61_run0_eq

def box269_gram61 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box269_gram61_checked : box269_gram61.checkToFrom signs ((TwelveFrame.finish placements) bounds269) box269_gram47_right = true :=
  Tree.checkToFrom_close_eq box269_gram61_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
