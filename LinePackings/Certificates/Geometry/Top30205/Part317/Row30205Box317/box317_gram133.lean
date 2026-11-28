module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part317.Row30205Box317.Bounds

/-! # Gram and frame checks on coherence interval 317
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box317_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box317_gram113_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box317_gram133_run0 : Option (Grid 12) := box317_gram133_run0Rows.map Grid.ofRows
private theorem box317_gram133_run0_eq : (box317_gram113_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box317_gram133_run0 := by decide +kernel

private theorem box317_gram133_run : box317_gram113_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box317_gram133_run0 :=
  box317_gram133_run0_eq

def box317_gram133 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box317_gram133_checked : box317_gram133.checkToFrom signs ((TwelveFrame.finish placements) bounds317) box317_gram113_right = true :=
  Tree.checkToFrom_close_eq box317_gram133_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
