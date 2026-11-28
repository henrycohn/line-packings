module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part315.Row30205Box315.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part315.Row30205Box315.Bounds

/-! # Gram and frame checks on coherence interval 315
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box315_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box315_gram103_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box315_gram123_run0 : Option (Grid 12) := box315_gram123_run0Rows.map Grid.ofRows
private theorem box315_gram123_run0_eq : (box315_gram103_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box315_gram123_run0 := by decide +kernel

private theorem box315_gram123_run : box315_gram103_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box315_gram123_run0 :=
  box315_gram123_run0_eq

def box315_gram123 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box315_gram123_checked : box315_gram123.checkToFrom signs ((TwelveFrame.finish placements) bounds315) box315_gram103_right = true :=
  Tree.checkToFrom_close_eq box315_gram123_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
