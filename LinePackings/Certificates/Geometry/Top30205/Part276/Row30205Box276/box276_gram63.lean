module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part276.Row30205Box276.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part276.Row30205Box276.Bounds

/-! # Gram and frame checks on coherence interval 276
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box276_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box276_gram49_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120))).map Grid.toRows)
private def box276_gram63_run0 : Option (Grid 12) := box276_gram63_run0Rows.map Grid.ofRows
private theorem box276_gram63_run0_eq : (box276_gram49_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120)) = box276_gram63_run0 := by decide +kernel

private theorem box276_gram63_run : box276_gram49_right.bind (run signs 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120) = box276_gram63_run0 :=
  box276_gram63_run0_eq

def box276_gram63 : Tree 12 := .close 17 0x821021b992b6b286b2658265b165918465b361b38653815361536582319082303120
theorem box276_gram63_checked : box276_gram63.checkToFrom signs ((TwelveFrame.finish placements) bounds276) box276_gram49_right = true :=
  Tree.checkToFrom_close_eq box276_gram63_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
