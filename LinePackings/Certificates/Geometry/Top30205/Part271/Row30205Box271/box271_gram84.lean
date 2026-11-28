module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part271.Row30205Box271.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part271.Row30205Box271.Bounds

/-! # Gram and frame checks on coherence interval 271
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box271_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box271_gram66_right.bind (run signs 8 0x206565b360b35093b0839543b0729052))).map Grid.toRows)
private def box271_gram84_run0 : Option (Grid 12) := box271_gram84_run0Rows.map Grid.ofRows
private theorem box271_gram84_run0_eq : (box271_gram66_right.bind (run signs 8 0x206565b360b35093b0839543b0729052)) = box271_gram84_run0 := by decide +kernel

private theorem box271_gram84_run : box271_gram66_right.bind (run signs 8 0x206565b360b35093b0839543b0729052) = box271_gram84_run0 :=
  box271_gram84_run0_eq

def box271_gram84 : Tree 12 := .close 8 0x206565b360b35093b0839543b0729052
theorem box271_gram84_checked : box271_gram84.checkToFrom signs ((TwelveFrame.finish placements) bounds271) box271_gram66_right = true :=
  Tree.checkToFrom_close_eq box271_gram84_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
