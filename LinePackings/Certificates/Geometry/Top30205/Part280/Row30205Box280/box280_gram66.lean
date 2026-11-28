module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part280.Row30205Box280.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part280.Row30205Box280.Bounds

/-! # Gram and frame checks on coherence interval 280
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box280_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box280_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b083b391))).map Grid.toRows)
private def box280_gram66_run0 : Option (Grid 12) := box280_gram66_run0Rows.map Grid.ofRows
private theorem box280_gram66_run0_eq : (box280_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b083b391)) = box280_gram66_run0 := by decide +kernel

private theorem box280_gram66_run : box280_gram2_right.bind (run signs 10 0xb083b0535062605253b7b3a665b360b3b083b391) = box280_gram66_run0 :=
  box280_gram66_run0_eq

def box280_gram66 : Tree 12 := .close 10 0xb083b0535062605253b7b3a665b360b3b083b391
theorem box280_gram66_checked : box280_gram66.checkToFrom signs ((TwelveFrame.finish placements) bounds280) box280_gram2_right = true :=
  Tree.checkToFrom_close_eq box280_gram66_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
