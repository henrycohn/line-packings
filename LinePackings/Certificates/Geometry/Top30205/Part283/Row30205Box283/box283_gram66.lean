module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part283.Row30205Box283.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part283.Row30205Box283.Bounds

/-! # Gram and frame checks on coherence interval 283
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box283_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box283_gram62_right.bind (run signs 3 0x54b995b6b496))).map Grid.toRows)
private def box283_gram66_run0 : Option (Grid 12) := box283_gram66_run0Rows.map Grid.ofRows
private theorem box283_gram66_run0_eq : (box283_gram62_right.bind (run signs 3 0x54b995b6b496)) = box283_gram66_run0 := by decide +kernel

private theorem box283_gram66_run : box283_gram62_right.bind (run signs 3 0x54b995b6b496) = box283_gram66_run0 :=
  box283_gram66_run0_eq

def box283_gram66 : Tree 12 := .close 3 0x54b995b6b496
theorem box283_gram66_checked : box283_gram66.checkToFrom signs ((TwelveFrame.finish placements) bounds283) box283_gram62_right = true :=
  Tree.checkToFrom_close_eq box283_gram66_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
