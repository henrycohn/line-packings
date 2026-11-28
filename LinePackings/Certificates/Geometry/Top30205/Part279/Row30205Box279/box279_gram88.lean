module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part279.Row30205Box279.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part279.Row30205Box279.Bounds

/-! # Gram and frame checks on coherence interval 279
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box279_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box279_gram70_right.bind (run signs 8 0x206565b360b35093b0839543b0729052))).map Grid.toRows)
private def box279_gram88_run0 : Option (Grid 12) := box279_gram88_run0Rows.map Grid.ofRows
private theorem box279_gram88_run0_eq : (box279_gram70_right.bind (run signs 8 0x206565b360b35093b0839543b0729052)) = box279_gram88_run0 := by decide +kernel

private theorem box279_gram88_run : box279_gram70_right.bind (run signs 8 0x206565b360b35093b0839543b0729052) = box279_gram88_run0 :=
  box279_gram88_run0_eq

def box279_gram88 : Tree 12 := .close 8 0x206565b360b35093b0839543b0729052
theorem box279_gram88_checked : box279_gram88.checkToFrom signs ((TwelveFrame.finish placements) bounds279) box279_gram70_right = true :=
  Tree.checkToFrom_close_eq box279_gram88_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
