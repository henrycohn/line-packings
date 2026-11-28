module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part268.Row30205Box268.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part268.Row30205Box268.Bounds

/-! # Gram and frame checks on coherence interval 268
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box268_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box268_gram66_right.bind (run signs 9 0x206565b360b35093b083b6539543b0729052))).map Grid.toRows)
private def box268_gram84_run0 : Option (Grid 12) := box268_gram84_run0Rows.map Grid.ofRows
private theorem box268_gram84_run0_eq : (box268_gram66_right.bind (run signs 9 0x206565b360b35093b083b6539543b0729052)) = box268_gram84_run0 := by decide +kernel

private theorem box268_gram84_run : box268_gram66_right.bind (run signs 9 0x206565b360b35093b083b6539543b0729052) = box268_gram84_run0 :=
  box268_gram84_run0_eq

def box268_gram84 : Tree 12 := .close 9 0x206565b360b35093b083b6539543b0729052
theorem box268_gram84_checked : box268_gram84.checkToFrom signs ((TwelveFrame.finish placements) bounds268) box268_gram66_right = true :=
  Tree.checkToFrom_close_eq box268_gram84_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
