module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part306.Row30205Box306.Bounds

/-! # Gram and frame checks on coherence interval 306
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box306_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram64_left.bind (run signs 2 0x926565b3))).map Grid.toRows)
private def box306_gram65_run0 : Option (Grid 12) := box306_gram65_run0Rows.map Grid.ofRows
private theorem box306_gram65_run0_eq : (box306_gram64_left.bind (run signs 2 0x926565b3)) = box306_gram65_run0 := by decide +kernel

private theorem box306_gram65_run : box306_gram64_left.bind (run signs 2 0x926565b3) = box306_gram65_run0 :=
  box306_gram65_run0_eq

def box306_gram65 : Tree 12 := .close 2 0x926565b3
theorem box306_gram65_checked : box306_gram65.checkToFrom signs ((TwelveFrame.finish placements) bounds306) box306_gram64_left = true :=
  Tree.checkToFrom_close_eq box306_gram65_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
