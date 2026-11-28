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

private def box306_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram69_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230))).map Grid.toRows)
private def box306_gram70_run0 : Option (Grid 12) := box306_gram70_run0Rows.map Grid.ofRows
private theorem box306_gram70_run0_eq : (box306_gram69_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230)) = box306_gram70_run0 := by decide +kernel

private theorem box306_gram70_run : box306_gram69_left.bind (run signs 10 0x6320326565b360b3b093b0836582905293b18230) = box306_gram70_run0 :=
  box306_gram70_run0_eq

def box306_gram70 : Tree 12 := .close 10 0x6320326565b360b3b093b0836582905293b18230
theorem box306_gram70_checked : box306_gram70.checkToFrom signs ((TwelveFrame.finish placements) bounds306) box306_gram69_left = true :=
  Tree.checkToFrom_close_eq box306_gram70_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
