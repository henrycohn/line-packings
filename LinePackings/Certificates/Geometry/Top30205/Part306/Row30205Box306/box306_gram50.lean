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

private def box306_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram49_left.bind (run signs 15 0x20a660b2a051a2b0b2a0ba70b296b096a58665b360b3708386737063a072))).map Grid.toRows)
private def box306_gram50_run0 : Option (Grid 12) := box306_gram50_run0Rows.map Grid.ofRows
private theorem box306_gram50_run0_eq : (box306_gram49_left.bind (run signs 15 0x20a660b2a051a2b0b2a0ba70b296b096a58665b360b3708386737063a072)) = box306_gram50_run0 := by decide +kernel

private theorem box306_gram50_run : box306_gram49_left.bind (run signs 15 0x20a660b2a051a2b0b2a0ba70b296b096a58665b360b3708386737063a072) = box306_gram50_run0 :=
  box306_gram50_run0_eq

def box306_gram50 : Tree 12 := .close 15 0x20a660b2a051a2b0b2a0ba70b296b096a58665b360b3708386737063a072
theorem box306_gram50_checked : box306_gram50.checkToFrom signs ((TwelveFrame.finish placements) bounds306) box306_gram49_left = true :=
  Tree.checkToFrom_close_eq box306_gram50_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
