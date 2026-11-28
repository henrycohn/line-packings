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

private def box306_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box306_gram78_left.bind (run signs 13 0xb07570835083706380535062605287b376b385b365b360b3b083))).map Grid.toRows)
private def box306_gram79_run0 : Option (Grid 12) := box306_gram79_run0Rows.map Grid.ofRows
private theorem box306_gram79_run0_eq : (box306_gram78_left.bind (run signs 13 0xb07570835083706380535062605287b376b385b365b360b3b083)) = box306_gram79_run0 := by decide +kernel

private theorem box306_gram79_run : box306_gram78_left.bind (run signs 13 0xb07570835083706380535062605287b376b385b365b360b3b083) = box306_gram79_run0 :=
  box306_gram79_run0_eq

def box306_gram79 : Tree 12 := .close 13 0xb07570835083706380535062605287b376b385b365b360b3b083
theorem box306_gram79_checked : box306_gram79.checkToFrom signs ((TwelveFrame.finish placements) bounds306) box306_gram78_left = true :=
  Tree.checkToFrom_close_eq box306_gram79_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
