module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part300.Row30205Box300.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part300.Row30205Box300.Bounds

/-! # Gram and frame checks on coherence interval 300
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box300_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box300_gram33_left.bind (run signs 14 0xb07570835083706380535062605285b753b787b376b365b360b3b083))).map Grid.toRows)
private def box300_gram34_run0 : Option (Grid 12) := box300_gram34_run0Rows.map Grid.ofRows
private theorem box300_gram34_run0_eq : (box300_gram33_left.bind (run signs 14 0xb07570835083706380535062605285b753b787b376b365b360b3b083)) = box300_gram34_run0 := by decide +kernel

private theorem box300_gram34_run : box300_gram33_left.bind (run signs 14 0xb07570835083706380535062605285b753b787b376b365b360b3b083) = box300_gram34_run0 :=
  box300_gram34_run0_eq

def box300_gram34 : Tree 12 := .close 14 0xb07570835083706380535062605285b753b787b376b365b360b3b083
theorem box300_gram34_checked : box300_gram34.checkToFrom signs ((TwelveFrame.finish placements) bounds300) box300_gram33_left = true :=
  Tree.checkToFrom_close_eq box300_gram34_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
