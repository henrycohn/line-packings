module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part308.Row30205Box308.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part308.Row30205Box308.Bounds

/-! # Gram and frame checks on coherence interval 308
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box308_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box308_gram84_left.bind (run signs 14 0xb07570835083706380535062605285b753b787b376b365b360b3b083))).map Grid.toRows)
private def box308_gram85_run0 : Option (Grid 12) := box308_gram85_run0Rows.map Grid.ofRows
private theorem box308_gram85_run0_eq : (box308_gram84_left.bind (run signs 14 0xb07570835083706380535062605285b753b787b376b365b360b3b083)) = box308_gram85_run0 := by decide +kernel

private theorem box308_gram85_run : box308_gram84_left.bind (run signs 14 0xb07570835083706380535062605285b753b787b376b365b360b3b083) = box308_gram85_run0 :=
  box308_gram85_run0_eq

def box308_gram85 : Tree 12 := .close 14 0xb07570835083706380535062605285b753b787b376b365b360b3b083
theorem box308_gram85_checked : box308_gram85.checkToFrom signs ((TwelveFrame.finish placements) bounds308) box308_gram84_left = true :=
  Tree.checkToFrom_close_eq box308_gram85_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
