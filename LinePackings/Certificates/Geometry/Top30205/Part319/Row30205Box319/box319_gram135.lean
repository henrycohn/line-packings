module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part319.Row30205Box319.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part319.Row30205Box319.Bounds

/-! # Gram and frame checks on coherence interval 319
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box319_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box319_gram134_left.bind (run signs 17 0x83b0b350b07570835083706380535062605285b753b787b376b365b360b3b0835083))).map Grid.toRows)
private def box319_gram135_run0 : Option (Grid 12) := box319_gram135_run0Rows.map Grid.ofRows
private theorem box319_gram135_run0_eq : (box319_gram134_left.bind (run signs 17 0x83b0b350b07570835083706380535062605285b753b787b376b365b360b3b0835083)) = box319_gram135_run0 := by decide +kernel

private theorem box319_gram135_run : box319_gram134_left.bind (run signs 17 0x83b0b350b07570835083706380535062605285b753b787b376b365b360b3b0835083) = box319_gram135_run0 :=
  box319_gram135_run0_eq

def box319_gram135 : Tree 12 := .close 17 0x83b0b350b07570835083706380535062605285b753b787b376b365b360b3b0835083
theorem box319_gram135_checked : box319_gram135.checkToFrom signs ((TwelveFrame.finish placements) bounds319) box319_gram134_left = true :=
  Tree.checkToFrom_close_eq box319_gram135_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
