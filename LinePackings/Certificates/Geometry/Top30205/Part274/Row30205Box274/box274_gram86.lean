module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part274.Row30205Box274.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part274.Row30205Box274.Bounds

/-! # Gram and frame checks on coherence interval 274
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box274_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box274_gram68_right.bind (run signs 10 0x206565b360b35093b0835083b6539543b0729052))).map Grid.toRows)
private def box274_gram86_run0 : Option (Grid 12) := box274_gram86_run0Rows.map Grid.ofRows
private theorem box274_gram86_run0_eq : (box274_gram68_right.bind (run signs 10 0x206565b360b35093b0835083b6539543b0729052)) = box274_gram86_run0 := by decide +kernel

private theorem box274_gram86_run : box274_gram68_right.bind (run signs 10 0x206565b360b35093b0835083b6539543b0729052) = box274_gram86_run0 :=
  box274_gram86_run0_eq

def box274_gram86 : Tree 12 := .close 10 0x206565b360b35093b0835083b6539543b0729052
theorem box274_gram86_checked : box274_gram86.checkToFrom signs ((TwelveFrame.finish placements) bounds274) box274_gram68_right = true :=
  Tree.checkToFrom_close_eq box274_gram86_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
