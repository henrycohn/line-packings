module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part277.Row30205Box277.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part277.Row30205Box277.Bounds

/-! # Gram and frame checks on coherence interval 277
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box277_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box277_gram68_right.bind (run signs 8 0x206565b360b35093b0839543b0729052))).map Grid.toRows)
private def box277_gram86_run0 : Option (Grid 12) := box277_gram86_run0Rows.map Grid.ofRows
private theorem box277_gram86_run0_eq : (box277_gram68_right.bind (run signs 8 0x206565b360b35093b0839543b0729052)) = box277_gram86_run0 := by decide +kernel

private theorem box277_gram86_run : box277_gram68_right.bind (run signs 8 0x206565b360b35093b0839543b0729052) = box277_gram86_run0 :=
  box277_gram86_run0_eq

def box277_gram86 : Tree 12 := .close 8 0x206565b360b35093b0839543b0729052
theorem box277_gram86_checked : box277_gram86.checkToFrom signs ((TwelveFrame.finish placements) bounds277) box277_gram68_right = true :=
  Tree.checkToFrom_close_eq box277_gram86_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
