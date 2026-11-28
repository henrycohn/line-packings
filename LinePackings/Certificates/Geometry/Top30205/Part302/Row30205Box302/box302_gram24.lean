module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part302.Row30205Box302.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part302.Row30205Box302.Bounds

/-! # Gram and frame checks on coherence interval 302
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box302_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box302_gram23_left.bind (run signs 14 0x206565b360b35093b083954365826072905293b15431319082303120))).map Grid.toRows)
private def box302_gram24_run0 : Option (Grid 12) := box302_gram24_run0Rows.map Grid.ofRows
private theorem box302_gram24_run0_eq : (box302_gram23_left.bind (run signs 14 0x206565b360b35093b083954365826072905293b15431319082303120)) = box302_gram24_run0 := by decide +kernel

private theorem box302_gram24_run : box302_gram23_left.bind (run signs 14 0x206565b360b35093b083954365826072905293b15431319082303120) = box302_gram24_run0 :=
  box302_gram24_run0_eq

def box302_gram24 : Tree 12 := .close 14 0x206565b360b35093b083954365826072905293b15431319082303120
theorem box302_gram24_checked : box302_gram24.checkToFrom signs ((TwelveFrame.finish placements) bounds302) box302_gram23_left = true :=
  Tree.checkToFrom_close_eq box302_gram24_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
