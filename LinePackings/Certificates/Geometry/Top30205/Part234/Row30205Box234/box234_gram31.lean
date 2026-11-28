module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part234.Row30205Box234.Bounds

/-! # Gram and frame checks on coherence interval 234
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box234_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box234_gram25_right.bind (run signs 5 0x206565b360b365828230))).map Grid.toRows)
private def box234_gram31_run0 : Option (Grid 12) := box234_gram31_run0Rows.map Grid.ofRows
private theorem box234_gram31_run0_eq : (box234_gram25_right.bind (run signs 5 0x206565b360b365828230)) = box234_gram31_run0 := by decide +kernel

private theorem box234_gram31_run : box234_gram25_right.bind (run signs 5 0x206565b360b365828230) = box234_gram31_run0 :=
  box234_gram31_run0_eq

def box234_gram31 : Tree 12 := .close 5 0x206565b360b365828230
theorem box234_gram31_checked : box234_gram31.checkToFrom signs ((TwelveFrame.finish placements) bounds234) box234_gram25_right = true :=
  Tree.checkToFrom_close_eq box234_gram31_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
