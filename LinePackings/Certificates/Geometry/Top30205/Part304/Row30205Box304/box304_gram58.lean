module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part304.Row30205Box304.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part304.Row30205Box304.Bounds

/-! # Gram and frame checks on coherence interval 304
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box304_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box304_gram56_right.bind (run signs 21 0x43212130321042b921b943b832b631b6b296b2659265b165918498b395b365b361b3b453658293b1b631))).map Grid.toRows)
private def box304_gram58_run0 : Option (Grid 12) := box304_gram58_run0Rows.map Grid.ofRows
private theorem box304_gram58_run0_eq : (box304_gram56_right.bind (run signs 21 0x43212130321042b921b943b832b631b6b296b2659265b165918498b395b365b361b3b453658293b1b631)) = box304_gram58_run0 := by decide +kernel

private theorem box304_gram58_run : box304_gram56_right.bind (run signs 21 0x43212130321042b921b943b832b631b6b296b2659265b165918498b395b365b361b3b453658293b1b631) = box304_gram58_run0 :=
  box304_gram58_run0_eq

def box304_gram58 : Tree 12 := .close 21 0x43212130321042b921b943b832b631b6b296b2659265b165918498b395b365b361b3b453658293b1b631
theorem box304_gram58_checked : box304_gram58.checkToFrom signs ((TwelveFrame.finish placements) bounds304) box304_gram56_right = true :=
  Tree.checkToFrom_close_eq box304_gram58_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
