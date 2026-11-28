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

private def box300_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box300_gram38_left.bind (run signs 6 0x635232b6b296926565b36582))).map Grid.toRows)
private def box300_gram39_run0 : Option (Grid 12) := box300_gram39_run0Rows.map Grid.ofRows
private theorem box300_gram39_run0_eq : (box300_gram38_left.bind (run signs 6 0x635232b6b296926565b36582)) = box300_gram39_run0 := by decide +kernel

private theorem box300_gram39_run : box300_gram38_left.bind (run signs 6 0x635232b6b296926565b36582) = box300_gram39_run0 :=
  box300_gram39_run0_eq

def box300_gram39 : Tree 12 := .close 6 0x635232b6b296926565b36582
theorem box300_gram39_checked : box300_gram39.checkToFrom signs ((TwelveFrame.finish placements) bounds300) box300_gram38_left = true :=
  Tree.checkToFrom_close_eq box300_gram39_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
