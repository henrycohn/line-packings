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

private def box302_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box302_gram28_left.bind (run signs 14 0x7063765370b260b26582823085b682b6b29672b5b265326565b36582))).map Grid.toRows)
private def box302_gram29_run0 : Option (Grid 12) := box302_gram29_run0Rows.map Grid.ofRows
private theorem box302_gram29_run0_eq : (box302_gram28_left.bind (run signs 14 0x7063765370b260b26582823085b682b6b29672b5b265326565b36582)) = box302_gram29_run0 := by decide +kernel

private theorem box302_gram29_run : box302_gram28_left.bind (run signs 14 0x7063765370b260b26582823085b682b6b29672b5b265326565b36582) = box302_gram29_run0 :=
  box302_gram29_run0_eq

def box302_gram29 : Tree 12 := .close 14 0x7063765370b260b26582823085b682b6b29672b5b265326565b36582
theorem box302_gram29_checked : box302_gram29.checkToFrom signs ((TwelveFrame.finish placements) bounds302) box302_gram28_left = true :=
  Tree.checkToFrom_close_eq box302_gram29_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
