module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Geometry.Top30205.Part299.Row30205Box299.Bounds

public import LinePackings.Certificates.Geometry.Top30205.Part299.Row30205Box299.Bounds

/-! # Gram and frame checks on coherence interval 299
-/

@[expose] public section
namespace LinePackings.Certificates.Geometry.Top30205
open RankThreeGram Census Census.PackedDisk
open Schur.Orientations

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box299_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box299_gram28_left.bind (run signs 15 0x7063765370b260b26582823085b682b632b6b29672b532b5b26565b36582))).map Grid.toRows)
private def box299_gram29_run0 : Option (Grid 12) := box299_gram29_run0Rows.map Grid.ofRows
private theorem box299_gram29_run0_eq : (box299_gram28_left.bind (run signs 15 0x7063765370b260b26582823085b682b632b6b29672b532b5b26565b36582)) = box299_gram29_run0 := by decide +kernel

private theorem box299_gram29_run : box299_gram28_left.bind (run signs 15 0x7063765370b260b26582823085b682b632b6b29672b532b5b26565b36582) = box299_gram29_run0 :=
  box299_gram29_run0_eq

def box299_gram29 : Tree 12 := .close 15 0x7063765370b260b26582823085b682b632b6b29672b532b5b26565b36582
theorem box299_gram29_checked : box299_gram29.checkToFrom signs ((TwelveFrame.finish placements) bounds299) box299_gram28_left = true :=
  Tree.checkToFrom_close_eq box299_gram29_run (by decide +kernel)

end LinePackings.Certificates.Geometry.Top30205
