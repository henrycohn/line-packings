module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box14.Bounds

/-! # Gram checks for row 23830 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram110_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_14_gram156_run0 : Option (Grid 12) := box23830_14_gram156_run0Rows.map Grid.ofRows
private theorem box23830_14_gram156_run0_eq : (box23830_14_gram110_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_14_gram156_run0 := by decide +kernel

private theorem box23830_14_gram156_run : box23830_14_gram110_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_14_gram156_run0 :=
  box23830_14_gram156_run0_eq

def box23830_14_gram156 : Tree 12 := .close 1 0x98b1
theorem box23830_14_gram156_checked : box23830_14_gram156.checkToFrom row23830Orientation.signs (fun _ => false) box23830_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box23830_14_gram156_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
