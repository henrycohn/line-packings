module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box07.Bounds

/-! # Gram checks for row 23830 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram1_left.bind (run row23830Orientation.signs 11 0x54b1b15454b1b15454b1b15454b1b15454b1b15454b1))).map Grid.toRows)
private def box23830_7_gram2_run0 : Option (Grid 12) := box23830_7_gram2_run0Rows.map Grid.ofRows
private theorem box23830_7_gram2_run0_eq : (box23830_7_gram1_left.bind (run row23830Orientation.signs 11 0x54b1b15454b1b15454b1b15454b1b15454b1b15454b1)) = box23830_7_gram2_run0 := by decide +kernel

private theorem box23830_7_gram2_run : box23830_7_gram1_left.bind (run row23830Orientation.signs 11 0x54b1b15454b1b15454b1b15454b1b15454b1b15454b1) = box23830_7_gram2_run0 :=
  box23830_7_gram2_run0_eq

def box23830_7_gram2 : Tree 12 := .close 11 0x54b1b15454b1b15454b1b15454b1b15454b1b15454b1
theorem box23830_7_gram2_checked : box23830_7_gram2.checkToFrom row23830Orientation.signs (fun _ => false) box23830_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box23830_7_gram2_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
