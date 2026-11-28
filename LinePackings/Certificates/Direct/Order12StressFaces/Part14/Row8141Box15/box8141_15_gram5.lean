module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram4_left.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b1b197))).map Grid.toRows)
private def box8141_15_gram5_run0 : Option (Grid 12) := box8141_15_gram5_run0Rows.map Grid.ofRows
private theorem box8141_15_gram5_run0_eq : (box8141_15_gram4_left.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b1b197)) = box8141_15_gram5_run0 := by decide +kernel

private theorem box8141_15_gram5_run : box8141_15_gram4_left.bind (run row8141Orientation.signs 7 0x76b996b776b996b776b996b1b197) = box8141_15_gram5_run0 :=
  box8141_15_gram5_run0_eq

private def box8141_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram5_run0 0 0 1 9 (106166641845101) false).map Grid.toRows)
private def box8141_15_gram5_left : Option (Grid 12) := box8141_15_gram5_leftRows.map Grid.ofRows
private theorem box8141_15_gram5_left_eq : splitChild? row8141Orientation.signs box8141_15_gram5_run0 0 0 1 9 (106166641845101) false = box8141_15_gram5_left := by decide +kernel

private def box8141_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram5_run0 0 0 1 9 (106166641845101) true).map Grid.toRows)
private def box8141_15_gram5_right : Option (Grid 12) := box8141_15_gram5_rightRows.map Grid.ofRows
private theorem box8141_15_gram5_right_eq : splitChild? row8141Orientation.signs box8141_15_gram5_run0 0 0 1 9 (106166641845101) true = box8141_15_gram5_right := by decide +kernel

private def box8141_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram5_left.bind (run row8141Orientation.signs 3 0x97b676919671))).map Grid.toRows)
private def box8141_15_gram6_run0 : Option (Grid 12) := box8141_15_gram6_run0Rows.map Grid.ofRows
private theorem box8141_15_gram6_run0_eq : (box8141_15_gram5_left.bind (run row8141Orientation.signs 3 0x97b676919671)) = box8141_15_gram6_run0 := by decide +kernel

private theorem box8141_15_gram6_run : box8141_15_gram5_left.bind (run row8141Orientation.signs 3 0x97b676919671) = box8141_15_gram6_run0 :=
  box8141_15_gram6_run0_eq

def box8141_15_gram6 : Tree 12 := .close 3 0x97b676919671
private theorem box8141_15_gram6_checked : box8141_15_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram6_run (by decide +kernel)

private def box8141_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram5_right.bind (run row8141Orientation.signs 13 0x97b67691967176b996b76194769196b77691967176b996b796b1))).map Grid.toRows)
private def box8141_15_gram7_run0 : Option (Grid 12) := box8141_15_gram7_run0Rows.map Grid.ofRows
private theorem box8141_15_gram7_run0_eq : (box8141_15_gram5_right.bind (run row8141Orientation.signs 13 0x97b67691967176b996b76194769196b77691967176b996b796b1)) = box8141_15_gram7_run0 := by decide +kernel

private theorem box8141_15_gram7_run : box8141_15_gram5_right.bind (run row8141Orientation.signs 13 0x97b67691967176b996b76194769196b77691967176b996b796b1) = box8141_15_gram7_run0 :=
  box8141_15_gram7_run0_eq

def box8141_15_gram7 : Tree 12 := .close 13 0x97b67691967176b996b76194769196b77691967176b996b796b1
private theorem box8141_15_gram7_checked : box8141_15_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram7_run (by decide +kernel)

def box8141_15_gram5 : Tree 12 := .split 7 0x76b996b776b996b776b996b1b197 1 9 (106166641845101) box8141_15_gram6 box8141_15_gram7
theorem box8141_15_gram5_checked : box8141_15_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram5_run box8141_15_gram5_left_eq box8141_15_gram5_right_eq box8141_15_gram6_checked box8141_15_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
