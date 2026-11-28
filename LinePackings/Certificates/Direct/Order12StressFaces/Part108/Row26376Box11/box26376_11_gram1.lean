module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box11.Bounds

/-! # Gram checks for row 26376 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram0_left.bind (run row26376Orientation.signs 3 0xa3b8ba53b143))).map Grid.toRows)
private def box26376_11_gram1_run0 : Option (Grid 12) := box26376_11_gram1_run0Rows.map Grid.ofRows
private theorem box26376_11_gram1_run0_eq : (box26376_11_gram0_left.bind (run row26376Orientation.signs 3 0xa3b8ba53b143)) = box26376_11_gram1_run0 := by decide +kernel

private theorem box26376_11_gram1_run : box26376_11_gram0_left.bind (run row26376Orientation.signs 3 0xa3b8ba53b143) = box26376_11_gram1_run0 :=
  box26376_11_gram1_run0_eq

private def box26376_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram1_run0 0 0 1 11 (80268528514675) false).map Grid.toRows)
private def box26376_11_gram1_left : Option (Grid 12) := box26376_11_gram1_leftRows.map Grid.ofRows
private theorem box26376_11_gram1_left_eq : splitChild? row26376Orientation.signs box26376_11_gram1_run0 0 0 1 11 (80268528514675) false = box26376_11_gram1_left := by decide +kernel

private def box26376_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_11_gram1_run0 0 0 1 11 (80268528514675) true).map Grid.toRows)
private def box26376_11_gram1_right : Option (Grid 12) := box26376_11_gram1_rightRows.map Grid.ofRows
private theorem box26376_11_gram1_right_eq : splitChild? row26376Orientation.signs box26376_11_gram1_run0 0 0 1 11 (80268528514675) true = box26376_11_gram1_right := by decide +kernel

private def box26376_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram1_left.bind (run row26376Orientation.signs 5 0xb3a8a395a9b1ba81ba51))).map Grid.toRows)
private def box26376_11_gram2_run0 : Option (Grid 12) := box26376_11_gram2_run0Rows.map Grid.ofRows
private theorem box26376_11_gram2_run0_eq : (box26376_11_gram1_left.bind (run row26376Orientation.signs 5 0xb3a8a395a9b1ba81ba51)) = box26376_11_gram2_run0 := by decide +kernel

private theorem box26376_11_gram2_run : box26376_11_gram1_left.bind (run row26376Orientation.signs 5 0xb3a8a395a9b1ba81ba51) = box26376_11_gram2_run0 :=
  box26376_11_gram2_run0_eq

def box26376_11_gram2 : Tree 12 := .close 5 0xb3a8a395a9b1ba81ba51
private theorem box26376_11_gram2_checked : box26376_11_gram2.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box26376_11_gram2_run (by decide +kernel)

private def box26376_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_11_gram1_right.bind (run row26376Orientation.signs 11 0xb3a8a395a9b3ba93b3a8a395a9b3b310b043b041b431))).map Grid.toRows)
private def box26376_11_gram3_run0 : Option (Grid 12) := box26376_11_gram3_run0Rows.map Grid.ofRows
private theorem box26376_11_gram3_run0_eq : (box26376_11_gram1_right.bind (run row26376Orientation.signs 11 0xb3a8a395a9b3ba93b3a8a395a9b3b310b043b041b431)) = box26376_11_gram3_run0 := by decide +kernel

private theorem box26376_11_gram3_run : box26376_11_gram1_right.bind (run row26376Orientation.signs 11 0xb3a8a395a9b3ba93b3a8a395a9b3b310b043b041b431) = box26376_11_gram3_run0 :=
  box26376_11_gram3_run0_eq

def box26376_11_gram3 : Tree 12 := .close 11 0xb3a8a395a9b3ba93b3a8a395a9b3b310b043b041b431
private theorem box26376_11_gram3_checked : box26376_11_gram3.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box26376_11_gram3_run (by decide +kernel)

def box26376_11_gram1 : Tree 12 := .split 3 0xa3b8ba53b143 1 11 (80268528514675) box26376_11_gram2 box26376_11_gram3
theorem box26376_11_gram1_checked : box26376_11_gram1.checkToFrom row26376Orientation.signs (fun _ => false) box26376_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box26376_11_gram1_run box26376_11_gram1_left_eq box26376_11_gram1_right_eq box26376_11_gram2_checked box26376_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
