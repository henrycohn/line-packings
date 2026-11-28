module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box10.Bounds

/-! # Gram checks for row 27029 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram1_left.bind (run row27029Orientation.signs 6 0xa0537031a3b873b8b483b753))).map Grid.toRows)
private def box27029_10_gram2_run0 : Option (Grid 12) := box27029_10_gram2_run0Rows.map Grid.ofRows
private theorem box27029_10_gram2_run0_eq : (box27029_10_gram1_left.bind (run row27029Orientation.signs 6 0xa0537031a3b873b8b483b753)) = box27029_10_gram2_run0 := by decide +kernel

private theorem box27029_10_gram2_run : box27029_10_gram1_left.bind (run row27029Orientation.signs 6 0xa0537031a3b873b8b483b753) = box27029_10_gram2_run0 :=
  box27029_10_gram2_run0_eq

private def box27029_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram2_run0 0 0 1 11 (79918250275277) false).map Grid.toRows)
private def box27029_10_gram2_left : Option (Grid 12) := box27029_10_gram2_leftRows.map Grid.ofRows
private theorem box27029_10_gram2_left_eq : splitChild? row27029Orientation.signs box27029_10_gram2_run0 0 0 1 11 (79918250275277) false = box27029_10_gram2_left := by decide +kernel

private def box27029_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram2_run0 0 0 1 11 (79918250275277) true).map Grid.toRows)
private def box27029_10_gram2_right : Option (Grid 12) := box27029_10_gram2_rightRows.map Grid.ofRows
private theorem box27029_10_gram2_right_eq : splitChild? row27029Orientation.signs box27029_10_gram2_run0 0 0 1 11 (79918250275277) true = box27029_10_gram2_right := by decide +kernel

private def box27029_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram2_left.bind (run row27029Orientation.signs 15 0x74a5a475a47354a15471a45174317410a3b873b8a1b571b5ba75b781b751))).map Grid.toRows)
private def box27029_10_gram3_run0 : Option (Grid 12) := box27029_10_gram3_run0Rows.map Grid.ofRows
private theorem box27029_10_gram3_run0_eq : (box27029_10_gram2_left.bind (run row27029Orientation.signs 15 0x74a5a475a47354a15471a45174317410a3b873b8a1b571b5ba75b781b751)) = box27029_10_gram3_run0 := by decide +kernel

private theorem box27029_10_gram3_run : box27029_10_gram2_left.bind (run row27029Orientation.signs 15 0x74a5a475a47354a15471a45174317410a3b873b8a1b571b5ba75b781b751) = box27029_10_gram3_run0 :=
  box27029_10_gram3_run0_eq

def box27029_10_gram3 : Tree 12 := .close 15 0x74a5a475a47354a15471a45174317410a3b873b8a1b571b5ba75b781b751
private theorem box27029_10_gram3_checked : box27029_10_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram3_run (by decide +kernel)

private theorem box27029_10_gram4_run : box27029_10_gram2_right.bind (run row27029Orientation.signs 0 0x0) = box27029_10_gram2_right :=
  run_from_zero row27029Orientation.signs 0 box27029_10_gram2_right

private def box27029_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram2_right 0 0 3 11 (-135020474826113) false).map Grid.toRows)
private def box27029_10_gram4_left : Option (Grid 12) := box27029_10_gram4_leftRows.map Grid.ofRows
private theorem box27029_10_gram4_left_eq : splitChild? row27029Orientation.signs box27029_10_gram2_right 0 0 3 11 (-135020474826113) false = box27029_10_gram4_left := by decide +kernel

private def box27029_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram2_right 0 0 3 11 (-135020474826113) true).map Grid.toRows)
private def box27029_10_gram4_right : Option (Grid 12) := box27029_10_gram4_rightRows.map Grid.ofRows
private theorem box27029_10_gram4_right_eq : splitChild? row27029Orientation.signs box27029_10_gram2_right 0 0 3 11 (-135020474826113) true = box27029_10_gram4_right := by decide +kernel

private def box27029_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_10_gram5_run0 : Option (Grid 12) := box27029_10_gram5_run0Rows.map Grid.ofRows
private theorem box27029_10_gram5_run0_eq : (box27029_10_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_10_gram5_run0 := by decide +kernel

private theorem box27029_10_gram5_run : box27029_10_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_10_gram5_run0 :=
  box27029_10_gram5_run0_eq

def box27029_10_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_10_gram5_checked : box27029_10_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram5_run (by decide +kernel)

private def box27029_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram4_right.bind (run row27029Orientation.signs 4 0xb041a051b043b431))).map Grid.toRows)
private def box27029_10_gram6_run0 : Option (Grid 12) := box27029_10_gram6_run0Rows.map Grid.ofRows
private theorem box27029_10_gram6_run0_eq : (box27029_10_gram4_right.bind (run row27029Orientation.signs 4 0xb041a051b043b431)) = box27029_10_gram6_run0 := by decide +kernel

private theorem box27029_10_gram6_run : box27029_10_gram4_right.bind (run row27029Orientation.signs 4 0xb041a051b043b431) = box27029_10_gram6_run0 :=
  box27029_10_gram6_run0_eq

private def box27029_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram6_run0 0 0 1 11 (101240488248526) false).map Grid.toRows)
private def box27029_10_gram6_left : Option (Grid 12) := box27029_10_gram6_leftRows.map Grid.ofRows
private theorem box27029_10_gram6_left_eq : splitChild? row27029Orientation.signs box27029_10_gram6_run0 0 0 1 11 (101240488248526) false = box27029_10_gram6_left := by decide +kernel

private def box27029_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram6_run0 0 0 1 11 (101240488248526) true).map Grid.toRows)
private def box27029_10_gram6_right : Option (Grid 12) := box27029_10_gram6_rightRows.map Grid.ofRows
private theorem box27029_10_gram6_right_eq : splitChild? row27029Orientation.signs box27029_10_gram6_run0 0 0 1 11 (101240488248526) true = box27029_10_gram6_right := by decide +kernel

private def box27029_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram6_left.bind (run row27029Orientation.signs 7 0xa0b1a051b041b4a0a1b550b1b031))).map Grid.toRows)
private def box27029_10_gram7_run0 : Option (Grid 12) := box27029_10_gram7_run0Rows.map Grid.ofRows
private theorem box27029_10_gram7_run0_eq : (box27029_10_gram6_left.bind (run row27029Orientation.signs 7 0xa0b1a051b041b4a0a1b550b1b031)) = box27029_10_gram7_run0 := by decide +kernel

private theorem box27029_10_gram7_run : box27029_10_gram6_left.bind (run row27029Orientation.signs 7 0xa0b1a051b041b4a0a1b550b1b031) = box27029_10_gram7_run0 :=
  box27029_10_gram7_run0_eq

private def box27029_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram7_run0 0 0 3 11 (-116584682165803) false).map Grid.toRows)
private def box27029_10_gram7_left : Option (Grid 12) := box27029_10_gram7_leftRows.map Grid.ofRows
private theorem box27029_10_gram7_left_eq : splitChild? row27029Orientation.signs box27029_10_gram7_run0 0 0 3 11 (-116584682165803) false = box27029_10_gram7_left := by decide +kernel

private def box27029_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_10_gram7_run0 0 0 3 11 (-116584682165803) true).map Grid.toRows)
private def box27029_10_gram7_right : Option (Grid 12) := box27029_10_gram7_rightRows.map Grid.ofRows
private theorem box27029_10_gram7_right_eq : splitChild? row27029Orientation.signs box27029_10_gram7_run0 0 0 3 11 (-116584682165803) true = box27029_10_gram7_right := by decide +kernel

private def box27029_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram7_left.bind (run row27029Orientation.signs 11 0xa341a140a4b8a3b8a0b484b3b043a0b1b041b431b4a0))).map Grid.toRows)
private def box27029_10_gram8_run0 : Option (Grid 12) := box27029_10_gram8_run0Rows.map Grid.ofRows
private theorem box27029_10_gram8_run0_eq : (box27029_10_gram7_left.bind (run row27029Orientation.signs 11 0xa341a140a4b8a3b8a0b484b3b043a0b1b041b431b4a0)) = box27029_10_gram8_run0 := by decide +kernel

private theorem box27029_10_gram8_run : box27029_10_gram7_left.bind (run row27029Orientation.signs 11 0xa341a140a4b8a3b8a0b484b3b043a0b1b041b431b4a0) = box27029_10_gram8_run0 :=
  box27029_10_gram8_run0_eq

def box27029_10_gram8 : Tree 12 := .close 11 0xa341a140a4b8a3b8a0b484b3b043a0b1b041b431b4a0
private theorem box27029_10_gram8_checked : box27029_10_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27029_10_gram8_run (by decide +kernel)

private def box27029_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram7_right.bind (run row27029Orientation.signs 12 0xa431a3b8ba43a143a341b4a0a4b884b3a0b1b041b431b4a0))).map Grid.toRows)
private def box27029_10_gram9_run0 : Option (Grid 12) := box27029_10_gram9_run0Rows.map Grid.ofRows
private theorem box27029_10_gram9_run0_eq : (box27029_10_gram7_right.bind (run row27029Orientation.signs 12 0xa431a3b8ba43a143a341b4a0a4b884b3a0b1b041b431b4a0)) = box27029_10_gram9_run0 := by decide +kernel

private theorem box27029_10_gram9_run : box27029_10_gram7_right.bind (run row27029Orientation.signs 12 0xa431a3b8ba43a143a341b4a0a4b884b3a0b1b041b431b4a0) = box27029_10_gram9_run0 :=
  box27029_10_gram9_run0_eq

def box27029_10_gram9 : Tree 12 := .close 12 0xa431a3b8ba43a143a341b4a0a4b884b3a0b1b041b431b4a0
private theorem box27029_10_gram9_checked : box27029_10_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram9_run (by decide +kernel)

def box27029_10_gram7 : Tree 12 := .split 7 0xa0b1a051b041b4a0a1b550b1b031 3 11 (-116584682165803) box27029_10_gram8 box27029_10_gram9
private theorem box27029_10_gram7_checked : box27029_10_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram7_run box27029_10_gram7_left_eq box27029_10_gram7_right_eq box27029_10_gram8_checked box27029_10_gram9_checked

private def box27029_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_10_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a140a0b4b431b031a4b0))).map Grid.toRows)
private def box27029_10_gram10_run0 : Option (Grid 12) := box27029_10_gram10_run0Rows.map Grid.ofRows
private theorem box27029_10_gram10_run0_eq : (box27029_10_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a140a0b4b431b031a4b0)) = box27029_10_gram10_run0 := by decide +kernel

private theorem box27029_10_gram10_run : box27029_10_gram6_right.bind (run row27029Orientation.signs 8 0xa143a341a4b0a140a0b4b431b031a4b0) = box27029_10_gram10_run0 :=
  box27029_10_gram10_run0_eq

def box27029_10_gram10 : Tree 12 := .close 8 0xa143a341a4b0a140a0b4b431b031a4b0
private theorem box27029_10_gram10_checked : box27029_10_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27029_10_gram10_run (by decide +kernel)

def box27029_10_gram6 : Tree 12 := .split 4 0xb041a051b043b431 1 11 (101240488248526) box27029_10_gram7 box27029_10_gram10
private theorem box27029_10_gram6_checked : box27029_10_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram6_run box27029_10_gram6_left_eq box27029_10_gram6_right_eq box27029_10_gram7_checked box27029_10_gram10_checked

def box27029_10_gram4 : Tree 12 := .split 0 0x0 3 11 (-135020474826113) box27029_10_gram5 box27029_10_gram6
private theorem box27029_10_gram4_checked : box27029_10_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_10_gram4_run box27029_10_gram4_left_eq box27029_10_gram4_right_eq box27029_10_gram5_checked box27029_10_gram6_checked

def box27029_10_gram2 : Tree 12 := .split 6 0xa0537031a3b873b8b483b753 1 11 (79918250275277) box27029_10_gram3 box27029_10_gram4
theorem box27029_10_gram2_checked : box27029_10_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_10_gram2_run box27029_10_gram2_left_eq box27029_10_gram2_right_eq box27029_10_gram3_checked box27029_10_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
