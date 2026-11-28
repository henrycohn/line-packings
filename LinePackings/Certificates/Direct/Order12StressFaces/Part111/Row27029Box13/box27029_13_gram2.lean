module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

/-! # Gram checks for row 27029 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram1_left.bind (run row27029Orientation.signs 4 0xa051a053a3b8b483))).map Grid.toRows)
private def box27029_13_gram2_run0 : Option (Grid 12) := box27029_13_gram2_run0Rows.map Grid.ofRows
private theorem box27029_13_gram2_run0_eq : (box27029_13_gram1_left.bind (run row27029Orientation.signs 4 0xa051a053a3b8b483)) = box27029_13_gram2_run0 := by decide +kernel

private theorem box27029_13_gram2_run : box27029_13_gram1_left.bind (run row27029Orientation.signs 4 0xa051a053a3b8b483) = box27029_13_gram2_run0 :=
  box27029_13_gram2_run0_eq

private def box27029_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram2_run0 0 0 1 11 (85501580066697) false).map Grid.toRows)
private def box27029_13_gram2_left : Option (Grid 12) := box27029_13_gram2_leftRows.map Grid.ofRows
private theorem box27029_13_gram2_left_eq : splitChild? row27029Orientation.signs box27029_13_gram2_run0 0 0 1 11 (85501580066697) false = box27029_13_gram2_left := by decide +kernel

private def box27029_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram2_run0 0 0 1 11 (85501580066697) true).map Grid.toRows)
private def box27029_13_gram2_right : Option (Grid 12) := box27029_13_gram2_rightRows.map Grid.ofRows
private theorem box27029_13_gram2_right_eq : splitChild? row27029Orientation.signs box27029_13_gram2_run0 0 0 1 11 (85501580066697) true = box27029_13_gram2_right := by decide +kernel

private def box27029_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram2_left.bind (run row27029Orientation.signs 19 0xa043a341a041a431a143a451a3415471a45174317410a3b8703173b8a1b571b5ba75b781b751))).map Grid.toRows)
private def box27029_13_gram3_run0 : Option (Grid 12) := box27029_13_gram3_run0Rows.map Grid.ofRows
private theorem box27029_13_gram3_run0_eq : (box27029_13_gram2_left.bind (run row27029Orientation.signs 19 0xa043a341a041a431a143a451a3415471a45174317410a3b8703173b8a1b571b5ba75b781b751)) = box27029_13_gram3_run0 := by decide +kernel

private theorem box27029_13_gram3_run : box27029_13_gram2_left.bind (run row27029Orientation.signs 19 0xa043a341a041a431a143a451a3415471a45174317410a3b8703173b8a1b571b5ba75b781b751) = box27029_13_gram3_run0 :=
  box27029_13_gram3_run0_eq

def box27029_13_gram3 : Tree 12 := .close 19 0xa043a341a041a431a143a451a3415471a45174317410a3b8703173b8a1b571b5ba75b781b751
private theorem box27029_13_gram3_checked : box27029_13_gram3.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram3_run (by decide +kernel)

private def box27029_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram2_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_13_gram4_run0 : Option (Grid 12) := box27029_13_gram4_run0Rows.map Grid.ofRows
private theorem box27029_13_gram4_run0_eq : (box27029_13_gram2_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_13_gram4_run0 := by decide +kernel

private theorem box27029_13_gram4_run : box27029_13_gram2_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_13_gram4_run0 :=
  box27029_13_gram4_run0_eq

private def box27029_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram4_run0 0 0 3 11 (-130842094342288) false).map Grid.toRows)
private def box27029_13_gram4_left : Option (Grid 12) := box27029_13_gram4_leftRows.map Grid.ofRows
private theorem box27029_13_gram4_left_eq : splitChild? row27029Orientation.signs box27029_13_gram4_run0 0 0 3 11 (-130842094342288) false = box27029_13_gram4_left := by decide +kernel

private def box27029_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram4_run0 0 0 3 11 (-130842094342288) true).map Grid.toRows)
private def box27029_13_gram4_right : Option (Grid 12) := box27029_13_gram4_rightRows.map Grid.ofRows
private theorem box27029_13_gram4_right_eq : splitChild? row27029Orientation.signs box27029_13_gram4_run0 0 0 3 11 (-130842094342288) true = box27029_13_gram4_right := by decide +kernel

private def box27029_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram4_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_13_gram5_run0 : Option (Grid 12) := box27029_13_gram5_run0Rows.map Grid.ofRows
private theorem box27029_13_gram5_run0_eq : (box27029_13_gram4_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_13_gram5_run0 := by decide +kernel

private theorem box27029_13_gram5_run : box27029_13_gram4_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_13_gram5_run0 :=
  box27029_13_gram5_run0_eq

def box27029_13_gram5 : Tree 12 := .close 1 0xb031
private theorem box27029_13_gram5_checked : box27029_13_gram5.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram5_run (by decide +kernel)

private theorem box27029_13_gram6_run : box27029_13_gram4_right.bind (run row27029Orientation.signs 0 0x0) = box27029_13_gram4_right :=
  run_from_zero row27029Orientation.signs 0 box27029_13_gram4_right

private def box27029_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram4_right 0 0 1 11 (106077981028176) false).map Grid.toRows)
private def box27029_13_gram6_left : Option (Grid 12) := box27029_13_gram6_leftRows.map Grid.ofRows
private theorem box27029_13_gram6_left_eq : splitChild? row27029Orientation.signs box27029_13_gram4_right 0 0 1 11 (106077981028176) false = box27029_13_gram6_left := by decide +kernel

private def box27029_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram4_right 0 0 1 11 (106077981028176) true).map Grid.toRows)
private def box27029_13_gram6_right : Option (Grid 12) := box27029_13_gram6_rightRows.map Grid.ofRows
private theorem box27029_13_gram6_right_eq : splitChild? row27029Orientation.signs box27029_13_gram4_right 0 0 1 11 (106077981028176) true = box27029_13_gram6_right := by decide +kernel

private def box27029_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram6_left.bind (run row27029Orientation.signs 6 0xa051a4b0a1b550b1b431b031))).map Grid.toRows)
private def box27029_13_gram7_run0 : Option (Grid 12) := box27029_13_gram7_run0Rows.map Grid.ofRows
private theorem box27029_13_gram7_run0_eq : (box27029_13_gram6_left.bind (run row27029Orientation.signs 6 0xa051a4b0a1b550b1b431b031)) = box27029_13_gram7_run0 := by decide +kernel

private theorem box27029_13_gram7_run : box27029_13_gram6_left.bind (run row27029Orientation.signs 6 0xa051a4b0a1b550b1b431b031) = box27029_13_gram7_run0 :=
  box27029_13_gram7_run0_eq

private def box27029_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram7_run0 0 0 3 11 (-113648793968962) false).map Grid.toRows)
private def box27029_13_gram7_left : Option (Grid 12) := box27029_13_gram7_leftRows.map Grid.ofRows
private theorem box27029_13_gram7_left_eq : splitChild? row27029Orientation.signs box27029_13_gram7_run0 0 0 3 11 (-113648793968962) false = box27029_13_gram7_left := by decide +kernel

private def box27029_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram7_run0 0 0 3 11 (-113648793968962) true).map Grid.toRows)
private def box27029_13_gram7_right : Option (Grid 12) := box27029_13_gram7_rightRows.map Grid.ofRows
private theorem box27029_13_gram7_right_eq : splitChild? row27029Orientation.signs box27029_13_gram7_run0 0 0 3 11 (-113648793968962) true = box27029_13_gram7_right := by decide +kernel

private def box27029_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram7_left.bind (run row27029Orientation.signs 8 0xa341a140a4b8a3b8a0b484b3b431b031))).map Grid.toRows)
private def box27029_13_gram8_run0 : Option (Grid 12) := box27029_13_gram8_run0Rows.map Grid.ofRows
private theorem box27029_13_gram8_run0_eq : (box27029_13_gram7_left.bind (run row27029Orientation.signs 8 0xa341a140a4b8a3b8a0b484b3b431b031)) = box27029_13_gram8_run0 := by decide +kernel

private theorem box27029_13_gram8_run : box27029_13_gram7_left.bind (run row27029Orientation.signs 8 0xa341a140a4b8a3b8a0b484b3b431b031) = box27029_13_gram8_run0 :=
  box27029_13_gram8_run0_eq

def box27029_13_gram8 : Tree 12 := .close 8 0xa341a140a4b8a3b8a0b484b3b431b031
private theorem box27029_13_gram8_checked : box27029_13_gram8.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram8_run (by decide +kernel)

private def box27029_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram7_right.bind (run row27029Orientation.signs 13 0x41a3a341a431a143a341a4b884b3b4a0a0b1b041b4a0b043b431))).map Grid.toRows)
private def box27029_13_gram9_run0 : Option (Grid 12) := box27029_13_gram9_run0Rows.map Grid.ofRows
private theorem box27029_13_gram9_run0_eq : (box27029_13_gram7_right.bind (run row27029Orientation.signs 13 0x41a3a341a431a143a341a4b884b3b4a0a0b1b041b4a0b043b431)) = box27029_13_gram9_run0 := by decide +kernel

private theorem box27029_13_gram9_run : box27029_13_gram7_right.bind (run row27029Orientation.signs 13 0x41a3a341a431a143a341a4b884b3b4a0a0b1b041b4a0b043b431) = box27029_13_gram9_run0 :=
  box27029_13_gram9_run0_eq

def box27029_13_gram9 : Tree 12 := .close 13 0x41a3a341a431a143a341a4b884b3b4a0a0b1b041b4a0b043b431
private theorem box27029_13_gram9_checked : box27029_13_gram9.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram9_run (by decide +kernel)

def box27029_13_gram7 : Tree 12 := .split 6 0xa051a4b0a1b550b1b431b031 3 11 (-113648793968962) box27029_13_gram8 box27029_13_gram9
private theorem box27029_13_gram7_checked : box27029_13_gram7.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram7_run box27029_13_gram7_left_eq box27029_13_gram7_right_eq box27029_13_gram8_checked box27029_13_gram9_checked

private def box27029_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram6_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_13_gram10_run0 : Option (Grid 12) := box27029_13_gram10_run0Rows.map Grid.ofRows
private theorem box27029_13_gram10_run0_eq : (box27029_13_gram6_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_13_gram10_run0 := by decide +kernel

private theorem box27029_13_gram10_run : box27029_13_gram6_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_13_gram10_run0 :=
  box27029_13_gram10_run0_eq

def box27029_13_gram10 : Tree 12 := .close 1 0xb031
private theorem box27029_13_gram10_checked : box27029_13_gram10.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram10_run (by decide +kernel)

def box27029_13_gram6 : Tree 12 := .split 0 0x0 1 11 (106077981028176) box27029_13_gram7 box27029_13_gram10
private theorem box27029_13_gram6_checked : box27029_13_gram6.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram6_run box27029_13_gram6_left_eq box27029_13_gram6_right_eq box27029_13_gram7_checked box27029_13_gram10_checked

def box27029_13_gram4 : Tree 12 := .split 1 0xb051 3 11 (-130842094342288) box27029_13_gram5 box27029_13_gram6
private theorem box27029_13_gram4_checked : box27029_13_gram4.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram4_run box27029_13_gram4_left_eq box27029_13_gram4_right_eq box27029_13_gram5_checked box27029_13_gram6_checked

def box27029_13_gram2 : Tree 12 := .split 4 0xa051a053a3b8b483 1 11 (85501580066697) box27029_13_gram3 box27029_13_gram4
theorem box27029_13_gram2_checked : box27029_13_gram2.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram2_run box27029_13_gram2_left_eq box27029_13_gram2_right_eq box27029_13_gram3_checked box27029_13_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
