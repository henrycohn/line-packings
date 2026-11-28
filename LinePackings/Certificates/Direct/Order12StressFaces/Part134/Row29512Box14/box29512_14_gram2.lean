module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram1_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_14_gram2_run0 : Option (Grid 12) := box29512_14_gram2_run0Rows.map Grid.ofRows
private theorem box29512_14_gram2_run0_eq : (box29512_14_gram1_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_14_gram2_run0 := by decide +kernel

private theorem box29512_14_gram2_run : box29512_14_gram1_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_14_gram2_run0 :=
  box29512_14_gram2_run0_eq

private def box29512_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram2_run0 0 0 4 8 (-164191656871557) false).map Grid.toRows)
private def box29512_14_gram2_left : Option (Grid 12) := box29512_14_gram2_leftRows.map Grid.ofRows
private theorem box29512_14_gram2_left_eq : splitChild? row29512Orientation.signs box29512_14_gram2_run0 0 0 4 8 (-164191656871557) false = box29512_14_gram2_left := by decide +kernel

private def box29512_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram2_run0 0 0 4 8 (-164191656871557) true).map Grid.toRows)
private def box29512_14_gram2_right : Option (Grid 12) := box29512_14_gram2_rightRows.map Grid.ofRows
private theorem box29512_14_gram2_right_eq : splitChild? row29512Orientation.signs box29512_14_gram2_run0 0 0 4 8 (-164191656871557) true = box29512_14_gram2_right := by decide +kernel

private def box29512_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram2_left.bind (run row29512Orientation.signs 1 0x9084))).map Grid.toRows)
private def box29512_14_gram3_run0 : Option (Grid 12) := box29512_14_gram3_run0Rows.map Grid.ofRows
private theorem box29512_14_gram3_run0_eq : (box29512_14_gram2_left.bind (run row29512Orientation.signs 1 0x9084)) = box29512_14_gram3_run0 := by decide +kernel

private theorem box29512_14_gram3_run : box29512_14_gram2_left.bind (run row29512Orientation.signs 1 0x9084) = box29512_14_gram3_run0 :=
  box29512_14_gram3_run0_eq

def box29512_14_gram3 : Tree 12 := .close 1 0x9084
private theorem box29512_14_gram3_checked : box29512_14_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram3_run (by decide +kernel)

private def box29512_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram2_right.bind (run row29512Orientation.signs 1 0x81a4))).map Grid.toRows)
private def box29512_14_gram4_run0 : Option (Grid 12) := box29512_14_gram4_run0Rows.map Grid.ofRows
private theorem box29512_14_gram4_run0_eq : (box29512_14_gram2_right.bind (run row29512Orientation.signs 1 0x81a4)) = box29512_14_gram4_run0 := by decide +kernel

private theorem box29512_14_gram4_run : box29512_14_gram2_right.bind (run row29512Orientation.signs 1 0x81a4) = box29512_14_gram4_run0 :=
  box29512_14_gram4_run0_eq

private def box29512_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram4_run0 0 0 0 8 (76870494558632) false).map Grid.toRows)
private def box29512_14_gram4_left : Option (Grid 12) := box29512_14_gram4_leftRows.map Grid.ofRows
private theorem box29512_14_gram4_left_eq : splitChild? row29512Orientation.signs box29512_14_gram4_run0 0 0 0 8 (76870494558632) false = box29512_14_gram4_left := by decide +kernel

private def box29512_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram4_run0 0 0 0 8 (76870494558632) true).map Grid.toRows)
private def box29512_14_gram4_right : Option (Grid 12) := box29512_14_gram4_rightRows.map Grid.ofRows
private theorem box29512_14_gram4_right_eq : splitChild? row29512Orientation.signs box29512_14_gram4_run0 0 0 0 8 (76870494558632) true = box29512_14_gram4_right := by decide +kernel

private def box29512_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720))).map Grid.toRows)
private def box29512_14_gram5_run0 : Option (Grid 12) := box29512_14_gram5_run0Rows.map Grid.ofRows
private theorem box29512_14_gram5_run0_eq : (box29512_14_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720)) = box29512_14_gram5_run0 := by decide +kernel

private theorem box29512_14_gram5_run : box29512_14_gram4_left.bind (run row29512Orientation.signs 3 0x847087408720) = box29512_14_gram5_run0 :=
  box29512_14_gram5_run0_eq

def box29512_14_gram5 : Tree 12 := .close 3 0x847087408720
private theorem box29512_14_gram5_checked : box29512_14_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram5_run (by decide +kernel)

private def box29512_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram4_right.bind (run row29512Orientation.signs 4 0xa784879181408130))).map Grid.toRows)
private def box29512_14_gram6_run0 : Option (Grid 12) := box29512_14_gram6_run0Rows.map Grid.ofRows
private theorem box29512_14_gram6_run0_eq : (box29512_14_gram4_right.bind (run row29512Orientation.signs 4 0xa784879181408130)) = box29512_14_gram6_run0 := by decide +kernel

private theorem box29512_14_gram6_run : box29512_14_gram4_right.bind (run row29512Orientation.signs 4 0xa784879181408130) = box29512_14_gram6_run0 :=
  box29512_14_gram6_run0_eq

private def box29512_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram6_run0 0 0 4 8 (-141622774436083) false).map Grid.toRows)
private def box29512_14_gram6_left : Option (Grid 12) := box29512_14_gram6_leftRows.map Grid.ofRows
private theorem box29512_14_gram6_left_eq : splitChild? row29512Orientation.signs box29512_14_gram6_run0 0 0 4 8 (-141622774436083) false = box29512_14_gram6_left := by decide +kernel

private def box29512_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram6_run0 0 0 4 8 (-141622774436083) true).map Grid.toRows)
private def box29512_14_gram6_right : Option (Grid 12) := box29512_14_gram6_rightRows.map Grid.ofRows
private theorem box29512_14_gram6_right_eq : splitChild? row29512Orientation.signs box29512_14_gram6_run0 0 0 4 8 (-141622774436083) true = box29512_14_gram6_right := by decide +kernel

private def box29512_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram6_left.bind (run row29512Orientation.signs 4 0x70a4a784a0848740))).map Grid.toRows)
private def box29512_14_gram7_run0 : Option (Grid 12) := box29512_14_gram7_run0Rows.map Grid.ofRows
private theorem box29512_14_gram7_run0_eq : (box29512_14_gram6_left.bind (run row29512Orientation.signs 4 0x70a4a784a0848740)) = box29512_14_gram7_run0 := by decide +kernel

private theorem box29512_14_gram7_run : box29512_14_gram6_left.bind (run row29512Orientation.signs 4 0x70a4a784a0848740) = box29512_14_gram7_run0 :=
  box29512_14_gram7_run0_eq

def box29512_14_gram7 : Tree 12 := .close 4 0x70a4a784a0848740
private theorem box29512_14_gram7_checked : box29512_14_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram7_run (by decide +kernel)

private def box29512_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram6_right.bind (run row29512Orientation.signs 5 0xa8748721a78087408140))).map Grid.toRows)
private def box29512_14_gram8_run0 : Option (Grid 12) := box29512_14_gram8_run0Rows.map Grid.ofRows
private theorem box29512_14_gram8_run0_eq : (box29512_14_gram6_right.bind (run row29512Orientation.signs 5 0xa8748721a78087408140)) = box29512_14_gram8_run0 := by decide +kernel

private theorem box29512_14_gram8_run : box29512_14_gram6_right.bind (run row29512Orientation.signs 5 0xa8748721a78087408140) = box29512_14_gram8_run0 :=
  box29512_14_gram8_run0_eq

def box29512_14_gram8 : Tree 12 := .close 5 0xa8748721a78087408140
private theorem box29512_14_gram8_checked : box29512_14_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram8_run (by decide +kernel)

def box29512_14_gram6 : Tree 12 := .split 4 0xa784879181408130 4 8 (-141622774436083) box29512_14_gram7 box29512_14_gram8
private theorem box29512_14_gram6_checked : box29512_14_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram6_run box29512_14_gram6_left_eq box29512_14_gram6_right_eq box29512_14_gram7_checked box29512_14_gram8_checked

def box29512_14_gram4 : Tree 12 := .split 1 0x81a4 0 8 (76870494558632) box29512_14_gram5 box29512_14_gram6
private theorem box29512_14_gram4_checked : box29512_14_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram4_run box29512_14_gram4_left_eq box29512_14_gram4_right_eq box29512_14_gram5_checked box29512_14_gram6_checked

def box29512_14_gram2 : Tree 12 := .split 1 0x8340 4 8 (-164191656871557) box29512_14_gram3 box29512_14_gram4
theorem box29512_14_gram2_checked : box29512_14_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram2_run box29512_14_gram2_left_eq box29512_14_gram2_right_eq box29512_14_gram3_checked box29512_14_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
