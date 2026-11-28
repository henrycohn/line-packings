module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box19916_4_start : Option (Grid 12) := box19916_4_startRows.map Grid.ofRows
private theorem box19916_4_start_eq : (some (angleStart row19916Pattern row19916Cuts (205265626766245, 205635062673177))) = box19916_4_start := by decide +kernel

private def box19916_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_4_start.bind (run row19916Orientation.signs 13 0x6152653221303210215321303210b17575632153326021303210))).map Grid.toRows)
private def box19916_4_gram0_run0 : Option (Grid 12) := box19916_4_gram0_run0Rows.map Grid.ofRows
private theorem box19916_4_gram0_run0_eq : (box19916_4_start.bind (run row19916Orientation.signs 13 0x6152653221303210215321303210b17575632153326021303210)) = box19916_4_gram0_run0 := by decide +kernel

private theorem box19916_4_gram0_run : box19916_4_start.bind (run row19916Orientation.signs 13 0x6152653221303210215321303210b17575632153326021303210) = box19916_4_gram0_run0 :=
  box19916_4_gram0_run0_eq

private def box19916_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_4_gram0_run0 0 0 1 9 (112849115380237) false).map Grid.toRows)
private def box19916_4_gram0_left : Option (Grid 12) := box19916_4_gram0_leftRows.map Grid.ofRows
private theorem box19916_4_gram0_left_eq : splitChild? row19916Orientation.signs box19916_4_gram0_run0 0 0 1 9 (112849115380237) false = box19916_4_gram0_left := by decide +kernel

private def box19916_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_4_gram0_run0 0 0 1 9 (112849115380237) true).map Grid.toRows)
private def box19916_4_gram0_right : Option (Grid 12) := box19916_4_gram0_rightRows.map Grid.ofRows
private theorem box19916_4_gram0_right_eq : splitChild? row19916Orientation.signs box19916_4_gram0_run0 0 0 1 9 (112849115380237) true = box19916_4_gram0_right := by decide +kernel

private def box19916_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_4_gram0_left.bind (run row19916Orientation.signs 6 0xb192913292b1b29193213210))).map Grid.toRows)
private def box19916_4_gram1_run0 : Option (Grid 12) := box19916_4_gram1_run0Rows.map Grid.ofRows
private theorem box19916_4_gram1_run0_eq : (box19916_4_gram0_left.bind (run row19916Orientation.signs 6 0xb192913292b1b29193213210)) = box19916_4_gram1_run0 := by decide +kernel

private theorem box19916_4_gram1_run : box19916_4_gram0_left.bind (run row19916Orientation.signs 6 0xb192913292b1b29193213210) = box19916_4_gram1_run0 :=
  box19916_4_gram1_run0_eq

def box19916_4_gram1 : Tree 12 := .close 6 0xb192913292b1b29193213210
private theorem box19916_4_gram1_checked : box19916_4_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_4_gram1_run (by decide +kernel)

private def box19916_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_4_gram0_right.bind (run row19916Orientation.signs 14 0xb2658163653261322130321021535021213032102153603221303210))).map Grid.toRows)
private def box19916_4_gram2_run0 : Option (Grid 12) := box19916_4_gram2_run0Rows.map Grid.ofRows
private theorem box19916_4_gram2_run0_eq : (box19916_4_gram0_right.bind (run row19916Orientation.signs 14 0xb2658163653261322130321021535021213032102153603221303210)) = box19916_4_gram2_run0 := by decide +kernel

private theorem box19916_4_gram2_run : box19916_4_gram0_right.bind (run row19916Orientation.signs 14 0xb2658163653261322130321021535021213032102153603221303210) = box19916_4_gram2_run0 :=
  box19916_4_gram2_run0_eq

private def box19916_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_4_gram2_run0 0 0 1 8 (126445186573292) false).map Grid.toRows)
private def box19916_4_gram2_left : Option (Grid 12) := box19916_4_gram2_leftRows.map Grid.ofRows
private theorem box19916_4_gram2_left_eq : splitChild? row19916Orientation.signs box19916_4_gram2_run0 0 0 1 8 (126445186573292) false = box19916_4_gram2_left := by decide +kernel

private def box19916_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_4_gram2_run0 0 0 1 8 (126445186573292) true).map Grid.toRows)
private def box19916_4_gram2_right : Option (Grid 12) := box19916_4_gram2_rightRows.map Grid.ofRows
private theorem box19916_4_gram2_right_eq : splitChild? row19916Orientation.signs box19916_4_gram2_run0 0 0 1 8 (126445186573292) true = box19916_4_gram2_right := by decide +kernel

private theorem box19916_4_gram3_run : box19916_4_gram2_left.bind (run row19916Orientation.signs 0 0x0) = box19916_4_gram2_left :=
  run_from_zero row19916Orientation.signs 0 box19916_4_gram2_left

private def box19916_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_4_gram2_left 0 0 1 8 (86850248523349) false).map Grid.toRows)
private def box19916_4_gram3_left : Option (Grid 12) := box19916_4_gram3_leftRows.map Grid.ofRows
private theorem box19916_4_gram3_left_eq : splitChild? row19916Orientation.signs box19916_4_gram2_left 0 0 1 8 (86850248523349) false = box19916_4_gram3_left := by decide +kernel

private def box19916_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_4_gram2_left 0 0 1 8 (86850248523349) true).map Grid.toRows)
private def box19916_4_gram3_right : Option (Grid 12) := box19916_4_gram3_rightRows.map Grid.ofRows
private theorem box19916_4_gram3_right_eq : splitChild? row19916Orientation.signs box19916_4_gram2_left 0 0 1 8 (86850248523349) true = box19916_4_gram3_right := by decide +kernel

private def box19916_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_4_gram3_left.bind (run row19916Orientation.signs 8 0x92319321213032102163938191866183))).map Grid.toRows)
private def box19916_4_gram4_run0 : Option (Grid 12) := box19916_4_gram4_run0Rows.map Grid.ofRows
private theorem box19916_4_gram4_run0_eq : (box19916_4_gram3_left.bind (run row19916Orientation.signs 8 0x92319321213032102163938191866183)) = box19916_4_gram4_run0 := by decide +kernel

private theorem box19916_4_gram4_run : box19916_4_gram3_left.bind (run row19916Orientation.signs 8 0x92319321213032102163938191866183) = box19916_4_gram4_run0 :=
  box19916_4_gram4_run0_eq

def box19916_4_gram4 : Tree 12 := .close 8 0x92319321213032102163938191866183
private theorem box19916_4_gram4_checked : box19916_4_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box19916_4_gram4_run (by decide +kernel)

private def box19916_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_4_gram3_right.bind (run row19916Orientation.signs 6 0x216021303210216360316198))).map Grid.toRows)
private def box19916_4_gram5_run0 : Option (Grid 12) := box19916_4_gram5_run0Rows.map Grid.ofRows
private theorem box19916_4_gram5_run0_eq : (box19916_4_gram3_right.bind (run row19916Orientation.signs 6 0x216021303210216360316198)) = box19916_4_gram5_run0 := by decide +kernel

private theorem box19916_4_gram5_run : box19916_4_gram3_right.bind (run row19916Orientation.signs 6 0x216021303210216360316198) = box19916_4_gram5_run0 :=
  box19916_4_gram5_run0_eq

def box19916_4_gram5 : Tree 12 := .close 6 0x216021303210216360316198
private theorem box19916_4_gram5_checked : box19916_4_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box19916_4_gram5_run (by decide +kernel)

def box19916_4_gram3 : Tree 12 := .split 0 0x0 1 8 (86850248523349) box19916_4_gram4 box19916_4_gram5
private theorem box19916_4_gram3_checked : box19916_4_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box19916_4_gram3_run box19916_4_gram3_left_eq box19916_4_gram3_right_eq box19916_4_gram4_checked box19916_4_gram5_checked

private def box19916_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_4_gram2_right.bind (run row19916Orientation.signs 2 0x95868531))).map Grid.toRows)
private def box19916_4_gram6_run0 : Option (Grid 12) := box19916_4_gram6_run0Rows.map Grid.ofRows
private theorem box19916_4_gram6_run0_eq : (box19916_4_gram2_right.bind (run row19916Orientation.signs 2 0x95868531)) = box19916_4_gram6_run0 := by decide +kernel

private theorem box19916_4_gram6_run : box19916_4_gram2_right.bind (run row19916Orientation.signs 2 0x95868531) = box19916_4_gram6_run0 :=
  box19916_4_gram6_run0_eq

private def box19916_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_4_gram6_run0 0 0 1 9 (159242089026707) false).map Grid.toRows)
private def box19916_4_gram6_left : Option (Grid 12) := box19916_4_gram6_leftRows.map Grid.ofRows
private theorem box19916_4_gram6_left_eq : splitChild? row19916Orientation.signs box19916_4_gram6_run0 0 0 1 9 (159242089026707) false = box19916_4_gram6_left := by decide +kernel

private def box19916_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_4_gram6_run0 0 0 1 9 (159242089026707) true).map Grid.toRows)
private def box19916_4_gram6_right : Option (Grid 12) := box19916_4_gram6_rightRows.map Grid.ofRows
private theorem box19916_4_gram6_right_eq : splitChild? row19916Orientation.signs box19916_4_gram6_run0 0 0 1 9 (159242089026707) true = box19916_4_gram6_right := by decide +kernel

private def box19916_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_4_gram6_left.bind (run row19916Orientation.signs 3 0x10b8b192b291))).map Grid.toRows)
private def box19916_4_gram7_run0 : Option (Grid 12) := box19916_4_gram7_run0Rows.map Grid.ofRows
private theorem box19916_4_gram7_run0_eq : (box19916_4_gram6_left.bind (run row19916Orientation.signs 3 0x10b8b192b291)) = box19916_4_gram7_run0 := by decide +kernel

private theorem box19916_4_gram7_run : box19916_4_gram6_left.bind (run row19916Orientation.signs 3 0x10b8b192b291) = box19916_4_gram7_run0 :=
  box19916_4_gram7_run0_eq

def box19916_4_gram7 : Tree 12 := .close 3 0x10b8b192b291
private theorem box19916_4_gram7_checked : box19916_4_gram7.checkToFrom row19916Orientation.signs (fun _ => false) box19916_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box19916_4_gram7_run (by decide +kernel)

private def box19916_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_4_gram6_right.bind (run row19916Orientation.signs 29 0x98319321215093109183815350929352905295419031859691835463935243919541649884969365546364539541543164988496645343919341))).map Grid.toRows)
private def box19916_4_gram8_run0 : Option (Grid 12) := box19916_4_gram8_run0Rows.map Grid.ofRows
private theorem box19916_4_gram8_run0_eq : (box19916_4_gram6_right.bind (run row19916Orientation.signs 29 0x98319321215093109183815350929352905295419031859691835463935243919541649884969365546364539541543164988496645343919341)) = box19916_4_gram8_run0 := by decide +kernel

private theorem box19916_4_gram8_run : box19916_4_gram6_right.bind (run row19916Orientation.signs 29 0x98319321215093109183815350929352905295419031859691835463935243919541649884969365546364539541543164988496645343919341) = box19916_4_gram8_run0 :=
  box19916_4_gram8_run0_eq

def box19916_4_gram8 : Tree 12 := .close 29 0x98319321215093109183815350929352905295419031859691835463935243919541649884969365546364539541543164988496645343919341
private theorem box19916_4_gram8_checked : box19916_4_gram8.checkToFrom row19916Orientation.signs (fun _ => false) box19916_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box19916_4_gram8_run (by decide +kernel)

def box19916_4_gram6 : Tree 12 := .split 2 0x95868531 1 9 (159242089026707) box19916_4_gram7 box19916_4_gram8
private theorem box19916_4_gram6_checked : box19916_4_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_4_gram6_run box19916_4_gram6_left_eq box19916_4_gram6_right_eq box19916_4_gram7_checked box19916_4_gram8_checked

def box19916_4_gram2 : Tree 12 := .split 14 0xb2658163653261322130321021535021213032102153603221303210 1 8 (126445186573292) box19916_4_gram3 box19916_4_gram6
private theorem box19916_4_gram2_checked : box19916_4_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_4_gram2_run box19916_4_gram2_left_eq box19916_4_gram2_right_eq box19916_4_gram3_checked box19916_4_gram6_checked

def box19916_4_gram0 : Tree 12 := .split 13 0x6152653221303210215321303210b17575632153326021303210 1 9 (112849115380237) box19916_4_gram1 box19916_4_gram2
private theorem box19916_4_gram0_checked : box19916_4_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_4_start = true :=
  Tree.checkToFrom_split_eq box19916_4_gram0_run box19916_4_gram0_left_eq box19916_4_gram0_right_eq box19916_4_gram1_checked box19916_4_gram2_checked

def box19916_4 : CoherenceTree 12 := .box box19916_4_gram0

theorem box19916_4_checked : box19916_4.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box19916_4_gram0)
    box19916_4_start_eq box19916_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
