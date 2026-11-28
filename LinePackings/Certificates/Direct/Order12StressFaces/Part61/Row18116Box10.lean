module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18116_10_start : Option (Grid 12) := box18116_10_startRows.map Grid.ofRows
private theorem box18116_10_start_eq : (some (angleStart row18116Pattern row18116Cuts (207482242207841, 207851678114774))) = box18116_10_start := by decide +kernel

private def box18116_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_start.bind (run row18116Orientation.signs 26 0x2153213032102153213032102153423121303210215321303210215354a14230213032106497a394215390437481804172302130))).map Grid.toRows)
private def box18116_10_gram0_run0 : Option (Grid 12) := box18116_10_gram0_run0Rows.map Grid.ofRows
private theorem box18116_10_gram0_run0_eq : (box18116_10_start.bind (run row18116Orientation.signs 26 0x2153213032102153213032102153423121303210215321303210215354a14230213032106497a394215390437481804172302130)) = box18116_10_gram0_run0 := by decide +kernel

private theorem box18116_10_gram0_run : box18116_10_start.bind (run row18116Orientation.signs 26 0x2153213032102153213032102153423121303210215321303210215354a14230213032106497a394215390437481804172302130) = box18116_10_gram0_run0 :=
  box18116_10_gram0_run0_eq

private def box18116_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram0_run0 0 0 4 6 (-126746536451952) false).map Grid.toRows)
private def box18116_10_gram0_left : Option (Grid 12) := box18116_10_gram0_leftRows.map Grid.ofRows
private theorem box18116_10_gram0_left_eq : splitChild? row18116Orientation.signs box18116_10_gram0_run0 0 0 4 6 (-126746536451952) false = box18116_10_gram0_left := by decide +kernel

private def box18116_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram0_run0 0 0 4 6 (-126746536451952) true).map Grid.toRows)
private def box18116_10_gram0_right : Option (Grid 12) := box18116_10_gram0_rightRows.map Grid.ofRows
private theorem box18116_10_gram0_right_eq : splitChild? row18116Orientation.signs box18116_10_gram0_run0 0 0 4 6 (-126746536451952) true = box18116_10_gram0_right := by decide +kernel

private def box18116_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram0_left.bind (run row18116Orientation.signs 20 0x60525021213042103210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18116_10_gram1_run0 : Option (Grid 12) := box18116_10_gram1_run0Rows.map Grid.ofRows
private theorem box18116_10_gram1_run0_eq : (box18116_10_gram0_left.bind (run row18116Orientation.signs 20 0x60525021213042103210215321303210215321303210215321303210215321303210215321303210)) = box18116_10_gram1_run0 := by decide +kernel

private theorem box18116_10_gram1_run : box18116_10_gram0_left.bind (run row18116Orientation.signs 20 0x60525021213042103210215321303210215321303210215321303210215321303210215321303210) = box18116_10_gram1_run0 :=
  box18116_10_gram1_run0_eq

private def box18116_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram1_run0 0 0 0 6 (104871649837977) false).map Grid.toRows)
private def box18116_10_gram1_left : Option (Grid 12) := box18116_10_gram1_leftRows.map Grid.ofRows
private theorem box18116_10_gram1_left_eq : splitChild? row18116Orientation.signs box18116_10_gram1_run0 0 0 0 6 (104871649837977) false = box18116_10_gram1_left := by decide +kernel

private def box18116_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram1_run0 0 0 0 6 (104871649837977) true).map Grid.toRows)
private def box18116_10_gram1_right : Option (Grid 12) := box18116_10_gram1_rightRows.map Grid.ofRows
private theorem box18116_10_gram1_right_eq : splitChild? row18116Orientation.signs box18116_10_gram1_run0 0 0 0 6 (104871649837977) true = box18116_10_gram1_right := by decide +kernel

private theorem box18116_10_gram2_run : box18116_10_gram1_left.bind (run row18116Orientation.signs 0 0x0) = box18116_10_gram1_left :=
  run_from_zero row18116Orientation.signs 0 box18116_10_gram1_left

private def box18116_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram1_left 0 0 4 6 (-167299107283363) false).map Grid.toRows)
private def box18116_10_gram2_left : Option (Grid 12) := box18116_10_gram2_leftRows.map Grid.ofRows
private theorem box18116_10_gram2_left_eq : splitChild? row18116Orientation.signs box18116_10_gram1_left 0 0 4 6 (-167299107283363) false = box18116_10_gram2_left := by decide +kernel

private def box18116_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram1_left 0 0 4 6 (-167299107283363) true).map Grid.toRows)
private def box18116_10_gram2_right : Option (Grid 12) := box18116_10_gram2_rightRows.map Grid.ofRows
private theorem box18116_10_gram2_right_eq : splitChild? row18116Orientation.signs box18116_10_gram1_left 0 0 4 6 (-167299107283363) true = box18116_10_gram2_right := by decide +kernel

private def box18116_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram2_left.bind (run row18116Orientation.signs 3 0x638483949864))).map Grid.toRows)
private def box18116_10_gram3_run0 : Option (Grid 12) := box18116_10_gram3_run0Rows.map Grid.ofRows
private theorem box18116_10_gram3_run0_eq : (box18116_10_gram2_left.bind (run row18116Orientation.signs 3 0x638483949864)) = box18116_10_gram3_run0 := by decide +kernel

private theorem box18116_10_gram3_run : box18116_10_gram2_left.bind (run row18116Orientation.signs 3 0x638483949864) = box18116_10_gram3_run0 :=
  box18116_10_gram3_run0_eq

private def box18116_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram3_run0 0 0 0 6 (64638684351113) false).map Grid.toRows)
private def box18116_10_gram3_left : Option (Grid 12) := box18116_10_gram3_leftRows.map Grid.ofRows
private theorem box18116_10_gram3_left_eq : splitChild? row18116Orientation.signs box18116_10_gram3_run0 0 0 0 6 (64638684351113) false = box18116_10_gram3_left := by decide +kernel

private def box18116_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram3_run0 0 0 0 6 (64638684351113) true).map Grid.toRows)
private def box18116_10_gram3_right : Option (Grid 12) := box18116_10_gram3_rightRows.map Grid.ofRows
private theorem box18116_10_gram3_right_eq : splitChild? row18116Orientation.signs box18116_10_gram3_run0 0 0 0 6 (64638684351113) true = box18116_10_gram3_right := by decide +kernel

private def box18116_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram3_left.bind (run row18116Orientation.signs 2 0x60949063))).map Grid.toRows)
private def box18116_10_gram4_run0 : Option (Grid 12) := box18116_10_gram4_run0Rows.map Grid.ofRows
private theorem box18116_10_gram4_run0_eq : (box18116_10_gram3_left.bind (run row18116Orientation.signs 2 0x60949063)) = box18116_10_gram4_run0 := by decide +kernel

private theorem box18116_10_gram4_run : box18116_10_gram3_left.bind (run row18116Orientation.signs 2 0x60949063) = box18116_10_gram4_run0 :=
  box18116_10_gram4_run0_eq

def box18116_10_gram4 : Tree 12 := .close 2 0x60949063
private theorem box18116_10_gram4_checked : box18116_10_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box18116_10_gram4_run (by decide +kernel)

private theorem box18116_10_gram5_run : box18116_10_gram3_right.bind (run row18116Orientation.signs 0 0x0) = box18116_10_gram3_right :=
  run_from_zero row18116Orientation.signs 0 box18116_10_gram3_right

private def box18116_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram3_right 0 0 4 6 (-187575392699069) false).map Grid.toRows)
private def box18116_10_gram5_left : Option (Grid 12) := box18116_10_gram5_leftRows.map Grid.ofRows
private theorem box18116_10_gram5_left_eq : splitChild? row18116Orientation.signs box18116_10_gram3_right 0 0 4 6 (-187575392699069) false = box18116_10_gram5_left := by decide +kernel

private def box18116_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram3_right 0 0 4 6 (-187575392699069) true).map Grid.toRows)
private def box18116_10_gram5_right : Option (Grid 12) := box18116_10_gram5_rightRows.map Grid.ofRows
private theorem box18116_10_gram5_right_eq : splitChild? row18116Orientation.signs box18116_10_gram3_right 0 0 4 6 (-187575392699069) true = box18116_10_gram5_right := by decide +kernel

private def box18116_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064))).map Grid.toRows)
private def box18116_10_gram6_run0 : Option (Grid 12) := box18116_10_gram6_run0Rows.map Grid.ofRows
private theorem box18116_10_gram6_run0_eq : (box18116_10_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064)) = box18116_10_gram6_run0 := by decide +kernel

private theorem box18116_10_gram6_run : box18116_10_gram5_left.bind (run row18116Orientation.signs 5 0x60949084986490648064) = box18116_10_gram6_run0 :=
  box18116_10_gram6_run0_eq

def box18116_10_gram6 : Tree 12 := .close 5 0x60949084986490648064
private theorem box18116_10_gram6_checked : box18116_10_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_10_gram6_run (by decide +kernel)

private def box18116_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064))).map Grid.toRows)
private def box18116_10_gram7_run0 : Option (Grid 12) := box18116_10_gram7_run0Rows.map Grid.ofRows
private theorem box18116_10_gram7_run0_eq : (box18116_10_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064)) = box18116_10_gram7_run0 := by decide +kernel

private theorem box18116_10_gram7_run : box18116_10_gram5_right.bind (run row18116Orientation.signs 4 0x9084986490648064) = box18116_10_gram7_run0 :=
  box18116_10_gram7_run0_eq

def box18116_10_gram7 : Tree 12 := .close 4 0x9084986490648064
private theorem box18116_10_gram7_checked : box18116_10_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box18116_10_gram7_run (by decide +kernel)

def box18116_10_gram5 : Tree 12 := .split 0 0x0 4 6 (-187575392699069) box18116_10_gram6 box18116_10_gram7
private theorem box18116_10_gram5_checked : box18116_10_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box18116_10_gram5_run box18116_10_gram5_left_eq box18116_10_gram5_right_eq box18116_10_gram6_checked box18116_10_gram7_checked

def box18116_10_gram3 : Tree 12 := .split 3 0x638483949864 0 6 (64638684351113) box18116_10_gram4 box18116_10_gram5
private theorem box18116_10_gram3_checked : box18116_10_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box18116_10_gram3_run box18116_10_gram3_left_eq box18116_10_gram3_right_eq box18116_10_gram4_checked box18116_10_gram5_checked

private def box18116_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064))).map Grid.toRows)
private def box18116_10_gram8_run0 : Option (Grid 12) := box18116_10_gram8_run0Rows.map Grid.ofRows
private theorem box18116_10_gram8_run0_eq : (box18116_10_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064)) = box18116_10_gram8_run0 := by decide +kernel

private theorem box18116_10_gram8_run : box18116_10_gram2_right.bind (run row18116Orientation.signs 4 0x8096986490648064) = box18116_10_gram8_run0 :=
  box18116_10_gram8_run0_eq

def box18116_10_gram8 : Tree 12 := .close 4 0x8096986490648064
private theorem box18116_10_gram8_checked : box18116_10_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box18116_10_gram8_run (by decide +kernel)

def box18116_10_gram2 : Tree 12 := .split 0 0x0 4 6 (-167299107283363) box18116_10_gram3 box18116_10_gram8
private theorem box18116_10_gram2_checked : box18116_10_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_10_gram2_run box18116_10_gram2_left_eq box18116_10_gram2_right_eq box18116_10_gram3_checked box18116_10_gram8_checked

private def box18116_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram1_right.bind (run row18116Orientation.signs 1 0x6320))).map Grid.toRows)
private def box18116_10_gram9_run0 : Option (Grid 12) := box18116_10_gram9_run0Rows.map Grid.ofRows
private theorem box18116_10_gram9_run0_eq : (box18116_10_gram1_right.bind (run row18116Orientation.signs 1 0x6320)) = box18116_10_gram9_run0 := by decide +kernel

private theorem box18116_10_gram9_run : box18116_10_gram1_right.bind (run row18116Orientation.signs 1 0x6320) = box18116_10_gram9_run0 :=
  box18116_10_gram9_run0_eq

private def box18116_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram9_run0 0 0 4 6 (-167299107283363) false).map Grid.toRows)
private def box18116_10_gram9_left : Option (Grid 12) := box18116_10_gram9_leftRows.map Grid.ofRows
private theorem box18116_10_gram9_left_eq : splitChild? row18116Orientation.signs box18116_10_gram9_run0 0 0 4 6 (-167299107283363) false = box18116_10_gram9_left := by decide +kernel

private def box18116_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram9_run0 0 0 4 6 (-167299107283363) true).map Grid.toRows)
private def box18116_10_gram9_right : Option (Grid 12) := box18116_10_gram9_rightRows.map Grid.ofRows
private theorem box18116_10_gram9_right_eq : splitChild? row18116Orientation.signs box18116_10_gram9_run0 0 0 4 6 (-167299107283363) true = box18116_10_gram9_right := by decide +kernel

private theorem box18116_10_gram10_run : box18116_10_gram9_left.bind (run row18116Orientation.signs 0 0x0) = box18116_10_gram9_left :=
  run_from_zero row18116Orientation.signs 0 box18116_10_gram9_left

private def box18116_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram9_left 0 0 0 6 (144924670096815) false).map Grid.toRows)
private def box18116_10_gram10_left : Option (Grid 12) := box18116_10_gram10_leftRows.map Grid.ofRows
private theorem box18116_10_gram10_left_eq : splitChild? row18116Orientation.signs box18116_10_gram9_left 0 0 0 6 (144924670096815) false = box18116_10_gram10_left := by decide +kernel

private def box18116_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram9_left 0 0 0 6 (144924670096815) true).map Grid.toRows)
private def box18116_10_gram10_right : Option (Grid 12) := box18116_10_gram10_rightRows.map Grid.ofRows
private theorem box18116_10_gram10_right_eq : splitChild? row18116Orientation.signs box18116_10_gram9_left 0 0 0 6 (144924670096815) true = box18116_10_gram10_right := by decide +kernel

private def box18116_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram10_left.bind (run row18116Orientation.signs 7 0x9132429682769263726363406120))).map Grid.toRows)
private def box18116_10_gram11_run0 : Option (Grid 12) := box18116_10_gram11_run0Rows.map Grid.ofRows
private theorem box18116_10_gram11_run0_eq : (box18116_10_gram10_left.bind (run row18116Orientation.signs 7 0x9132429682769263726363406120)) = box18116_10_gram11_run0 := by decide +kernel

private theorem box18116_10_gram11_run : box18116_10_gram10_left.bind (run row18116Orientation.signs 7 0x9132429682769263726363406120) = box18116_10_gram11_run0 :=
  box18116_10_gram11_run0_eq

private def box18116_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram11_run0 0 0 4 6 (-187575392699069) false).map Grid.toRows)
private def box18116_10_gram11_left : Option (Grid 12) := box18116_10_gram11_leftRows.map Grid.ofRows
private theorem box18116_10_gram11_left_eq : splitChild? row18116Orientation.signs box18116_10_gram11_run0 0 0 4 6 (-187575392699069) false = box18116_10_gram11_left := by decide +kernel

private def box18116_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram11_run0 0 0 4 6 (-187575392699069) true).map Grid.toRows)
private def box18116_10_gram11_right : Option (Grid 12) := box18116_10_gram11_rightRows.map Grid.ofRows
private theorem box18116_10_gram11_right_eq : splitChild? row18116Orientation.signs box18116_10_gram11_run0 0 0 4 6 (-187575392699069) true = box18116_10_gram11_right := by decide +kernel

private def box18116_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram11_left.bind (run row18116Orientation.signs 13 0x2140213032104286824321433240831042868062827182969864))).map Grid.toRows)
private def box18116_10_gram12_run0 : Option (Grid 12) := box18116_10_gram12_run0Rows.map Grid.ofRows
private theorem box18116_10_gram12_run0_eq : (box18116_10_gram11_left.bind (run row18116Orientation.signs 13 0x2140213032104286824321433240831042868062827182969864)) = box18116_10_gram12_run0 := by decide +kernel

private theorem box18116_10_gram12_run : box18116_10_gram11_left.bind (run row18116Orientation.signs 13 0x2140213032104286824321433240831042868062827182969864) = box18116_10_gram12_run0 :=
  box18116_10_gram12_run0_eq

def box18116_10_gram12 : Tree 12 := .close 13 0x2140213032104286824321433240831042868062827182969864
private theorem box18116_10_gram12_checked : box18116_10_gram12.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box18116_10_gram12_run (by decide +kernel)

private def box18116_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram11_right.bind (run row18116Orientation.signs 6 0x214042862186829461949864))).map Grid.toRows)
private def box18116_10_gram13_run0 : Option (Grid 12) := box18116_10_gram13_run0Rows.map Grid.ofRows
private theorem box18116_10_gram13_run0_eq : (box18116_10_gram11_right.bind (run row18116Orientation.signs 6 0x214042862186829461949864)) = box18116_10_gram13_run0 := by decide +kernel

private theorem box18116_10_gram13_run : box18116_10_gram11_right.bind (run row18116Orientation.signs 6 0x214042862186829461949864) = box18116_10_gram13_run0 :=
  box18116_10_gram13_run0_eq

def box18116_10_gram13 : Tree 12 := .close 6 0x214042862186829461949864
private theorem box18116_10_gram13_checked : box18116_10_gram13.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box18116_10_gram13_run (by decide +kernel)

def box18116_10_gram11 : Tree 12 := .split 7 0x9132429682769263726363406120 4 6 (-187575392699069) box18116_10_gram12 box18116_10_gram13
private theorem box18116_10_gram11_checked : box18116_10_gram11.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box18116_10_gram11_run box18116_10_gram11_left_eq box18116_10_gram11_right_eq box18116_10_gram12_checked box18116_10_gram13_checked

private def box18116_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram10_right.bind (run row18116Orientation.signs 26 0xa05454a3a473a453a043a352a052324054105310a3b7b3974286b3768276a265a7b4b69397637463726364535062653263406320))).map Grid.toRows)
private def box18116_10_gram14_run0 : Option (Grid 12) := box18116_10_gram14_run0Rows.map Grid.ofRows
private theorem box18116_10_gram14_run0_eq : (box18116_10_gram10_right.bind (run row18116Orientation.signs 26 0xa05454a3a473a453a043a352a052324054105310a3b7b3974286b3768276a265a7b4b69397637463726364535062653263406320)) = box18116_10_gram14_run0 := by decide +kernel

private theorem box18116_10_gram14_run : box18116_10_gram10_right.bind (run row18116Orientation.signs 26 0xa05454a3a473a453a043a352a052324054105310a3b7b3974286b3768276a265a7b4b69397637463726364535062653263406320) = box18116_10_gram14_run0 :=
  box18116_10_gram14_run0_eq

def box18116_10_gram14 : Tree 12 := .close 26 0xa05454a3a473a453a043a352a052324054105310a3b7b3974286b3768276a265a7b4b69397637463726364535062653263406320
private theorem box18116_10_gram14_checked : box18116_10_gram14.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box18116_10_gram14_run (by decide +kernel)

def box18116_10_gram10 : Tree 12 := .split 0 0x0 0 6 (144924670096815) box18116_10_gram11 box18116_10_gram14
private theorem box18116_10_gram10_checked : box18116_10_gram10.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box18116_10_gram10_run box18116_10_gram10_left_eq box18116_10_gram10_right_eq box18116_10_gram11_checked box18116_10_gram14_checked

private def box18116_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram9_right.bind (run row18116Orientation.signs 1 0x9864))).map Grid.toRows)
private def box18116_10_gram15_run0 : Option (Grid 12) := box18116_10_gram15_run0Rows.map Grid.ofRows
private theorem box18116_10_gram15_run0_eq : (box18116_10_gram9_right.bind (run row18116Orientation.signs 1 0x9864)) = box18116_10_gram15_run0 := by decide +kernel

private theorem box18116_10_gram15_run : box18116_10_gram9_right.bind (run row18116Orientation.signs 1 0x9864) = box18116_10_gram15_run0 :=
  box18116_10_gram15_run0_eq

private def box18116_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram15_run0 0 0 0 6 (145104615324841) false).map Grid.toRows)
private def box18116_10_gram15_left : Option (Grid 12) := box18116_10_gram15_leftRows.map Grid.ofRows
private theorem box18116_10_gram15_left_eq : splitChild? row18116Orientation.signs box18116_10_gram15_run0 0 0 0 6 (145104615324841) false = box18116_10_gram15_left := by decide +kernel

private def box18116_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram15_run0 0 0 0 6 (145104615324841) true).map Grid.toRows)
private def box18116_10_gram15_right : Option (Grid 12) := box18116_10_gram15_rightRows.map Grid.ofRows
private theorem box18116_10_gram15_right_eq : splitChild? row18116Orientation.signs box18116_10_gram15_run0 0 0 0 6 (145104615324841) true = box18116_10_gram15_right := by decide +kernel

private def box18116_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram15_left.bind (run row18116Orientation.signs 7 0x6420428682944296926342606340))).map Grid.toRows)
private def box18116_10_gram16_run0 : Option (Grid 12) := box18116_10_gram16_run0Rows.map Grid.ofRows
private theorem box18116_10_gram16_run0_eq : (box18116_10_gram15_left.bind (run row18116Orientation.signs 7 0x6420428682944296926342606340)) = box18116_10_gram16_run0 := by decide +kernel

private theorem box18116_10_gram16_run : box18116_10_gram15_left.bind (run row18116Orientation.signs 7 0x6420428682944296926342606340) = box18116_10_gram16_run0 :=
  box18116_10_gram16_run0_eq

def box18116_10_gram16 : Tree 12 := .close 7 0x6420428682944296926342606340
private theorem box18116_10_gram16_checked : box18116_10_gram16.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box18116_10_gram16_run (by decide +kernel)

private def box18116_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram15_right.bind (run row18116Orientation.signs 32 0xa18661a5a1656194a654a154a693a653a14391439362a352615265329132324054105310a3b7b39763974286b3768276a265a7b4b69397637463926372635062653263406320))).map Grid.toRows)
private def box18116_10_gram17_run0 : Option (Grid 12) := box18116_10_gram17_run0Rows.map Grid.ofRows
private theorem box18116_10_gram17_run0_eq : (box18116_10_gram15_right.bind (run row18116Orientation.signs 32 0xa18661a5a1656194a654a154a693a653a14391439362a352615265329132324054105310a3b7b39763974286b3768276a265a7b4b69397637463926372635062653263406320)) = box18116_10_gram17_run0 := by decide +kernel

private def box18116_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram17_run0.bind (run row18116Orientation.signs 3 0xa18661a5a165))).map Grid.toRows)
private def box18116_10_gram17_run32 : Option (Grid 12) := box18116_10_gram17_run32Rows.map Grid.ofRows
private theorem box18116_10_gram17_run32_eq : (box18116_10_gram17_run0.bind (run row18116Orientation.signs 3 0xa18661a5a165)) = box18116_10_gram17_run32 := by decide +kernel

private theorem box18116_10_gram17_run : box18116_10_gram15_right.bind (run row18116Orientation.signs 35 0xa18661a5a1656194a654a154a693a653a14391439362a352615265329132324054105310a3b7b39763974286b3768276a265a7b4b69397637463926372635062653263406320) = box18116_10_gram17_run32 :=
  run_from_eq row18116Orientation.signs 32 3 0xa18661a5a1656194a654a154a693a653a14391439362a352615265329132324054105310a3b7b39763974286b3768276a265a7b4b69397637463926372635062653263406320 box18116_10_gram17_run0_eq (box18116_10_gram17_run32_eq)

def box18116_10_gram17 : Tree 12 := .close 35 0xa18661a5a1656194a654a154a693a653a14391439362a352615265329132324054105310a3b7b39763974286b3768276a265a7b4b69397637463926372635062653263406320
private theorem box18116_10_gram17_checked : box18116_10_gram17.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box18116_10_gram17_run (by decide +kernel)

def box18116_10_gram15 : Tree 12 := .split 1 0x9864 0 6 (145104615324841) box18116_10_gram16 box18116_10_gram17
private theorem box18116_10_gram15_checked : box18116_10_gram15.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box18116_10_gram15_run box18116_10_gram15_left_eq box18116_10_gram15_right_eq box18116_10_gram16_checked box18116_10_gram17_checked

def box18116_10_gram9 : Tree 12 := .split 1 0x6320 4 6 (-167299107283363) box18116_10_gram10 box18116_10_gram15
private theorem box18116_10_gram9_checked : box18116_10_gram9.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box18116_10_gram9_run box18116_10_gram9_left_eq box18116_10_gram9_right_eq box18116_10_gram10_checked box18116_10_gram15_checked

def box18116_10_gram1 : Tree 12 := .split 20 0x60525021213042103210215321303210215321303210215321303210215321303210215321303210 0 6 (104871649837977) box18116_10_gram2 box18116_10_gram9
private theorem box18116_10_gram1_checked : box18116_10_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_10_gram1_run box18116_10_gram1_left_eq box18116_10_gram1_right_eq box18116_10_gram2_checked box18116_10_gram9_checked

private def box18116_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram0_right.bind (run row18116Orientation.signs 17 0x60a4421063979781a0512130a154a04154103210a1875021a798a694639461849864))).map Grid.toRows)
private def box18116_10_gram18_run0 : Option (Grid 12) := box18116_10_gram18_run0Rows.map Grid.ofRows
private theorem box18116_10_gram18_run0_eq : (box18116_10_gram0_right.bind (run row18116Orientation.signs 17 0x60a4421063979781a0512130a154a04154103210a1875021a798a694639461849864)) = box18116_10_gram18_run0 := by decide +kernel

private theorem box18116_10_gram18_run : box18116_10_gram0_right.bind (run row18116Orientation.signs 17 0x60a4421063979781a0512130a154a04154103210a1875021a798a694639461849864) = box18116_10_gram18_run0 :=
  box18116_10_gram18_run0_eq

private def box18116_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram18_run0 0 0 0 6 (123006963910269) false).map Grid.toRows)
private def box18116_10_gram18_left : Option (Grid 12) := box18116_10_gram18_leftRows.map Grid.ofRows
private theorem box18116_10_gram18_left_eq : splitChild? row18116Orientation.signs box18116_10_gram18_run0 0 0 0 6 (123006963910269) false = box18116_10_gram18_left := by decide +kernel

private def box18116_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_10_gram18_run0 0 0 0 6 (123006963910269) true).map Grid.toRows)
private def box18116_10_gram18_right : Option (Grid 12) := box18116_10_gram18_rightRows.map Grid.ofRows
private theorem box18116_10_gram18_right_eq : splitChild? row18116Orientation.signs box18116_10_gram18_run0 0 0 0 6 (123006963910269) true = box18116_10_gram18_right := by decide +kernel

private def box18116_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram18_left.bind (run row18116Orientation.signs 5 0x65326341654061406120))).map Grid.toRows)
private def box18116_10_gram19_run0 : Option (Grid 12) := box18116_10_gram19_run0Rows.map Grid.ofRows
private theorem box18116_10_gram19_run0_eq : (box18116_10_gram18_left.bind (run row18116Orientation.signs 5 0x65326341654061406120)) = box18116_10_gram19_run0 := by decide +kernel

private theorem box18116_10_gram19_run : box18116_10_gram18_left.bind (run row18116Orientation.signs 5 0x65326341654061406120) = box18116_10_gram19_run0 :=
  box18116_10_gram19_run0_eq

def box18116_10_gram19 : Tree 12 := .close 5 0x65326341654061406120
private theorem box18116_10_gram19_checked : box18116_10_gram19.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box18116_10_gram19_run (by decide +kernel)

private def box18116_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_10_gram18_right.bind (run row18116Orientation.signs 11 0x21939263914393626342423132406420429692636320))).map Grid.toRows)
private def box18116_10_gram20_run0 : Option (Grid 12) := box18116_10_gram20_run0Rows.map Grid.ofRows
private theorem box18116_10_gram20_run0_eq : (box18116_10_gram18_right.bind (run row18116Orientation.signs 11 0x21939263914393626342423132406420429692636320)) = box18116_10_gram20_run0 := by decide +kernel

private theorem box18116_10_gram20_run : box18116_10_gram18_right.bind (run row18116Orientation.signs 11 0x21939263914393626342423132406420429692636320) = box18116_10_gram20_run0 :=
  box18116_10_gram20_run0_eq

def box18116_10_gram20 : Tree 12 := .close 11 0x21939263914393626342423132406420429692636320
private theorem box18116_10_gram20_checked : box18116_10_gram20.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box18116_10_gram20_run (by decide +kernel)

def box18116_10_gram18 : Tree 12 := .split 17 0x60a4421063979781a0512130a154a04154103210a1875021a798a694639461849864 0 6 (123006963910269) box18116_10_gram19 box18116_10_gram20
private theorem box18116_10_gram18_checked : box18116_10_gram18.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box18116_10_gram18_run box18116_10_gram18_left_eq box18116_10_gram18_right_eq box18116_10_gram19_checked box18116_10_gram20_checked

def box18116_10_gram0 : Tree 12 := .split 26 0x2153213032102153213032102153423121303210215321303210215354a14230213032106497a394215390437481804172302130 4 6 (-126746536451952) box18116_10_gram1 box18116_10_gram18
private theorem box18116_10_gram0_checked : box18116_10_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_10_start = true :=
  Tree.checkToFrom_split_eq box18116_10_gram0_run box18116_10_gram0_left_eq box18116_10_gram0_right_eq box18116_10_gram1_checked box18116_10_gram18_checked

def box18116_10 : CoherenceTree 12 := .box box18116_10_gram0

theorem box18116_10_checked : box18116_10.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18116_10_gram0)
    box18116_10_start_eq box18116_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
