module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5148_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box5148_1_start : Option (Grid 12) := box5148_1_startRows.map Grid.ofRows
private theorem box5148_1_start_eq : (some (angleStart row5148Pattern row5148Cuts (204157319045446, 204526754952379))) = box5148_1_start := by decide +kernel

private def box5148_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_start.bind (run row5148Orientation.signs 4 0x21304031a1634381))).map Grid.toRows)
private def box5148_1_gram0_run0 : Option (Grid 12) := box5148_1_gram0_run0Rows.map Grid.ofRows
private theorem box5148_1_gram0_run0_eq : (box5148_1_start.bind (run row5148Orientation.signs 4 0x21304031a1634381)) = box5148_1_gram0_run0 := by decide +kernel

private theorem box5148_1_gram0_run : box5148_1_start.bind (run row5148Orientation.signs 4 0x21304031a1634381) = box5148_1_gram0_run0 :=
  box5148_1_gram0_run0_eq

private def box5148_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram0_run0 0 0 2 10 (109603744591009) false).map Grid.toRows)
private def box5148_1_gram0_left : Option (Grid 12) := box5148_1_gram0_leftRows.map Grid.ofRows
private theorem box5148_1_gram0_left_eq : splitChild? row5148Orientation.signs box5148_1_gram0_run0 0 0 2 10 (109603744591009) false = box5148_1_gram0_left := by decide +kernel

private def box5148_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram0_run0 0 0 2 10 (109603744591009) true).map Grid.toRows)
private def box5148_1_gram0_right : Option (Grid 12) := box5148_1_gram0_rightRows.map Grid.ofRows
private theorem box5148_1_gram0_right_eq : splitChild? row5148Orientation.signs box5148_1_gram0_run0 0 0 2 10 (109603744591009) true = box5148_1_gram0_right := by decide +kernel

private def box5148_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram0_left.bind (run row5148Orientation.signs 8 0xb3626032321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5148_1_gram1_run0 : Option (Grid 12) := box5148_1_gram1_run0Rows.map Grid.ofRows
private theorem box5148_1_gram1_run0_eq : (box5148_1_gram0_left.bind (run row5148Orientation.signs 8 0xb3626032321021303210326121303210326121303210326121303210)) = box5148_1_gram1_run0 := by decide +kernel

private def box5148_1_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram1_run0.bind (run row5148Orientation.signs 6 0xb36260323210213032103261))).map Grid.toRows)
private def box5148_1_gram1_run8 : Option (Grid 12) := box5148_1_gram1_run8Rows.map Grid.ofRows
private theorem box5148_1_gram1_run8_eq : (box5148_1_gram1_run0.bind (run row5148Orientation.signs 6 0xb36260323210213032103261)) = box5148_1_gram1_run8 := by decide +kernel

private theorem box5148_1_gram1_run : box5148_1_gram0_left.bind (run row5148Orientation.signs 14 0xb3626032321021303210326121303210326121303210326121303210) = box5148_1_gram1_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0xb3626032321021303210326121303210326121303210326121303210 box5148_1_gram1_run0_eq (box5148_1_gram1_run8_eq)

private def box5148_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram1_run8 0 0 3 10 (-79141623271361) false).map Grid.toRows)
private def box5148_1_gram1_left : Option (Grid 12) := box5148_1_gram1_leftRows.map Grid.ofRows
private theorem box5148_1_gram1_left_eq : splitChild? row5148Orientation.signs box5148_1_gram1_run8 0 0 3 10 (-79141623271361) false = box5148_1_gram1_left := by decide +kernel

private def box5148_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram1_run8 0 0 3 10 (-79141623271361) true).map Grid.toRows)
private def box5148_1_gram1_right : Option (Grid 12) := box5148_1_gram1_rightRows.map Grid.ofRows
private theorem box5148_1_gram1_right_eq : splitChild? row5148Orientation.signs box5148_1_gram1_run8 0 0 3 10 (-79141623271361) true = box5148_1_gram1_right := by decide +kernel

private def box5148_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163))).map Grid.toRows)
private def box5148_1_gram2_run0 : Option (Grid 12) := box5148_1_gram2_run0Rows.map Grid.ofRows
private theorem box5148_1_gram2_run0_eq : (box5148_1_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163)) = box5148_1_gram2_run0 := by decide +kernel

private theorem box5148_1_gram2_run : box5148_1_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163) = box5148_1_gram2_run0 :=
  box5148_1_gram2_run0_eq

private def box5148_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram2_run0 0 0 2 10 (62142239410324) false).map Grid.toRows)
private def box5148_1_gram2_left : Option (Grid 12) := box5148_1_gram2_leftRows.map Grid.ofRows
private theorem box5148_1_gram2_left_eq : splitChild? row5148Orientation.signs box5148_1_gram2_run0 0 0 2 10 (62142239410324) false = box5148_1_gram2_left := by decide +kernel

private def box5148_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram2_run0 0 0 2 10 (62142239410324) true).map Grid.toRows)
private def box5148_1_gram2_right : Option (Grid 12) := box5148_1_gram2_rightRows.map Grid.ofRows
private theorem box5148_1_gram2_right_eq : splitChild? row5148Orientation.signs box5148_1_gram2_run0 0 0 2 10 (62142239410324) true = box5148_1_gram2_right := by decide +kernel

private def box5148_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621))).map Grid.toRows)
private def box5148_1_gram3_run0 : Option (Grid 12) := box5148_1_gram3_run0Rows.map Grid.ofRows
private theorem box5148_1_gram3_run0_eq : (box5148_1_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621)) = box5148_1_gram3_run0 := by decide +kernel

private theorem box5148_1_gram3_run : box5148_1_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621) = box5148_1_gram3_run0 :=
  box5148_1_gram3_run0_eq

def box5148_1_gram3 : Tree 12 := .close 5 0xa3b2b3a2ba62ba32a621
private theorem box5148_1_gram3_checked : box5148_1_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_1_gram3_run (by decide +kernel)

private def box5148_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162))).map Grid.toRows)
private def box5148_1_gram4_run0 : Option (Grid 12) := box5148_1_gram4_run0Rows.map Grid.ofRows
private theorem box5148_1_gram4_run0_eq : (box5148_1_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162)) = box5148_1_gram4_run0 := by decide +kernel

private theorem box5148_1_gram4_run : box5148_1_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162) = box5148_1_gram4_run0 :=
  box5148_1_gram4_run0_eq

private def box5148_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram4_run0 0 0 2 3 (77388515783871) false).map Grid.toRows)
private def box5148_1_gram4_left : Option (Grid 12) := box5148_1_gram4_leftRows.map Grid.ofRows
private theorem box5148_1_gram4_left_eq : splitChild? row5148Orientation.signs box5148_1_gram4_run0 0 0 2 3 (77388515783871) false = box5148_1_gram4_left := by decide +kernel

private def box5148_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram4_run0 0 0 2 3 (77388515783871) true).map Grid.toRows)
private def box5148_1_gram4_right : Option (Grid 12) := box5148_1_gram4_rightRows.map Grid.ofRows
private theorem box5148_1_gram4_right_eq : splitChild? row5148Orientation.signs box5148_1_gram4_run0 0 0 2 3 (77388515783871) true = box5148_1_gram4_right := by decide +kernel

private def box5148_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram4_left.bind (run row5148Orientation.signs 3 0xa231a3212130))).map Grid.toRows)
private def box5148_1_gram5_run0 : Option (Grid 12) := box5148_1_gram5_run0Rows.map Grid.ofRows
private theorem box5148_1_gram5_run0_eq : (box5148_1_gram4_left.bind (run row5148Orientation.signs 3 0xa231a3212130)) = box5148_1_gram5_run0 := by decide +kernel

private theorem box5148_1_gram5_run : box5148_1_gram4_left.bind (run row5148Orientation.signs 3 0xa231a3212130) = box5148_1_gram5_run0 :=
  box5148_1_gram5_run0_eq

def box5148_1_gram5 : Tree 12 := .close 3 0xa231a3212130
private theorem box5148_1_gram5_checked : box5148_1_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_1_gram5_run (by decide +kernel)

private def box5148_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram4_right.bind (run row5148Orientation.signs 4 0xa063a621a3212130))).map Grid.toRows)
private def box5148_1_gram6_run0 : Option (Grid 12) := box5148_1_gram6_run0Rows.map Grid.ofRows
private theorem box5148_1_gram6_run0_eq : (box5148_1_gram4_right.bind (run row5148Orientation.signs 4 0xa063a621a3212130)) = box5148_1_gram6_run0 := by decide +kernel

private theorem box5148_1_gram6_run : box5148_1_gram4_right.bind (run row5148Orientation.signs 4 0xa063a621a3212130) = box5148_1_gram6_run0 :=
  box5148_1_gram6_run0_eq

def box5148_1_gram6 : Tree 12 := .close 4 0xa063a621a3212130
private theorem box5148_1_gram6_checked : box5148_1_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_1_gram6_run (by decide +kernel)

def box5148_1_gram4 : Tree 12 := .split 2 0xa132a162 2 3 (77388515783871) box5148_1_gram5 box5148_1_gram6
private theorem box5148_1_gram4_checked : box5148_1_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_1_gram4_run box5148_1_gram4_left_eq box5148_1_gram4_right_eq box5148_1_gram5_checked box5148_1_gram6_checked

def box5148_1_gram2 : Tree 12 := .split 7 0xa38787a3a683a38787a3a387a163 2 10 (62142239410324) box5148_1_gram3 box5148_1_gram4
private theorem box5148_1_gram2_checked : box5148_1_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_1_gram2_run box5148_1_gram2_left_eq box5148_1_gram2_right_eq box5148_1_gram3_checked box5148_1_gram4_checked

private def box5148_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063a6b2a062ba32b3a7a073a6b2ba32))).map Grid.toRows)
private def box5148_1_gram7_run0 : Option (Grid 12) := box5148_1_gram7_run0Rows.map Grid.ofRows
private theorem box5148_1_gram7_run0_eq : (box5148_1_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063a6b2a062ba32b3a7a073a6b2ba32)) = box5148_1_gram7_run0 := by decide +kernel

private def box5148_1_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram7_run0.bind (run row5148Orientation.signs 2 0xb0a7b0a6))).map Grid.toRows)
private def box5148_1_gram7_run8 : Option (Grid 12) := box5148_1_gram7_run8Rows.map Grid.ofRows
private theorem box5148_1_gram7_run8_eq : (box5148_1_gram7_run0.bind (run row5148Orientation.signs 2 0xb0a7b0a6)) = box5148_1_gram7_run8 := by decide +kernel

private theorem box5148_1_gram7_run : box5148_1_gram1_right.bind (run row5148Orientation.signs 10 0xb0a7b0a6b063a6b2a062ba32b3a7a073a6b2ba32) = box5148_1_gram7_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xb0a7b0a6b063a6b2a062ba32b3a7a073a6b2ba32 box5148_1_gram7_run0_eq (box5148_1_gram7_run8_eq)

def box5148_1_gram7 : Tree 12 := .close 10 0xb0a7b0a6b063a6b2a062ba32b3a7a073a6b2ba32
private theorem box5148_1_gram7_checked : box5148_1_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_1_gram7_run (by decide +kernel)

def box5148_1_gram1 : Tree 12 := .split 14 0xb3626032321021303210326121303210326121303210326121303210 3 10 (-79141623271361) box5148_1_gram2 box5148_1_gram7
private theorem box5148_1_gram1_checked : box5148_1_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_1_gram1_run box5148_1_gram1_left_eq box5148_1_gram1_right_eq box5148_1_gram2_checked box5148_1_gram7_checked

private def box5148_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram0_right.bind (run row5148Orientation.signs 8 0x421032108263b36221303210603232612130321032612130326121303210))).map Grid.toRows)
private def box5148_1_gram8_run0 : Option (Grid 12) := box5148_1_gram8_run0Rows.map Grid.ofRows
private theorem box5148_1_gram8_run0_eq : (box5148_1_gram0_right.bind (run row5148Orientation.signs 8 0x421032108263b36221303210603232612130321032612130326121303210)) = box5148_1_gram8_run0 := by decide +kernel

private def box5148_1_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram8_run0.bind (run row5148Orientation.signs 7 0x421032108263b362213032106032))).map Grid.toRows)
private def box5148_1_gram8_run8 : Option (Grid 12) := box5148_1_gram8_run8Rows.map Grid.ofRows
private theorem box5148_1_gram8_run8_eq : (box5148_1_gram8_run0.bind (run row5148Orientation.signs 7 0x421032108263b362213032106032)) = box5148_1_gram8_run8 := by decide +kernel

private theorem box5148_1_gram8_run : box5148_1_gram0_right.bind (run row5148Orientation.signs 15 0x421032108263b36221303210603232612130321032612130326121303210) = box5148_1_gram8_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x421032108263b36221303210603232612130321032612130326121303210 box5148_1_gram8_run0_eq (box5148_1_gram8_run8_eq)

private def box5148_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram8_run8 0 0 3 10 (-79141623271361) false).map Grid.toRows)
private def box5148_1_gram8_left : Option (Grid 12) := box5148_1_gram8_leftRows.map Grid.ofRows
private theorem box5148_1_gram8_left_eq : splitChild? row5148Orientation.signs box5148_1_gram8_run8 0 0 3 10 (-79141623271361) false = box5148_1_gram8_left := by decide +kernel

private def box5148_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram8_run8 0 0 3 10 (-79141623271361) true).map Grid.toRows)
private def box5148_1_gram8_right : Option (Grid 12) := box5148_1_gram8_rightRows.map Grid.ofRows
private theorem box5148_1_gram8_right_eq : splitChild? row5148Orientation.signs box5148_1_gram8_run8 0 0 3 10 (-79141623271361) true = box5148_1_gram8_right := by decide +kernel

private def box5148_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram8_left.bind (run row5148Orientation.signs 8 0xa38787a3a38787a3a683a38787a3a387a483))).map Grid.toRows)
private def box5148_1_gram9_run0 : Option (Grid 12) := box5148_1_gram9_run0Rows.map Grid.ofRows
private theorem box5148_1_gram9_run0_eq : (box5148_1_gram8_left.bind (run row5148Orientation.signs 8 0xa38787a3a38787a3a683a38787a3a387a483)) = box5148_1_gram9_run0 := by decide +kernel

private def box5148_1_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram9_run0.bind (run row5148Orientation.signs 1 0xa387))).map Grid.toRows)
private def box5148_1_gram9_run8 : Option (Grid 12) := box5148_1_gram9_run8Rows.map Grid.ofRows
private theorem box5148_1_gram9_run8_eq : (box5148_1_gram9_run0.bind (run row5148Orientation.signs 1 0xa387)) = box5148_1_gram9_run8 := by decide +kernel

private theorem box5148_1_gram9_run : box5148_1_gram8_left.bind (run row5148Orientation.signs 9 0xa38787a3a38787a3a683a38787a3a387a483) = box5148_1_gram9_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa38787a3a38787a3a683a38787a3a387a483 box5148_1_gram9_run0_eq (box5148_1_gram9_run8_eq)

private def box5148_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram9_run8 0 0 2 10 (157065249771694) false).map Grid.toRows)
private def box5148_1_gram9_left : Option (Grid 12) := box5148_1_gram9_leftRows.map Grid.ofRows
private theorem box5148_1_gram9_left_eq : splitChild? row5148Orientation.signs box5148_1_gram9_run8 0 0 2 10 (157065249771694) false = box5148_1_gram9_left := by decide +kernel

private def box5148_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram9_run8 0 0 2 10 (157065249771694) true).map Grid.toRows)
private def box5148_1_gram9_right : Option (Grid 12) := box5148_1_gram9_rightRows.map Grid.ofRows
private theorem box5148_1_gram9_right_eq : splitChild? row5148Orientation.signs box5148_1_gram9_run8 0 0 2 10 (157065249771694) true = box5148_1_gram9_right := by decide +kernel

private def box5148_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram9_left.bind (run row5148Orientation.signs 2 0xa031a162))).map Grid.toRows)
private def box5148_1_gram10_run0 : Option (Grid 12) := box5148_1_gram10_run0Rows.map Grid.ofRows
private theorem box5148_1_gram10_run0_eq : (box5148_1_gram9_left.bind (run row5148Orientation.signs 2 0xa031a162)) = box5148_1_gram10_run0 := by decide +kernel

private theorem box5148_1_gram10_run : box5148_1_gram9_left.bind (run row5148Orientation.signs 2 0xa031a162) = box5148_1_gram10_run0 :=
  box5148_1_gram10_run0_eq

private def box5148_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram10_run0 0 0 2 3 (77388515783871) false).map Grid.toRows)
private def box5148_1_gram10_left : Option (Grid 12) := box5148_1_gram10_leftRows.map Grid.ofRows
private theorem box5148_1_gram10_left_eq : splitChild? row5148Orientation.signs box5148_1_gram10_run0 0 0 2 3 (77388515783871) false = box5148_1_gram10_left := by decide +kernel

private def box5148_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram10_run0 0 0 2 3 (77388515783871) true).map Grid.toRows)
private def box5148_1_gram10_right : Option (Grid 12) := box5148_1_gram10_rightRows.map Grid.ofRows
private theorem box5148_1_gram10_right_eq : splitChild? row5148Orientation.signs box5148_1_gram10_run0 0 0 2 3 (77388515783871) true = box5148_1_gram10_right := by decide +kernel

private def box5148_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram10_left.bind (run row5148Orientation.signs 8 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a6323261a031ba7061302130ba738263b063b362a062a632a1326032326172302130))).map Grid.toRows)
private def box5148_1_gram11_run0 : Option (Grid 12) := box5148_1_gram11_run0Rows.map Grid.ofRows
private theorem box5148_1_gram11_run0_eq : (box5148_1_gram10_left.bind (run row5148Orientation.signs 8 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a6323261a031ba7061302130ba738263b063b362a062a632a1326032326172302130)) = box5148_1_gram11_run0 := by decide +kernel

private def box5148_1_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram11_run0.bind (run row5148Orientation.signs 8 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a6323261a031ba7061302130ba738263b063))).map Grid.toRows)
private def box5148_1_gram11_run8 : Option (Grid 12) := box5148_1_gram11_run8Rows.map Grid.ofRows
private theorem box5148_1_gram11_run8_eq : (box5148_1_gram11_run0.bind (run row5148Orientation.signs 8 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a6323261a031ba7061302130ba738263b063)) = box5148_1_gram11_run8 := by decide +kernel

private def box5148_1_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram11_run8.bind (run row5148Orientation.signs 8 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a632))).map Grid.toRows)
private def box5148_1_gram11_run16 : Option (Grid 12) := box5148_1_gram11_run16Rows.map Grid.ofRows
private theorem box5148_1_gram11_run16_eq : (box5148_1_gram11_run8.bind (run row5148Orientation.signs 8 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a632)) = box5148_1_gram11_run16 := by decide +kernel

private def box5148_1_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram11_run16.bind (run row5148Orientation.signs 8 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2))).map Grid.toRows)
private def box5148_1_gram11_run24 : Option (Grid 12) := box5148_1_gram11_run24Rows.map Grid.ofRows
private theorem box5148_1_gram11_run24_eq : (box5148_1_gram11_run16.bind (run row5148Orientation.signs 8 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2)) = box5148_1_gram11_run24 := by decide +kernel

private def box5148_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram11_run24.bind (run row5148Orientation.signs 7 0xb2a3b37272b0b3a772a5b2a3b063))).map Grid.toRows)
private def box5148_1_gram11_run32 : Option (Grid 12) := box5148_1_gram11_run32Rows.map Grid.ofRows
private theorem box5148_1_gram11_run32_eq : (box5148_1_gram11_run24.bind (run row5148Orientation.signs 7 0xb2a3b37272b0b3a772a5b2a3b063)) = box5148_1_gram11_run32 := by decide +kernel

private theorem box5148_1_gram11_run : box5148_1_gram10_left.bind (run row5148Orientation.signs 39 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a6323261a031ba7061302130ba738263b063b362a062a632a1326032326172302130) = box5148_1_gram11_run32 :=
  run_from_eq row5148Orientation.signs 8 31 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a6323261a031ba7061302130ba738263b063b362a062a632a1326032326172302130 box5148_1_gram11_run0_eq (run_from_eq row5148Orientation.signs 8 23 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a6323261a031ba7061302130ba738263b063 box5148_1_gram11_run8_eq (run_from_eq row5148Orientation.signs 8 15 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a632 box5148_1_gram11_run16_eq (run_from_eq row5148Orientation.signs 8 7 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2 box5148_1_gram11_run24_eq (box5148_1_gram11_run32_eq))))

def box5148_1_gram11 : Tree 12 := .close 39 0xb2a3b37272b0b3a772a5b2a3b063a3b2b3a2ba32ba7075baa387a3b2a0b2b5a287a0ba70b063b3a2a0628062a6323261a031ba7061302130ba738263b063b362a062a632a1326032326172302130
private theorem box5148_1_gram11_checked : box5148_1_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box5148_1_gram11_run (by decide +kernel)

private def box5148_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram10_right.bind (run row5148Orientation.signs 8 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321423021304210321042a88263a1324031432121304210321042a88263a1622130))).map Grid.toRows)
private def box5148_1_gram12_run0 : Option (Grid 12) := box5148_1_gram12_run0Rows.map Grid.ofRows
private theorem box5148_1_gram12_run0_eq : (box5148_1_gram10_right.bind (run row5148Orientation.signs 8 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321423021304210321042a88263a1324031432121304210321042a88263a1622130)) = box5148_1_gram12_run0 := by decide +kernel

private def box5148_1_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram12_run0.bind (run row5148Orientation.signs 8 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321423021304210321042a88263a1324031))).map Grid.toRows)
private def box5148_1_gram12_run8 : Option (Grid 12) := box5148_1_gram12_run8Rows.map Grid.ofRows
private theorem box5148_1_gram12_run8_eq : (box5148_1_gram12_run0.bind (run row5148Orientation.signs 8 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321423021304210321042a88263a1324031)) = box5148_1_gram12_run8 := by decide +kernel

private def box5148_1_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram12_run8.bind (run row5148Orientation.signs 8 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321))).map Grid.toRows)
private def box5148_1_gram12_run16 : Option (Grid 12) := box5148_1_gram12_run16Rows.map Grid.ofRows
private theorem box5148_1_gram12_run16_eq : (box5148_1_gram12_run8.bind (run row5148Orientation.signs 8 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321)) = box5148_1_gram12_run16 := by decide +kernel

private def box5148_1_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram12_run16.bind (run row5148Orientation.signs 8 0x324142a8a4838243a432a231a3214321423042838243a1324031a3214321))).map Grid.toRows)
private def box5148_1_gram12_run24 : Option (Grid 12) := box5148_1_gram12_run24Rows.map Grid.ofRows
private theorem box5148_1_gram12_run24_eq : (box5148_1_gram12_run16.bind (run row5148Orientation.signs 8 0x324142a8a4838243a432a231a3214321423042838243a1324031a3214321)) = box5148_1_gram12_run24 := by decide +kernel

private def box5148_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram12_run24.bind (run row5148Orientation.signs 7 0x324142a8a4838243a432a231a321))).map Grid.toRows)
private def box5148_1_gram12_run32 : Option (Grid 12) := box5148_1_gram12_run32Rows.map Grid.ofRows
private theorem box5148_1_gram12_run32_eq : (box5148_1_gram12_run24.bind (run row5148Orientation.signs 7 0x324142a8a4838243a432a231a321)) = box5148_1_gram12_run32 := by decide +kernel

private theorem box5148_1_gram12_run : box5148_1_gram10_right.bind (run row5148Orientation.signs 39 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321423021304210321042a88263a1324031432121304210321042a88263a1622130) = box5148_1_gram12_run32 :=
  run_from_eq row5148Orientation.signs 8 31 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321423021304210321042a88263a1324031432121304210321042a88263a1622130 box5148_1_gram12_run0_eq (run_from_eq row5148Orientation.signs 8 23 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321423021304210321042a88263a1324031 box5148_1_gram12_run8_eq (run_from_eq row5148Orientation.signs 8 15 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321 box5148_1_gram12_run16_eq (run_from_eq row5148Orientation.signs 8 7 0x324142a8a4838243a432a231a3214321423042838243a1324031a3214321 box5148_1_gram12_run24_eq (box5148_1_gram12_run32_eq))))

def box5148_1_gram12 : Tree 12 := .close 39 0x324142a8a4838243a432a231a3214321423042838243a1324031a321432142302130321042a88263a43140314321423021304210321042a88263a1324031432121304210321042a88263a1622130
private theorem box5148_1_gram12_checked : box5148_1_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box5148_1_gram12_run (by decide +kernel)

def box5148_1_gram10 : Tree 12 := .split 2 0xa031a162 2 3 (77388515783871) box5148_1_gram11 box5148_1_gram12
private theorem box5148_1_gram10_checked : box5148_1_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_1_gram10_run box5148_1_gram10_left_eq box5148_1_gram10_right_eq box5148_1_gram11_checked box5148_1_gram12_checked

private def box5148_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram9_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_1_gram13_run0 : Option (Grid 12) := box5148_1_gram13_run0Rows.map Grid.ofRows
private theorem box5148_1_gram13_run0_eq : (box5148_1_gram9_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_1_gram13_run0 := by decide +kernel

private theorem box5148_1_gram13_run : box5148_1_gram9_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_1_gram13_run0 :=
  box5148_1_gram13_run0_eq

private def box5148_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram13_run0 0 0 2 3 (77388515783871) false).map Grid.toRows)
private def box5148_1_gram13_left : Option (Grid 12) := box5148_1_gram13_leftRows.map Grid.ofRows
private theorem box5148_1_gram13_left_eq : splitChild? row5148Orientation.signs box5148_1_gram13_run0 0 0 2 3 (77388515783871) false = box5148_1_gram13_left := by decide +kernel

private def box5148_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram13_run0 0 0 2 3 (77388515783871) true).map Grid.toRows)
private def box5148_1_gram13_right : Option (Grid 12) := box5148_1_gram13_rightRows.map Grid.ofRows
private theorem box5148_1_gram13_right_eq : splitChild? row5148Orientation.signs box5148_1_gram13_run0 0 0 2 3 (77388515783871) true = box5148_1_gram13_right := by decide +kernel

private def box5148_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram13_left.bind (run row5148Orientation.signs 8 0x421040312130438132616130213085a28162806260323261213082633261613060322130))).map Grid.toRows)
private def box5148_1_gram14_run0 : Option (Grid 12) := box5148_1_gram14_run0Rows.map Grid.ofRows
private theorem box5148_1_gram14_run0_eq : (box5148_1_gram13_left.bind (run row5148Orientation.signs 8 0x421040312130438132616130213085a28162806260323261213082633261613060322130)) = box5148_1_gram14_run0 := by decide +kernel

private def box5148_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram14_run0.bind (run row5148Orientation.signs 8 0x421040312130438132616130213085a281628062))).map Grid.toRows)
private def box5148_1_gram14_run8 : Option (Grid 12) := box5148_1_gram14_run8Rows.map Grid.ofRows
private theorem box5148_1_gram14_run8_eq : (box5148_1_gram14_run0.bind (run row5148Orientation.signs 8 0x421040312130438132616130213085a281628062)) = box5148_1_gram14_run8 := by decide +kernel

private def box5148_1_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram14_run8.bind (run row5148Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box5148_1_gram14_run16 : Option (Grid 12) := box5148_1_gram14_run16Rows.map Grid.ofRows
private theorem box5148_1_gram14_run16_eq : (box5148_1_gram14_run8.bind (run row5148Orientation.signs 2 0x42104031)) = box5148_1_gram14_run16 := by decide +kernel

private theorem box5148_1_gram14_run : box5148_1_gram13_left.bind (run row5148Orientation.signs 18 0x421040312130438132616130213085a28162806260323261213082633261613060322130) = box5148_1_gram14_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0x421040312130438132616130213085a28162806260323261213082633261613060322130 box5148_1_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 2 0x421040312130438132616130213085a281628062 box5148_1_gram14_run8_eq (box5148_1_gram14_run16_eq))

private def box5148_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram14_run16 0 0 3 10 (-109204936526827) false).map Grid.toRows)
private def box5148_1_gram14_left : Option (Grid 12) := box5148_1_gram14_leftRows.map Grid.ofRows
private theorem box5148_1_gram14_left_eq : splitChild? row5148Orientation.signs box5148_1_gram14_run16 0 0 3 10 (-109204936526827) false = box5148_1_gram14_left := by decide +kernel

private def box5148_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram14_run16 0 0 3 10 (-109204936526827) true).map Grid.toRows)
private def box5148_1_gram14_right : Option (Grid 12) := box5148_1_gram14_rightRows.map Grid.ofRows
private theorem box5148_1_gram14_right_eq : splitChild? row5148Orientation.signs box5148_1_gram14_run16 0 0 3 10 (-109204936526827) true = box5148_1_gram14_right := by decide +kernel

private def box5148_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram14_left.bind (run row5148Orientation.signs 8 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a28062403143217580421042a8a38787a3a6838263806350624031432142a883a7a38787a3a48365a2a632))).map Grid.toRows)
private def box5148_1_gram15_run0 : Option (Grid 12) := box5148_1_gram15_run0Rows.map Grid.ofRows
private theorem box5148_1_gram15_run0_eq : (box5148_1_gram14_left.bind (run row5148Orientation.signs 8 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a28062403143217580421042a8a38787a3a6838263806350624031432142a883a7a38787a3a48365a2a632)) = box5148_1_gram15_run0 := by decide +kernel

private def box5148_1_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram15_run0.bind (run row5148Orientation.signs 8 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a28062403143217580421042a8a38787a3a6838263806350624031))).map Grid.toRows)
private def box5148_1_gram15_run8 : Option (Grid 12) := box5148_1_gram15_run8Rows.map Grid.ofRows
private theorem box5148_1_gram15_run8_eq : (box5148_1_gram15_run0.bind (run row5148Orientation.signs 8 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a28062403143217580421042a8a38787a3a6838263806350624031)) = box5148_1_gram15_run8 := by decide +kernel

private def box5148_1_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram15_run8.bind (run row5148Orientation.signs 8 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a280624031432175804210))).map Grid.toRows)
private def box5148_1_gram15_run16 : Option (Grid 12) := box5148_1_gram15_run16Rows.map Grid.ofRows
private theorem box5148_1_gram15_run16_eq : (box5148_1_gram15_run8.bind (run row5148Orientation.signs 8 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a280624031432175804210)) = box5148_1_gram15_run16 := by decide +kernel

private def box5148_1_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram15_run16.bind (run row5148Orientation.signs 8 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7))).map Grid.toRows)
private def box5148_1_gram15_run24 : Option (Grid 12) := box5148_1_gram15_run24Rows.map Grid.ofRows
private theorem box5148_1_gram15_run24_eq : (box5148_1_gram15_run16.bind (run row5148Orientation.signs 8 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7)) = box5148_1_gram15_run24 := by decide +kernel

private def box5148_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram15_run24.bind (run row5148Orientation.signs 8 0x20a5a08585a3a08350838053804350438532403143214021421053a7))).map Grid.toRows)
private def box5148_1_gram15_run32 : Option (Grid 12) := box5148_1_gram15_run32Rows.map Grid.ofRows
private theorem box5148_1_gram15_run32_eq : (box5148_1_gram15_run24.bind (run row5148Orientation.signs 8 0x20a5a08585a3a08350838053804350438532403143214021421053a7)) = box5148_1_gram15_run32 := by decide +kernel

private def box5148_1_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram15_run32.bind (run row5148Orientation.signs 6 0x20a5a08585a3a08350838053))).map Grid.toRows)
private def box5148_1_gram15_run40 : Option (Grid 12) := box5148_1_gram15_run40Rows.map Grid.ofRows
private theorem box5148_1_gram15_run40_eq : (box5148_1_gram15_run32.bind (run row5148Orientation.signs 6 0x20a5a08585a3a08350838053)) = box5148_1_gram15_run40 := by decide +kernel

private theorem box5148_1_gram15_run : box5148_1_gram14_left.bind (run row5148Orientation.signs 46 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a28062403143217580421042a8a38787a3a6838263806350624031432142a883a7a38787a3a48365a2a632) = box5148_1_gram15_run40 :=
  run_from_eq row5148Orientation.signs 8 38 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a28062403143217580421042a8a38787a3a6838263806350624031432142a883a7a38787a3a48365a2a632 box5148_1_gram15_run0_eq (run_from_eq row5148Orientation.signs 8 30 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a28062403143217580421042a8a38787a3a6838263806350624031 box5148_1_gram15_run8_eq (run_from_eq row5148Orientation.signs 8 22 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a280624031432175804210 box5148_1_gram15_run16_eq (run_from_eq row5148Orientation.signs 8 14 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7 box5148_1_gram15_run24_eq (run_from_eq row5148Orientation.signs 8 6 0x20a5a08585a3a08350838053804350438532403143214021421053a7 box5148_1_gram15_run32_eq (box5148_1_gram15_run40_eq)))))

def box5148_1_gram15 : Tree 12 := .close 46 0x20a5a08585a3a08350838053804350438532403143214021421053a775834283536240314321421042a853a7a48385a265a28062403143217580421042a8a38787a3a6838263806350624031432142a883a7a38787a3a48365a2a632
private theorem box5148_1_gram15_checked : box5148_1_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box5148_1_gram15_run (by decide +kernel)

private def box5148_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram14_right.bind (run row5148Orientation.signs 3 0x506265a287a3))).map Grid.toRows)
private def box5148_1_gram16_run0 : Option (Grid 12) := box5148_1_gram16_run0Rows.map Grid.ofRows
private theorem box5148_1_gram16_run0_eq : (box5148_1_gram14_right.bind (run row5148Orientation.signs 3 0x506265a287a3)) = box5148_1_gram16_run0 := by decide +kernel

private theorem box5148_1_gram16_run : box5148_1_gram14_right.bind (run row5148Orientation.signs 3 0x506265a287a3) = box5148_1_gram16_run0 :=
  box5148_1_gram16_run0_eq

private def box5148_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram16_run0 0 0 2 10 (180796002362036) false).map Grid.toRows)
private def box5148_1_gram16_left : Option (Grid 12) := box5148_1_gram16_leftRows.map Grid.ofRows
private theorem box5148_1_gram16_left_eq : splitChild? row5148Orientation.signs box5148_1_gram16_run0 0 0 2 10 (180796002362036) false = box5148_1_gram16_left := by decide +kernel

private def box5148_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram16_run0 0 0 2 10 (180796002362036) true).map Grid.toRows)
private def box5148_1_gram16_right : Option (Grid 12) := box5148_1_gram16_rightRows.map Grid.ofRows
private theorem box5148_1_gram16_right_eq : splitChild? row5148Orientation.signs box5148_1_gram16_run0 0 0 2 10 (180796002362036) true = box5148_1_gram16_right := by decide +kernel

private def box5148_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram16_left.bind (run row5148Orientation.signs 6 0x53a753a25362758085a265a2))).map Grid.toRows)
private def box5148_1_gram17_run0 : Option (Grid 12) := box5148_1_gram17_run0Rows.map Grid.ofRows
private theorem box5148_1_gram17_run0_eq : (box5148_1_gram16_left.bind (run row5148Orientation.signs 6 0x53a753a25362758085a265a2)) = box5148_1_gram17_run0 := by decide +kernel

private theorem box5148_1_gram17_run : box5148_1_gram16_left.bind (run row5148Orientation.signs 6 0x53a753a25362758085a265a2) = box5148_1_gram17_run0 :=
  box5148_1_gram17_run0_eq

def box5148_1_gram17 : Tree 12 := .close 6 0x53a753a25362758085a265a2
private theorem box5148_1_gram17_checked : box5148_1_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box5148_1_gram17_run (by decide +kernel)

private def box5148_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram16_right.bind (run row5148Orientation.signs 8 0xa53253a753a25362758085a265a2a652))).map Grid.toRows)
private def box5148_1_gram18_run0 : Option (Grid 12) := box5148_1_gram18_run0Rows.map Grid.ofRows
private theorem box5148_1_gram18_run0_eq : (box5148_1_gram16_right.bind (run row5148Orientation.signs 8 0xa53253a753a25362758085a265a2a652)) = box5148_1_gram18_run0 := by decide +kernel

private theorem box5148_1_gram18_run : box5148_1_gram16_right.bind (run row5148Orientation.signs 8 0xa53253a753a25362758085a265a2a652) = box5148_1_gram18_run0 :=
  box5148_1_gram18_run0_eq

def box5148_1_gram18 : Tree 12 := .close 8 0xa53253a753a25362758085a265a2a652
private theorem box5148_1_gram18_checked : box5148_1_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box5148_1_gram18_run (by decide +kernel)

def box5148_1_gram16 : Tree 12 := .split 3 0x506265a287a3 2 10 (180796002362036) box5148_1_gram17 box5148_1_gram18
private theorem box5148_1_gram16_checked : box5148_1_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box5148_1_gram16_run box5148_1_gram16_left_eq box5148_1_gram16_right_eq box5148_1_gram17_checked box5148_1_gram18_checked

def box5148_1_gram14 : Tree 12 := .split 18 0x421040312130438132616130213085a28162806260323261213082633261613060322130 3 10 (-109204936526827) box5148_1_gram15 box5148_1_gram16
private theorem box5148_1_gram14_checked : box5148_1_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box5148_1_gram14_run box5148_1_gram14_left_eq box5148_1_gram14_right_eq box5148_1_gram15_checked box5148_1_gram16_checked

private def box5148_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram13_right.bind (run row5148Orientation.signs 8 0x8062321042a88263603243812130321081626132723021303210a1838263213032102130))).map Grid.toRows)
private def box5148_1_gram19_run0 : Option (Grid 12) := box5148_1_gram19_run0Rows.map Grid.ofRows
private theorem box5148_1_gram19_run0_eq : (box5148_1_gram13_right.bind (run row5148Orientation.signs 8 0x8062321042a88263603243812130321081626132723021303210a1838263213032102130)) = box5148_1_gram19_run0 := by decide +kernel

private def box5148_1_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram19_run0.bind (run row5148Orientation.signs 8 0x8062321042a88263603243812130321081626132))).map Grid.toRows)
private def box5148_1_gram19_run8 : Option (Grid 12) := box5148_1_gram19_run8Rows.map Grid.ofRows
private theorem box5148_1_gram19_run8_eq : (box5148_1_gram19_run0.bind (run row5148Orientation.signs 8 0x8062321042a88263603243812130321081626132)) = box5148_1_gram19_run8 := by decide +kernel

private def box5148_1_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram19_run8.bind (run row5148Orientation.signs 2 0x80623210))).map Grid.toRows)
private def box5148_1_gram19_run16 : Option (Grid 12) := box5148_1_gram19_run16Rows.map Grid.ofRows
private theorem box5148_1_gram19_run16_eq : (box5148_1_gram19_run8.bind (run row5148Orientation.signs 2 0x80623210)) = box5148_1_gram19_run16 := by decide +kernel

private theorem box5148_1_gram19_run : box5148_1_gram13_right.bind (run row5148Orientation.signs 18 0x8062321042a88263603243812130321081626132723021303210a1838263213032102130) = box5148_1_gram19_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0x8062321042a88263603243812130321081626132723021303210a1838263213032102130 box5148_1_gram19_run0_eq (run_from_eq row5148Orientation.signs 8 2 0x8062321042a88263603243812130321081626132 box5148_1_gram19_run8_eq (box5148_1_gram19_run16_eq))

private def box5148_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram19_run16 0 0 3 10 (-109204936526827) false).map Grid.toRows)
private def box5148_1_gram19_left : Option (Grid 12) := box5148_1_gram19_leftRows.map Grid.ofRows
private theorem box5148_1_gram19_left_eq : splitChild? row5148Orientation.signs box5148_1_gram19_run16 0 0 3 10 (-109204936526827) false = box5148_1_gram19_left := by decide +kernel

private def box5148_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram19_run16 0 0 3 10 (-109204936526827) true).map Grid.toRows)
private def box5148_1_gram19_right : Option (Grid 12) := box5148_1_gram19_rightRows.map Grid.ofRows
private theorem box5148_1_gram19_right_eq : splitChild? row5148Orientation.signs box5148_1_gram19_run16 0 0 3 10 (-109204936526827) true = box5148_1_gram19_right := by decide +kernel

private def box5148_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram19_left.bind (run row5148Orientation.signs 8 0x40323241403142304320428382434031432142304283824340314321423042a8a483826340314321421042a883a7a38787a3a483403143214210))).map Grid.toRows)
private def box5148_1_gram20_run0 : Option (Grid 12) := box5148_1_gram20_run0Rows.map Grid.ofRows
private theorem box5148_1_gram20_run0_eq : (box5148_1_gram19_left.bind (run row5148Orientation.signs 8 0x40323241403142304320428382434031432142304283824340314321423042a8a483826340314321421042a883a7a38787a3a483403143214210)) = box5148_1_gram20_run0 := by decide +kernel

private def box5148_1_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram20_run0.bind (run row5148Orientation.signs 8 0x40323241403142304320428382434031432142304283824340314321423042a8a4838263403143214210))).map Grid.toRows)
private def box5148_1_gram20_run8 : Option (Grid 12) := box5148_1_gram20_run8Rows.map Grid.ofRows
private theorem box5148_1_gram20_run8_eq : (box5148_1_gram20_run0.bind (run row5148Orientation.signs 8 0x40323241403142304320428382434031432142304283824340314321423042a8a4838263403143214210)) = box5148_1_gram20_run8 := by decide +kernel

private def box5148_1_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram20_run8.bind (run row5148Orientation.signs 8 0x4032324140314230432042838243403143214230428382434031))).map Grid.toRows)
private def box5148_1_gram20_run16 : Option (Grid 12) := box5148_1_gram20_run16Rows.map Grid.ofRows
private theorem box5148_1_gram20_run16_eq : (box5148_1_gram20_run8.bind (run row5148Orientation.signs 8 0x4032324140314230432042838243403143214230428382434031)) = box5148_1_gram20_run16 := by decide +kernel

private def box5148_1_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram20_run16.bind (run row5148Orientation.signs 5 0x40323241403142304320))).map Grid.toRows)
private def box5148_1_gram20_run24 : Option (Grid 12) := box5148_1_gram20_run24Rows.map Grid.ofRows
private theorem box5148_1_gram20_run24_eq : (box5148_1_gram20_run16.bind (run row5148Orientation.signs 5 0x40323241403142304320)) = box5148_1_gram20_run24 := by decide +kernel

private theorem box5148_1_gram20_run : box5148_1_gram19_left.bind (run row5148Orientation.signs 29 0x40323241403142304320428382434031432142304283824340314321423042a8a483826340314321421042a883a7a38787a3a483403143214210) = box5148_1_gram20_run24 :=
  run_from_eq row5148Orientation.signs 8 21 0x40323241403142304320428382434031432142304283824340314321423042a8a483826340314321421042a883a7a38787a3a483403143214210 box5148_1_gram20_run0_eq (run_from_eq row5148Orientation.signs 8 13 0x40323241403142304320428382434031432142304283824340314321423042a8a4838263403143214210 box5148_1_gram20_run8_eq (run_from_eq row5148Orientation.signs 8 5 0x4032324140314230432042838243403143214230428382434031 box5148_1_gram20_run16_eq (box5148_1_gram20_run24_eq)))

def box5148_1_gram20 : Tree 12 := .close 29 0x40323241403142304320428382434031432142304283824340314321423042a8a483826340314321421042a883a7a38787a3a483403143214210
private theorem box5148_1_gram20_checked : box5148_1_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box5148_1_gram20_run (by decide +kernel)

private def box5148_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram19_right.bind (run row5148Orientation.signs 5 0x506265a253a787a3a683))).map Grid.toRows)
private def box5148_1_gram21_run0 : Option (Grid 12) := box5148_1_gram21_run0Rows.map Grid.ofRows
private theorem box5148_1_gram21_run0_eq : (box5148_1_gram19_right.bind (run row5148Orientation.signs 5 0x506265a253a787a3a683)) = box5148_1_gram21_run0 := by decide +kernel

private theorem box5148_1_gram21_run : box5148_1_gram19_right.bind (run row5148Orientation.signs 5 0x506265a253a787a3a683) = box5148_1_gram21_run0 :=
  box5148_1_gram21_run0_eq

private def box5148_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram21_run0 0 0 2 10 (180796002362036) false).map Grid.toRows)
private def box5148_1_gram21_left : Option (Grid 12) := box5148_1_gram21_leftRows.map Grid.ofRows
private theorem box5148_1_gram21_left_eq : splitChild? row5148Orientation.signs box5148_1_gram21_run0 0 0 2 10 (180796002362036) false = box5148_1_gram21_left := by decide +kernel

private def box5148_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram21_run0 0 0 2 10 (180796002362036) true).map Grid.toRows)
private def box5148_1_gram21_right : Option (Grid 12) := box5148_1_gram21_rightRows.map Grid.ofRows
private theorem box5148_1_gram21_right_eq : splitChild? row5148Orientation.signs box5148_1_gram21_run0 0 0 2 10 (180796002362036) true = box5148_1_gram21_right := by decide +kernel

private def box5148_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram21_left.bind (run row5148Orientation.signs 8 0x32a772a572a375837231758053a785a371a353a25362a132758085a265a2a162a632))).map Grid.toRows)
private def box5148_1_gram22_run0 : Option (Grid 12) := box5148_1_gram22_run0Rows.map Grid.ofRows
private theorem box5148_1_gram22_run0_eq : (box5148_1_gram21_left.bind (run row5148Orientation.signs 8 0x32a772a572a375837231758053a785a371a353a25362a132758085a265a2a162a632)) = box5148_1_gram22_run0 := by decide +kernel

private def box5148_1_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram22_run0.bind (run row5148Orientation.signs 8 0x32a772a572a375837231758053a785a371a3))).map Grid.toRows)
private def box5148_1_gram22_run8 : Option (Grid 12) := box5148_1_gram22_run8Rows.map Grid.ofRows
private theorem box5148_1_gram22_run8_eq : (box5148_1_gram22_run0.bind (run row5148Orientation.signs 8 0x32a772a572a375837231758053a785a371a3)) = box5148_1_gram22_run8 := by decide +kernel

private def box5148_1_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram22_run8.bind (run row5148Orientation.signs 1 0x32a7))).map Grid.toRows)
private def box5148_1_gram22_run16 : Option (Grid 12) := box5148_1_gram22_run16Rows.map Grid.ofRows
private theorem box5148_1_gram22_run16_eq : (box5148_1_gram22_run8.bind (run row5148Orientation.signs 1 0x32a7)) = box5148_1_gram22_run16 := by decide +kernel

private theorem box5148_1_gram22_run : box5148_1_gram21_left.bind (run row5148Orientation.signs 17 0x32a772a572a375837231758053a785a371a353a25362a132758085a265a2a162a632) = box5148_1_gram22_run16 :=
  run_from_eq row5148Orientation.signs 8 9 0x32a772a572a375837231758053a785a371a353a25362a132758085a265a2a162a632 box5148_1_gram22_run0_eq (run_from_eq row5148Orientation.signs 8 1 0x32a772a572a375837231758053a785a371a3 box5148_1_gram22_run8_eq (box5148_1_gram22_run16_eq))

def box5148_1_gram22 : Tree 12 := .close 17 0x32a772a572a375837231758053a785a371a353a25362a132758085a265a2a162a632
private theorem box5148_1_gram22_checked : box5148_1_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box5148_1_gram22_run (by decide +kernel)

private def box5148_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram21_right.bind (run row5148Orientation.signs 8 0x2063605350626532532053a750a77583758053a785a35362758085a265a2a062a652a632))).map Grid.toRows)
private def box5148_1_gram23_run0 : Option (Grid 12) := box5148_1_gram23_run0Rows.map Grid.ofRows
private theorem box5148_1_gram23_run0_eq : (box5148_1_gram21_right.bind (run row5148Orientation.signs 8 0x2063605350626532532053a750a77583758053a785a35362758085a265a2a062a652a632)) = box5148_1_gram23_run0 := by decide +kernel

private def box5148_1_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram23_run0.bind (run row5148Orientation.signs 8 0x2063605350626532532053a750a77583758053a7))).map Grid.toRows)
private def box5148_1_gram23_run8 : Option (Grid 12) := box5148_1_gram23_run8Rows.map Grid.ofRows
private theorem box5148_1_gram23_run8_eq : (box5148_1_gram23_run0.bind (run row5148Orientation.signs 8 0x2063605350626532532053a750a77583758053a7)) = box5148_1_gram23_run8 := by decide +kernel

private def box5148_1_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram23_run8.bind (run row5148Orientation.signs 2 0x20636053))).map Grid.toRows)
private def box5148_1_gram23_run16 : Option (Grid 12) := box5148_1_gram23_run16Rows.map Grid.ofRows
private theorem box5148_1_gram23_run16_eq : (box5148_1_gram23_run8.bind (run row5148Orientation.signs 2 0x20636053)) = box5148_1_gram23_run16 := by decide +kernel

private theorem box5148_1_gram23_run : box5148_1_gram21_right.bind (run row5148Orientation.signs 18 0x2063605350626532532053a750a77583758053a785a35362758085a265a2a062a652a632) = box5148_1_gram23_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0x2063605350626532532053a750a77583758053a785a35362758085a265a2a062a652a632 box5148_1_gram23_run0_eq (run_from_eq row5148Orientation.signs 8 2 0x2063605350626532532053a750a77583758053a7 box5148_1_gram23_run8_eq (box5148_1_gram23_run16_eq))

def box5148_1_gram23 : Tree 12 := .close 18 0x2063605350626532532053a750a77583758053a785a35362758085a265a2a062a652a632
private theorem box5148_1_gram23_checked : box5148_1_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box5148_1_gram23_run (by decide +kernel)

def box5148_1_gram21 : Tree 12 := .split 5 0x506265a253a787a3a683 2 10 (180796002362036) box5148_1_gram22 box5148_1_gram23
private theorem box5148_1_gram21_checked : box5148_1_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box5148_1_gram21_run box5148_1_gram21_left_eq box5148_1_gram21_right_eq box5148_1_gram22_checked box5148_1_gram23_checked

def box5148_1_gram19 : Tree 12 := .split 18 0x8062321042a88263603243812130321081626132723021303210a1838263213032102130 3 10 (-109204936526827) box5148_1_gram20 box5148_1_gram21
private theorem box5148_1_gram19_checked : box5148_1_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box5148_1_gram19_run box5148_1_gram19_left_eq box5148_1_gram19_right_eq box5148_1_gram20_checked box5148_1_gram21_checked

def box5148_1_gram13 : Tree 12 := .split 1 0xa652 2 3 (77388515783871) box5148_1_gram14 box5148_1_gram19
private theorem box5148_1_gram13_checked : box5148_1_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_1_gram13_run box5148_1_gram13_left_eq box5148_1_gram13_right_eq box5148_1_gram14_checked box5148_1_gram19_checked

def box5148_1_gram9 : Tree 12 := .split 9 0xa38787a3a38787a3a683a38787a3a387a483 2 10 (157065249771694) box5148_1_gram10 box5148_1_gram13
private theorem box5148_1_gram9_checked : box5148_1_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_1_gram9_run box5148_1_gram9_left_eq box5148_1_gram9_right_eq box5148_1_gram10_checked box5148_1_gram13_checked

private def box5148_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram8_right.bind (run row5148Orientation.signs 1 0xa073))).map Grid.toRows)
private def box5148_1_gram24_run0 : Option (Grid 12) := box5148_1_gram24_run0Rows.map Grid.ofRows
private theorem box5148_1_gram24_run0_eq : (box5148_1_gram8_right.bind (run row5148Orientation.signs 1 0xa073)) = box5148_1_gram24_run0 := by decide +kernel

private theorem box5148_1_gram24_run : box5148_1_gram8_right.bind (run row5148Orientation.signs 1 0xa073) = box5148_1_gram24_run0 :=
  box5148_1_gram24_run0_eq

private def box5148_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram24_run0 0 0 2 10 (157065249771694) false).map Grid.toRows)
private def box5148_1_gram24_left : Option (Grid 12) := box5148_1_gram24_leftRows.map Grid.ofRows
private theorem box5148_1_gram24_left_eq : splitChild? row5148Orientation.signs box5148_1_gram24_run0 0 0 2 10 (157065249771694) false = box5148_1_gram24_left := by decide +kernel

private def box5148_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram24_run0 0 0 2 10 (157065249771694) true).map Grid.toRows)
private def box5148_1_gram24_right : Option (Grid 12) := box5148_1_gram24_rightRows.map Grid.ofRows
private theorem box5148_1_gram24_right_eq : splitChild? row5148Orientation.signs box5148_1_gram24_run0 0 0 2 10 (157065249771694) true = box5148_1_gram24_right := by decide +kernel

private def box5148_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram24_left.bind (run row5148Orientation.signs 7 0x42a8a431a130a162a062a6b2ba32))).map Grid.toRows)
private def box5148_1_gram25_run0 : Option (Grid 12) := box5148_1_gram25_run0Rows.map Grid.ofRows
private theorem box5148_1_gram25_run0_eq : (box5148_1_gram24_left.bind (run row5148Orientation.signs 7 0x42a8a431a130a162a062a6b2ba32)) = box5148_1_gram25_run0 := by decide +kernel

private theorem box5148_1_gram25_run : box5148_1_gram24_left.bind (run row5148Orientation.signs 7 0x42a8a431a130a162a062a6b2ba32) = box5148_1_gram25_run0 :=
  box5148_1_gram25_run0_eq

private def box5148_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram25_run0 0 0 2 3 (77388515783871) false).map Grid.toRows)
private def box5148_1_gram25_left : Option (Grid 12) := box5148_1_gram25_leftRows.map Grid.ofRows
private theorem box5148_1_gram25_left_eq : splitChild? row5148Orientation.signs box5148_1_gram25_run0 0 0 2 3 (77388515783871) false = box5148_1_gram25_left := by decide +kernel

private def box5148_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram25_run0 0 0 2 3 (77388515783871) true).map Grid.toRows)
private def box5148_1_gram25_right : Option (Grid 12) := box5148_1_gram25_rightRows.map Grid.ofRows
private theorem box5148_1_gram25_right_eq : splitChild? row5148Orientation.signs box5148_1_gram25_run0 0 0 2 3 (77388515783871) true = box5148_1_gram25_right := by decide +kernel

private def box5148_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram25_left.bind (run row5148Orientation.signs 5 0xb0a7b063b362ba326032))).map Grid.toRows)
private def box5148_1_gram26_run0 : Option (Grid 12) := box5148_1_gram26_run0Rows.map Grid.ofRows
private theorem box5148_1_gram26_run0_eq : (box5148_1_gram25_left.bind (run row5148Orientation.signs 5 0xb0a7b063b362ba326032)) = box5148_1_gram26_run0 := by decide +kernel

private theorem box5148_1_gram26_run : box5148_1_gram25_left.bind (run row5148Orientation.signs 5 0xb0a7b063b362ba326032) = box5148_1_gram26_run0 :=
  box5148_1_gram26_run0_eq

def box5148_1_gram26 : Tree 12 := .close 5 0xb0a7b063b362ba326032
private theorem box5148_1_gram26_checked : box5148_1_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box5148_1_gram26_run (by decide +kernel)

private def box5148_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram25_right.bind (run row5148Orientation.signs 8 0x421042a3a4834031432121304210321042a8a483403143212130))).map Grid.toRows)
private def box5148_1_gram27_run0 : Option (Grid 12) := box5148_1_gram27_run0Rows.map Grid.ofRows
private theorem box5148_1_gram27_run0_eq : (box5148_1_gram25_right.bind (run row5148Orientation.signs 8 0x421042a3a4834031432121304210321042a8a483403143212130)) = box5148_1_gram27_run0 := by decide +kernel

private def box5148_1_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram27_run0.bind (run row5148Orientation.signs 5 0x421042a3a48340314321))).map Grid.toRows)
private def box5148_1_gram27_run8 : Option (Grid 12) := box5148_1_gram27_run8Rows.map Grid.ofRows
private theorem box5148_1_gram27_run8_eq : (box5148_1_gram27_run0.bind (run row5148Orientation.signs 5 0x421042a3a48340314321)) = box5148_1_gram27_run8 := by decide +kernel

private theorem box5148_1_gram27_run : box5148_1_gram25_right.bind (run row5148Orientation.signs 13 0x421042a3a4834031432121304210321042a8a483403143212130) = box5148_1_gram27_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x421042a3a4834031432121304210321042a8a483403143212130 box5148_1_gram27_run0_eq (box5148_1_gram27_run8_eq)

def box5148_1_gram27 : Tree 12 := .close 13 0x421042a3a4834031432121304210321042a8a483403143212130
private theorem box5148_1_gram27_checked : box5148_1_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box5148_1_gram27_run (by decide +kernel)

def box5148_1_gram25 : Tree 12 := .split 7 0x42a8a431a130a162a062a6b2ba32 2 3 (77388515783871) box5148_1_gram26 box5148_1_gram27
private theorem box5148_1_gram25_checked : box5148_1_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box5148_1_gram25_run box5148_1_gram25_left_eq box5148_1_gram25_right_eq box5148_1_gram26_checked box5148_1_gram27_checked

private theorem box5148_1_gram28_run : box5148_1_gram24_right.bind (run row5148Orientation.signs 0 0x0) = box5148_1_gram24_right :=
  run_from_zero row5148Orientation.signs 0 box5148_1_gram24_right

private def box5148_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram24_right 0 0 2 3 (77388515783871) false).map Grid.toRows)
private def box5148_1_gram28_left : Option (Grid 12) := box5148_1_gram28_leftRows.map Grid.ofRows
private theorem box5148_1_gram28_left_eq : splitChild? row5148Orientation.signs box5148_1_gram24_right 0 0 2 3 (77388515783871) false = box5148_1_gram28_left := by decide +kernel

private def box5148_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram24_right 0 0 2 3 (77388515783871) true).map Grid.toRows)
private def box5148_1_gram28_right : Option (Grid 12) := box5148_1_gram28_rightRows.map Grid.ofRows
private theorem box5148_1_gram28_right_eq : splitChild? row5148Orientation.signs box5148_1_gram24_right 0 0 2 3 (77388515783871) true = box5148_1_gram28_right := by decide +kernel

private def box5148_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram28_left.bind (run row5148Orientation.signs 3 0x32612130b362))).map Grid.toRows)
private def box5148_1_gram29_run0 : Option (Grid 12) := box5148_1_gram29_run0Rows.map Grid.ofRows
private theorem box5148_1_gram29_run0_eq : (box5148_1_gram28_left.bind (run row5148Orientation.signs 3 0x32612130b362)) = box5148_1_gram29_run0 := by decide +kernel

private theorem box5148_1_gram29_run : box5148_1_gram28_left.bind (run row5148Orientation.signs 3 0x32612130b362) = box5148_1_gram29_run0 :=
  box5148_1_gram29_run0_eq

private def box5148_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram29_run0 0 0 3 10 (-46911178750501) false).map Grid.toRows)
private def box5148_1_gram29_left : Option (Grid 12) := box5148_1_gram29_leftRows.map Grid.ofRows
private theorem box5148_1_gram29_left_eq : splitChild? row5148Orientation.signs box5148_1_gram29_run0 0 0 3 10 (-46911178750501) false = box5148_1_gram29_left := by decide +kernel

private def box5148_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram29_run0 0 0 3 10 (-46911178750501) true).map Grid.toRows)
private def box5148_1_gram29_right : Option (Grid 12) := box5148_1_gram29_rightRows.map Grid.ofRows
private theorem box5148_1_gram29_right_eq : splitChild? row5148Orientation.signs box5148_1_gram29_run0 0 0 3 10 (-46911178750501) true = box5148_1_gram29_right := by decide +kernel

private def box5148_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram29_left.bind (run row5148Orientation.signs 8 0xb286b8a3b2a3ba83b362ba32b832b3a783b6b28682b3b8a3ba32b832b3a7ba32))).map Grid.toRows)
private def box5148_1_gram30_run0 : Option (Grid 12) := box5148_1_gram30_run0Rows.map Grid.ofRows
private theorem box5148_1_gram30_run0_eq : (box5148_1_gram29_left.bind (run row5148Orientation.signs 8 0xb286b8a3b2a3ba83b362ba32b832b3a783b6b28682b3b8a3ba32b832b3a7ba32)) = box5148_1_gram30_run0 := by decide +kernel

private def box5148_1_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram30_run0.bind (run row5148Orientation.signs 8 0xb286b8a3b2a3ba83b362ba32b832b3a7))).map Grid.toRows)
private def box5148_1_gram30_run8 : Option (Grid 12) := box5148_1_gram30_run8Rows.map Grid.ofRows
private theorem box5148_1_gram30_run8_eq : (box5148_1_gram30_run0.bind (run row5148Orientation.signs 8 0xb286b8a3b2a3ba83b362ba32b832b3a7)) = box5148_1_gram30_run8 := by decide +kernel

private theorem box5148_1_gram30_run : box5148_1_gram29_left.bind (run row5148Orientation.signs 16 0xb286b8a3b2a3ba83b362ba32b832b3a783b6b28682b3b8a3ba32b832b3a7ba32) = box5148_1_gram30_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0xb286b8a3b2a3ba83b362ba32b832b3a783b6b28682b3b8a3ba32b832b3a7ba32 box5148_1_gram30_run0_eq (box5148_1_gram30_run8_eq)

def box5148_1_gram30 : Tree 12 := .close 16 0xb286b8a3b2a3ba83b362ba32b832b3a783b6b28682b3b8a3ba32b832b3a7ba32
private theorem box5148_1_gram30_checked : box5148_1_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box5148_1_gram30_run (by decide +kernel)

private def box5148_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram29_right.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_1_gram31_run0 : Option (Grid 12) := box5148_1_gram31_run0Rows.map Grid.ofRows
private theorem box5148_1_gram31_run0_eq : (box5148_1_gram29_right.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_1_gram31_run0 := by decide +kernel

private theorem box5148_1_gram31_run : box5148_1_gram29_right.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_1_gram31_run0 :=
  box5148_1_gram31_run0_eq

def box5148_1_gram31 : Tree 12 := .close 2 0x328682a3
private theorem box5148_1_gram31_checked : box5148_1_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box5148_1_gram31_run (by decide +kernel)

def box5148_1_gram29 : Tree 12 := .split 3 0x32612130b362 3 10 (-46911178750501) box5148_1_gram30 box5148_1_gram31
private theorem box5148_1_gram29_checked : box5148_1_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box5148_1_gram29_run box5148_1_gram29_left_eq box5148_1_gram29_right_eq box5148_1_gram30_checked box5148_1_gram31_checked

private def box5148_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram28_right.bind (run row5148Orientation.signs 8 0x4031438181626132603232108263213032102130321021303210213032102130))).map Grid.toRows)
private def box5148_1_gram32_run0 : Option (Grid 12) := box5148_1_gram32_run0Rows.map Grid.ofRows
private theorem box5148_1_gram32_run0_eq : (box5148_1_gram28_right.bind (run row5148Orientation.signs 8 0x4031438181626132603232108263213032102130321021303210213032102130)) = box5148_1_gram32_run0 := by decide +kernel

private def box5148_1_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram32_run0.bind (run row5148Orientation.signs 8 0x40314381816261326032321082632130))).map Grid.toRows)
private def box5148_1_gram32_run8 : Option (Grid 12) := box5148_1_gram32_run8Rows.map Grid.ofRows
private theorem box5148_1_gram32_run8_eq : (box5148_1_gram32_run0.bind (run row5148Orientation.signs 8 0x40314381816261326032321082632130)) = box5148_1_gram32_run8 := by decide +kernel

private theorem box5148_1_gram32_run : box5148_1_gram28_right.bind (run row5148Orientation.signs 16 0x4031438181626132603232108263213032102130321021303210213032102130) = box5148_1_gram32_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0x4031438181626132603232108263213032102130321021303210213032102130 box5148_1_gram32_run0_eq (box5148_1_gram32_run8_eq)

private def box5148_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram32_run8 0 0 3 10 (-46911178750501) false).map Grid.toRows)
private def box5148_1_gram32_left : Option (Grid 12) := box5148_1_gram32_leftRows.map Grid.ofRows
private theorem box5148_1_gram32_left_eq : splitChild? row5148Orientation.signs box5148_1_gram32_run8 0 0 3 10 (-46911178750501) false = box5148_1_gram32_left := by decide +kernel

private def box5148_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram32_run8 0 0 3 10 (-46911178750501) true).map Grid.toRows)
private def box5148_1_gram32_right : Option (Grid 12) := box5148_1_gram32_rightRows.map Grid.ofRows
private theorem box5148_1_gram32_right_eq : splitChild? row5148Orientation.signs box5148_1_gram32_run8 0 0 3 10 (-46911178750501) true = box5148_1_gram32_right := by decide +kernel

private def box5148_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram32_left.bind (run row5148Orientation.signs 3 0xa483a1834210))).map Grid.toRows)
private def box5148_1_gram33_run0 : Option (Grid 12) := box5148_1_gram33_run0Rows.map Grid.ofRows
private theorem box5148_1_gram33_run0_eq : (box5148_1_gram32_left.bind (run row5148Orientation.signs 3 0xa483a1834210)) = box5148_1_gram33_run0 := by decide +kernel

private theorem box5148_1_gram33_run : box5148_1_gram32_left.bind (run row5148Orientation.signs 3 0xa483a1834210) = box5148_1_gram33_run0 :=
  box5148_1_gram33_run0_eq

private def box5148_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram33_run0 0 0 2 10 (180796002362036) false).map Grid.toRows)
private def box5148_1_gram33_left : Option (Grid 12) := box5148_1_gram33_leftRows.map Grid.ofRows
private theorem box5148_1_gram33_left_eq : splitChild? row5148Orientation.signs box5148_1_gram33_run0 0 0 2 10 (180796002362036) false = box5148_1_gram33_left := by decide +kernel

private def box5148_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_1_gram33_run0 0 0 2 10 (180796002362036) true).map Grid.toRows)
private def box5148_1_gram33_right : Option (Grid 12) := box5148_1_gram33_rightRows.map Grid.ofRows
private theorem box5148_1_gram33_right_eq : splitChild? row5148Orientation.signs box5148_1_gram33_run0 0 0 2 10 (180796002362036) true = box5148_1_gram33_right := by decide +kernel

private def box5148_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram33_left.bind (run row5148Orientation.signs 6 0xba82ba32b832b3a782a3ba32))).map Grid.toRows)
private def box5148_1_gram34_run0 : Option (Grid 12) := box5148_1_gram34_run0Rows.map Grid.ofRows
private theorem box5148_1_gram34_run0_eq : (box5148_1_gram33_left.bind (run row5148Orientation.signs 6 0xba82ba32b832b3a782a3ba32)) = box5148_1_gram34_run0 := by decide +kernel

private theorem box5148_1_gram34_run : box5148_1_gram33_left.bind (run row5148Orientation.signs 6 0xba82ba32b832b3a782a3ba32) = box5148_1_gram34_run0 :=
  box5148_1_gram34_run0_eq

def box5148_1_gram34 : Tree 12 := .close 6 0xba82ba32b832b3a782a3ba32
private theorem box5148_1_gram34_checked : box5148_1_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box5148_1_gram34_run (by decide +kernel)

private def box5148_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram33_right.bind (run row5148Orientation.signs 8 0x40314321423043a842a840a3a483a4314031432142a8a132a032a431a162a062a652a632))).map Grid.toRows)
private def box5148_1_gram35_run0 : Option (Grid 12) := box5148_1_gram35_run0Rows.map Grid.ofRows
private theorem box5148_1_gram35_run0_eq : (box5148_1_gram33_right.bind (run row5148Orientation.signs 8 0x40314321423043a842a840a3a483a4314031432142a8a132a032a431a162a062a652a632)) = box5148_1_gram35_run0 := by decide +kernel

private def box5148_1_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram35_run0.bind (run row5148Orientation.signs 8 0x40314321423043a842a840a3a483a43140314321))).map Grid.toRows)
private def box5148_1_gram35_run8 : Option (Grid 12) := box5148_1_gram35_run8Rows.map Grid.ofRows
private theorem box5148_1_gram35_run8_eq : (box5148_1_gram35_run0.bind (run row5148Orientation.signs 8 0x40314321423043a842a840a3a483a43140314321)) = box5148_1_gram35_run8 := by decide +kernel

private def box5148_1_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram35_run8.bind (run row5148Orientation.signs 2 0x40314321))).map Grid.toRows)
private def box5148_1_gram35_run16 : Option (Grid 12) := box5148_1_gram35_run16Rows.map Grid.ofRows
private theorem box5148_1_gram35_run16_eq : (box5148_1_gram35_run8.bind (run row5148Orientation.signs 2 0x40314321)) = box5148_1_gram35_run16 := by decide +kernel

private theorem box5148_1_gram35_run : box5148_1_gram33_right.bind (run row5148Orientation.signs 18 0x40314321423043a842a840a3a483a4314031432142a8a132a032a431a162a062a652a632) = box5148_1_gram35_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0x40314321423043a842a840a3a483a4314031432142a8a132a032a431a162a062a652a632 box5148_1_gram35_run0_eq (run_from_eq row5148Orientation.signs 8 2 0x40314321423043a842a840a3a483a43140314321 box5148_1_gram35_run8_eq (box5148_1_gram35_run16_eq))

def box5148_1_gram35 : Tree 12 := .close 18 0x40314321423043a842a840a3a483a4314031432142a8a132a032a431a162a062a652a632
private theorem box5148_1_gram35_checked : box5148_1_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box5148_1_gram35_run (by decide +kernel)

def box5148_1_gram33 : Tree 12 := .split 3 0xa483a1834210 2 10 (180796002362036) box5148_1_gram34 box5148_1_gram35
private theorem box5148_1_gram33_checked : box5148_1_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram32_left = true :=
  Tree.checkToFrom_split_eq box5148_1_gram33_run box5148_1_gram33_left_eq box5148_1_gram33_right_eq box5148_1_gram34_checked box5148_1_gram35_checked

private def box5148_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram32_right.bind (run row5148Orientation.signs 8 0xa432432142a842a3a48343214230421042a8a4834031432142a8a4834210))).map Grid.toRows)
private def box5148_1_gram36_run0 : Option (Grid 12) := box5148_1_gram36_run0Rows.map Grid.ofRows
private theorem box5148_1_gram36_run0_eq : (box5148_1_gram32_right.bind (run row5148Orientation.signs 8 0xa432432142a842a3a48343214230421042a8a4834031432142a8a4834210)) = box5148_1_gram36_run0 := by decide +kernel

private def box5148_1_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_1_gram36_run0.bind (run row5148Orientation.signs 7 0xa432432142a842a3a48343214230))).map Grid.toRows)
private def box5148_1_gram36_run8 : Option (Grid 12) := box5148_1_gram36_run8Rows.map Grid.ofRows
private theorem box5148_1_gram36_run8_eq : (box5148_1_gram36_run0.bind (run row5148Orientation.signs 7 0xa432432142a842a3a48343214230)) = box5148_1_gram36_run8 := by decide +kernel

private theorem box5148_1_gram36_run : box5148_1_gram32_right.bind (run row5148Orientation.signs 15 0xa432432142a842a3a48343214230421042a8a4834031432142a8a4834210) = box5148_1_gram36_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0xa432432142a842a3a48343214230421042a8a4834031432142a8a4834210 box5148_1_gram36_run0_eq (box5148_1_gram36_run8_eq)

def box5148_1_gram36 : Tree 12 := .close 15 0xa432432142a842a3a48343214230421042a8a4834031432142a8a4834210
private theorem box5148_1_gram36_checked : box5148_1_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box5148_1_gram36_run (by decide +kernel)

def box5148_1_gram32 : Tree 12 := .split 16 0x4031438181626132603232108263213032102130321021303210213032102130 3 10 (-46911178750501) box5148_1_gram33 box5148_1_gram36
private theorem box5148_1_gram32_checked : box5148_1_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box5148_1_gram32_run box5148_1_gram32_left_eq box5148_1_gram32_right_eq box5148_1_gram33_checked box5148_1_gram36_checked

def box5148_1_gram28 : Tree 12 := .split 0 0x0 2 3 (77388515783871) box5148_1_gram29 box5148_1_gram32
private theorem box5148_1_gram28_checked : box5148_1_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box5148_1_gram28_run box5148_1_gram28_left_eq box5148_1_gram28_right_eq box5148_1_gram29_checked box5148_1_gram32_checked

def box5148_1_gram24 : Tree 12 := .split 1 0xa073 2 10 (157065249771694) box5148_1_gram25 box5148_1_gram28
private theorem box5148_1_gram24_checked : box5148_1_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_1_gram24_run box5148_1_gram24_left_eq box5148_1_gram24_right_eq box5148_1_gram25_checked box5148_1_gram28_checked

def box5148_1_gram8 : Tree 12 := .split 15 0x421032108263b36221303210603232612130321032612130326121303210 3 10 (-79141623271361) box5148_1_gram9 box5148_1_gram24
private theorem box5148_1_gram8_checked : box5148_1_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_1_gram8_run box5148_1_gram8_left_eq box5148_1_gram8_right_eq box5148_1_gram9_checked box5148_1_gram24_checked

def box5148_1_gram0 : Tree 12 := .split 4 0x21304031a1634381 2 10 (109603744591009) box5148_1_gram1 box5148_1_gram8
private theorem box5148_1_gram0_checked : box5148_1_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_1_start = true :=
  Tree.checkToFrom_split_eq box5148_1_gram0_run box5148_1_gram0_left_eq box5148_1_gram0_right_eq box5148_1_gram1_checked box5148_1_gram8_checked

def box5148_1 : CoherenceTree 12 := .box box5148_1_gram0

theorem box5148_1_checked : box5148_1.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box5148_1_gram0)
    box5148_1_start_eq box5148_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
