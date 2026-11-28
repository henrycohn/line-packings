module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5148_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box5148_3_start : Option (Grid 12) := box5148_3_startRows.map Grid.ofRows
private theorem box5148_3_start_eq : (some (angleStart row5148Pattern row5148Cuts (204896190859312, 205265626766245))) = box5148_3_start := by decide +kernel

private def box5148_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_start.bind (run row5148Orientation.signs 8 0x32614031213032104381326121303210))).map Grid.toRows)
private def box5148_3_gram0_run0 : Option (Grid 12) := box5148_3_gram0_run0Rows.map Grid.ofRows
private theorem box5148_3_gram0_run0_eq : (box5148_3_start.bind (run row5148Orientation.signs 8 0x32614031213032104381326121303210)) = box5148_3_gram0_run0 := by decide +kernel

private theorem box5148_3_gram0_run : box5148_3_start.bind (run row5148Orientation.signs 8 0x32614031213032104381326121303210) = box5148_3_gram0_run0 :=
  box5148_3_gram0_run0_eq

private def box5148_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram0_run0 0 0 2 10 (111046945961443) false).map Grid.toRows)
private def box5148_3_gram0_left : Option (Grid 12) := box5148_3_gram0_leftRows.map Grid.ofRows
private theorem box5148_3_gram0_left_eq : splitChild? row5148Orientation.signs box5148_3_gram0_run0 0 0 2 10 (111046945961443) false = box5148_3_gram0_left := by decide +kernel

private def box5148_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram0_run0 0 0 2 10 (111046945961443) true).map Grid.toRows)
private def box5148_3_gram0_right : Option (Grid 12) := box5148_3_gram0_rightRows.map Grid.ofRows
private theorem box5148_3_gram0_right_eq : splitChild? row5148Orientation.signs box5148_3_gram0_run0 0 0 2 10 (111046945961443) true = box5148_3_gram0_right := by decide +kernel

private def box5148_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram0_left.bind (run row5148Orientation.signs 8 0xb063b3626032321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5148_3_gram1_run0 : Option (Grid 12) := box5148_3_gram1_run0Rows.map Grid.ofRows
private theorem box5148_3_gram1_run0_eq : (box5148_3_gram0_left.bind (run row5148Orientation.signs 8 0xb063b3626032321021303210326121303210326121303210326121303210)) = box5148_3_gram1_run0 := by decide +kernel

private def box5148_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram1_run0.bind (run row5148Orientation.signs 7 0xb063b36260323210213032103261))).map Grid.toRows)
private def box5148_3_gram1_run8 : Option (Grid 12) := box5148_3_gram1_run8Rows.map Grid.ofRows
private theorem box5148_3_gram1_run8_eq : (box5148_3_gram1_run0.bind (run row5148Orientation.signs 7 0xb063b36260323210213032103261)) = box5148_3_gram1_run8 := by decide +kernel

private theorem box5148_3_gram1_run : box5148_3_gram0_left.bind (run row5148Orientation.signs 15 0xb063b3626032321021303210326121303210326121303210326121303210) = box5148_3_gram1_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0xb063b3626032321021303210326121303210326121303210326121303210 box5148_3_gram1_run0_eq (box5148_3_gram1_run8_eq)

private def box5148_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram1_run8 0 0 3 10 (-80397301665817) false).map Grid.toRows)
private def box5148_3_gram1_left : Option (Grid 12) := box5148_3_gram1_leftRows.map Grid.ofRows
private theorem box5148_3_gram1_left_eq : splitChild? row5148Orientation.signs box5148_3_gram1_run8 0 0 3 10 (-80397301665817) false = box5148_3_gram1_left := by decide +kernel

private def box5148_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram1_run8 0 0 3 10 (-80397301665817) true).map Grid.toRows)
private def box5148_3_gram1_right : Option (Grid 12) := box5148_3_gram1_rightRows.map Grid.ofRows
private theorem box5148_3_gram1_right_eq : splitChild? row5148Orientation.signs box5148_3_gram1_run8 0 0 3 10 (-80397301665817) true = box5148_3_gram1_right := by decide +kernel

private def box5148_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163))).map Grid.toRows)
private def box5148_3_gram2_run0 : Option (Grid 12) := box5148_3_gram2_run0Rows.map Grid.ofRows
private theorem box5148_3_gram2_run0_eq : (box5148_3_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163)) = box5148_3_gram2_run0 := by decide +kernel

private theorem box5148_3_gram2_run : box5148_3_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163) = box5148_3_gram2_run0 :=
  box5148_3_gram2_run0_eq

private def box5148_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram2_run0 0 0 2 10 (63937605559042) false).map Grid.toRows)
private def box5148_3_gram2_left : Option (Grid 12) := box5148_3_gram2_leftRows.map Grid.ofRows
private theorem box5148_3_gram2_left_eq : splitChild? row5148Orientation.signs box5148_3_gram2_run0 0 0 2 10 (63937605559042) false = box5148_3_gram2_left := by decide +kernel

private def box5148_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram2_run0 0 0 2 10 (63937605559042) true).map Grid.toRows)
private def box5148_3_gram2_right : Option (Grid 12) := box5148_3_gram2_rightRows.map Grid.ofRows
private theorem box5148_3_gram2_right_eq : splitChild? row5148Orientation.signs box5148_3_gram2_run0 0 0 2 10 (63937605559042) true = box5148_3_gram2_right := by decide +kernel

private def box5148_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621))).map Grid.toRows)
private def box5148_3_gram3_run0 : Option (Grid 12) := box5148_3_gram3_run0Rows.map Grid.ofRows
private theorem box5148_3_gram3_run0_eq : (box5148_3_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621)) = box5148_3_gram3_run0 := by decide +kernel

private theorem box5148_3_gram3_run : box5148_3_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621) = box5148_3_gram3_run0 :=
  box5148_3_gram3_run0_eq

def box5148_3_gram3 : Tree 12 := .close 5 0xa3b2b3a2ba62ba32a621
private theorem box5148_3_gram3_checked : box5148_3_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram3_run (by decide +kernel)

private def box5148_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram2_right.bind (run row5148Orientation.signs 8 0xa132a38787a3a38787a3a38787a3a162))).map Grid.toRows)
private def box5148_3_gram4_run0 : Option (Grid 12) := box5148_3_gram4_run0Rows.map Grid.ofRows
private theorem box5148_3_gram4_run0_eq : (box5148_3_gram2_right.bind (run row5148Orientation.signs 8 0xa132a38787a3a38787a3a38787a3a162)) = box5148_3_gram4_run0 := by decide +kernel

private theorem box5148_3_gram4_run : box5148_3_gram2_right.bind (run row5148Orientation.signs 8 0xa132a38787a3a38787a3a38787a3a162) = box5148_3_gram4_run0 :=
  box5148_3_gram4_run0_eq

private def box5148_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram4_run0 0 0 2 3 (78904284286297) false).map Grid.toRows)
private def box5148_3_gram4_left : Option (Grid 12) := box5148_3_gram4_leftRows.map Grid.ofRows
private theorem box5148_3_gram4_left_eq : splitChild? row5148Orientation.signs box5148_3_gram4_run0 0 0 2 3 (78904284286297) false = box5148_3_gram4_left := by decide +kernel

private def box5148_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram4_run0 0 0 2 3 (78904284286297) true).map Grid.toRows)
private def box5148_3_gram4_right : Option (Grid 12) := box5148_3_gram4_rightRows.map Grid.ofRows
private theorem box5148_3_gram4_right_eq : splitChild? row5148Orientation.signs box5148_3_gram4_run0 0 0 2 3 (78904284286297) true = box5148_3_gram4_right := by decide +kernel

private def box5148_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram4_left.bind (run row5148Orientation.signs 7 0x60a2a6323261a231a031a3212130))).map Grid.toRows)
private def box5148_3_gram5_run0 : Option (Grid 12) := box5148_3_gram5_run0Rows.map Grid.ofRows
private theorem box5148_3_gram5_run0_eq : (box5148_3_gram4_left.bind (run row5148Orientation.signs 7 0x60a2a6323261a231a031a3212130)) = box5148_3_gram5_run0 := by decide +kernel

private theorem box5148_3_gram5_run : box5148_3_gram4_left.bind (run row5148Orientation.signs 7 0x60a2a6323261a231a031a3212130) = box5148_3_gram5_run0 :=
  box5148_3_gram5_run0_eq

def box5148_3_gram5 : Tree 12 := .close 7 0x60a2a6323261a231a031a3212130
private theorem box5148_3_gram5_checked : box5148_3_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram5_run (by decide +kernel)

private def box5148_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram4_right.bind (run row5148Orientation.signs 3 0x21a3a3212130))).map Grid.toRows)
private def box5148_3_gram6_run0 : Option (Grid 12) := box5148_3_gram6_run0Rows.map Grid.ofRows
private theorem box5148_3_gram6_run0_eq : (box5148_3_gram4_right.bind (run row5148Orientation.signs 3 0x21a3a3212130)) = box5148_3_gram6_run0 := by decide +kernel

private theorem box5148_3_gram6_run : box5148_3_gram4_right.bind (run row5148Orientation.signs 3 0x21a3a3212130) = box5148_3_gram6_run0 :=
  box5148_3_gram6_run0_eq

def box5148_3_gram6 : Tree 12 := .close 3 0x21a3a3212130
private theorem box5148_3_gram6_checked : box5148_3_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_3_gram6_run (by decide +kernel)

def box5148_3_gram4 : Tree 12 := .split 8 0xa132a38787a3a38787a3a38787a3a162 2 3 (78904284286297) box5148_3_gram5 box5148_3_gram6
private theorem box5148_3_gram4_checked : box5148_3_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_3_gram4_run box5148_3_gram4_left_eq box5148_3_gram4_right_eq box5148_3_gram5_checked box5148_3_gram6_checked

def box5148_3_gram2 : Tree 12 := .split 7 0xa38787a3a683a38787a3a387a163 2 10 (63937605559042) box5148_3_gram3 box5148_3_gram4
private theorem box5148_3_gram2_checked : box5148_3_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_3_gram2_run box5148_3_gram2_left_eq box5148_3_gram2_right_eq box5148_3_gram3_checked box5148_3_gram4_checked

private def box5148_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram1_right.bind (run row5148Orientation.signs 6 0xb160b0a7a062a073a6b2ba32))).map Grid.toRows)
private def box5148_3_gram7_run0 : Option (Grid 12) := box5148_3_gram7_run0Rows.map Grid.ofRows
private theorem box5148_3_gram7_run0_eq : (box5148_3_gram1_right.bind (run row5148Orientation.signs 6 0xb160b0a7a062a073a6b2ba32)) = box5148_3_gram7_run0 := by decide +kernel

private theorem box5148_3_gram7_run : box5148_3_gram1_right.bind (run row5148Orientation.signs 6 0xb160b0a7a062a073a6b2ba32) = box5148_3_gram7_run0 :=
  box5148_3_gram7_run0_eq

def box5148_3_gram7 : Tree 12 := .close 6 0xb160b0a7a062a073a6b2ba32
private theorem box5148_3_gram7_checked : box5148_3_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_3_gram7_run (by decide +kernel)

def box5148_3_gram1 : Tree 12 := .split 15 0xb063b3626032321021303210326121303210326121303210326121303210 3 10 (-80397301665817) box5148_3_gram2 box5148_3_gram7
private theorem box5148_3_gram1_checked : box5148_3_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_3_gram1_run box5148_3_gram1_left_eq box5148_3_gram1_right_eq box5148_3_gram2_checked box5148_3_gram7_checked

private def box5148_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram0_right.bind (run row5148Orientation.signs 8 0x321060322130321032612130321032612130326121303210))).map Grid.toRows)
private def box5148_3_gram8_run0 : Option (Grid 12) := box5148_3_gram8_run0Rows.map Grid.ofRows
private theorem box5148_3_gram8_run0_eq : (box5148_3_gram0_right.bind (run row5148Orientation.signs 8 0x321060322130321032612130321032612130326121303210)) = box5148_3_gram8_run0 := by decide +kernel

private def box5148_3_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram8_run0.bind (run row5148Orientation.signs 4 0x3210603221303210))).map Grid.toRows)
private def box5148_3_gram8_run8 : Option (Grid 12) := box5148_3_gram8_run8Rows.map Grid.ofRows
private theorem box5148_3_gram8_run8_eq : (box5148_3_gram8_run0.bind (run row5148Orientation.signs 4 0x3210603221303210)) = box5148_3_gram8_run8 := by decide +kernel

private theorem box5148_3_gram8_run : box5148_3_gram0_right.bind (run row5148Orientation.signs 12 0x321060322130321032612130321032612130326121303210) = box5148_3_gram8_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0x321060322130321032612130321032612130326121303210 box5148_3_gram8_run0_eq (box5148_3_gram8_run8_eq)

private def box5148_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram8_run8 0 0 3 10 (-80397301665817) false).map Grid.toRows)
private def box5148_3_gram8_left : Option (Grid 12) := box5148_3_gram8_leftRows.map Grid.ofRows
private theorem box5148_3_gram8_left_eq : splitChild? row5148Orientation.signs box5148_3_gram8_run8 0 0 3 10 (-80397301665817) false = box5148_3_gram8_left := by decide +kernel

private def box5148_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram8_run8 0 0 3 10 (-80397301665817) true).map Grid.toRows)
private def box5148_3_gram8_right : Option (Grid 12) := box5148_3_gram8_rightRows.map Grid.ofRows
private theorem box5148_3_gram8_right_eq : splitChild? row5148Orientation.signs box5148_3_gram8_run8 0 0 3 10 (-80397301665817) true = box5148_3_gram8_right := by decide +kernel

private def box5148_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram8_left.bind (run row5148Orientation.signs 2 0xa483a163))).map Grid.toRows)
private def box5148_3_gram9_run0 : Option (Grid 12) := box5148_3_gram9_run0Rows.map Grid.ofRows
private theorem box5148_3_gram9_run0_eq : (box5148_3_gram8_left.bind (run row5148Orientation.signs 2 0xa483a163)) = box5148_3_gram9_run0 := by decide +kernel

private theorem box5148_3_gram9_run : box5148_3_gram8_left.bind (run row5148Orientation.signs 2 0xa483a163) = box5148_3_gram9_run0 :=
  box5148_3_gram9_run0_eq

private def box5148_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram9_run0 0 0 2 10 (158156286363844) false).map Grid.toRows)
private def box5148_3_gram9_left : Option (Grid 12) := box5148_3_gram9_leftRows.map Grid.ofRows
private theorem box5148_3_gram9_left_eq : splitChild? row5148Orientation.signs box5148_3_gram9_run0 0 0 2 10 (158156286363844) false = box5148_3_gram9_left := by decide +kernel

private def box5148_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram9_run0 0 0 2 10 (158156286363844) true).map Grid.toRows)
private def box5148_3_gram9_right : Option (Grid 12) := box5148_3_gram9_rightRows.map Grid.ofRows
private theorem box5148_3_gram9_right_eq : splitChild? row5148Orientation.signs box5148_3_gram9_run0 0 0 2 10 (158156286363844) true = box5148_3_gram9_right := by decide +kernel

private def box5148_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram9_left.bind (run row5148Orientation.signs 5 0xa38787a3a162a387a683))).map Grid.toRows)
private def box5148_3_gram10_run0 : Option (Grid 12) := box5148_3_gram10_run0Rows.map Grid.ofRows
private theorem box5148_3_gram10_run0_eq : (box5148_3_gram9_left.bind (run row5148Orientation.signs 5 0xa38787a3a162a387a683)) = box5148_3_gram10_run0 := by decide +kernel

private theorem box5148_3_gram10_run : box5148_3_gram9_left.bind (run row5148Orientation.signs 5 0xa38787a3a162a387a683) = box5148_3_gram10_run0 :=
  box5148_3_gram10_run0_eq

private def box5148_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram10_run0 0 0 2 3 (78904284286297) false).map Grid.toRows)
private def box5148_3_gram10_left : Option (Grid 12) := box5148_3_gram10_leftRows.map Grid.ofRows
private theorem box5148_3_gram10_left_eq : splitChild? row5148Orientation.signs box5148_3_gram10_run0 0 0 2 3 (78904284286297) false = box5148_3_gram10_left := by decide +kernel

private def box5148_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram10_run0 0 0 2 3 (78904284286297) true).map Grid.toRows)
private def box5148_3_gram10_right : Option (Grid 12) := box5148_3_gram10_rightRows.map Grid.ofRows
private theorem box5148_3_gram10_right_eq : splitChild? row5148Orientation.signs box5148_3_gram10_run0 0 0 2 3 (78904284286297) true = box5148_3_gram10_right := by decide +kernel

private def box5148_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram10_left.bind (run row5148Orientation.signs 8 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263b063a062a632a13260323261a03161302130ba73b362a1326032326172302130))).map Grid.toRows)
private def box5148_3_gram11_run0 : Option (Grid 12) := box5148_3_gram11_run0Rows.map Grid.ofRows
private theorem box5148_3_gram11_run0_eq : (box5148_3_gram10_left.bind (run row5148Orientation.signs 8 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263b063a062a632a13260323261a03161302130ba73b362a1326032326172302130)) = box5148_3_gram11_run0 := by decide +kernel

private def box5148_3_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram11_run0.bind (run row5148Orientation.signs 8 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263b063a062a632a13260323261a0316130))).map Grid.toRows)
private def box5148_3_gram11_run8 : Option (Grid 12) := box5148_3_gram11_run8Rows.map Grid.ofRows
private theorem box5148_3_gram11_run8_eq : (box5148_3_gram11_run0.bind (run row5148Orientation.signs 8 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263b063a062a632a13260323261a0316130)) = box5148_3_gram11_run8 := by decide +kernel

private def box5148_3_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram11_run8.bind (run row5148Orientation.signs 8 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263))).map Grid.toRows)
private def box5148_3_gram11_run16 : Option (Grid 12) := box5148_3_gram11_run16Rows.map Grid.ofRows
private theorem box5148_3_gram11_run16_eq : (box5148_3_gram11_run8.bind (run row5148Orientation.signs 8 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263)) = box5148_3_gram11_run16 := by decide +kernel

private def box5148_3_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram11_run16.bind (run row5148Orientation.signs 8 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062))).map Grid.toRows)
private def box5148_3_gram11_run24 : Option (Grid 12) := box5148_3_gram11_run24Rows.map Grid.ofRows
private theorem box5148_3_gram11_run24_eq : (box5148_3_gram11_run16.bind (run row5148Orientation.signs 8 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062)) = box5148_3_gram11_run24 := by decide +kernel

private def box5148_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram11_run24.bind (run row5148Orientation.signs 8 0xa031a387b063b3a2a062a632a1323261))).map Grid.toRows)
private def box5148_3_gram11_run32 : Option (Grid 12) := box5148_3_gram11_run32Rows.map Grid.ofRows
private theorem box5148_3_gram11_run32_eq : (box5148_3_gram11_run24.bind (run row5148Orientation.signs 8 0xa031a387b063b3a2a062a632a1323261)) = box5148_3_gram11_run32 := by decide +kernel

private theorem box5148_3_gram11_run : box5148_3_gram10_left.bind (run row5148Orientation.signs 40 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263b063a062a632a13260323261a03161302130ba73b362a1326032326172302130) = box5148_3_gram11_run32 :=
  run_from_eq row5148Orientation.signs 8 32 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263b063a062a632a13260323261a03161302130ba73b362a1326032326172302130 box5148_3_gram11_run0_eq (run_from_eq row5148Orientation.signs 8 24 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263b063a062a632a13260323261a0316130 box5148_3_gram11_run8_eq (run_from_eq row5148Orientation.signs 8 16 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263 box5148_3_gram11_run16_eq (run_from_eq row5148Orientation.signs 8 8 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062 box5148_3_gram11_run24_eq (box5148_3_gram11_run32_eq))))

private def box5148_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram11_run32 0 0 3 10 (-109342212799399) false).map Grid.toRows)
private def box5148_3_gram11_left : Option (Grid 12) := box5148_3_gram11_leftRows.map Grid.ofRows
private theorem box5148_3_gram11_left_eq : splitChild? row5148Orientation.signs box5148_3_gram11_run32 0 0 3 10 (-109342212799399) false = box5148_3_gram11_left := by decide +kernel

private def box5148_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram11_run32 0 0 3 10 (-109342212799399) true).map Grid.toRows)
private def box5148_3_gram11_right : Option (Grid 12) := box5148_3_gram11_rightRows.map Grid.ofRows
private theorem box5148_3_gram11_right_eq : splitChild? row5148Orientation.signs box5148_3_gram11_run32 0 0 3 10 (-109342212799399) true = box5148_3_gram11_right := by decide +kernel

private def box5148_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram11_left.bind (run row5148Orientation.signs 8 0x72a572a3723175ba71a3ba32a132a231ba70))).map Grid.toRows)
private def box5148_3_gram12_run0 : Option (Grid 12) := box5148_3_gram12_run0Rows.map Grid.ofRows
private theorem box5148_3_gram12_run0_eq : (box5148_3_gram11_left.bind (run row5148Orientation.signs 8 0x72a572a3723175ba71a3ba32a132a231ba70)) = box5148_3_gram12_run0 := by decide +kernel

private def box5148_3_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram12_run0.bind (run row5148Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5148_3_gram12_run8 : Option (Grid 12) := box5148_3_gram12_run8Rows.map Grid.ofRows
private theorem box5148_3_gram12_run8_eq : (box5148_3_gram12_run0.bind (run row5148Orientation.signs 1 0x72a5)) = box5148_3_gram12_run8 := by decide +kernel

private theorem box5148_3_gram12_run : box5148_3_gram11_left.bind (run row5148Orientation.signs 9 0x72a572a3723175ba71a3ba32a132a231ba70) = box5148_3_gram12_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x72a572a3723175ba71a3ba32a132a231ba70 box5148_3_gram12_run0_eq (box5148_3_gram12_run8_eq)

def box5148_3_gram12 : Tree 12 := .close 9 0x72a572a3723175ba71a3ba32a132a231ba70
private theorem box5148_3_gram12_checked : box5148_3_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram12_run (by decide +kernel)

private def box5148_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram11_right.bind (run row5148Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5148_3_gram13_run0 : Option (Grid 12) := box5148_3_gram13_run0Rows.map Grid.ofRows
private theorem box5148_3_gram13_run0_eq : (box5148_3_gram11_right.bind (run row5148Orientation.signs 1 0xba32)) = box5148_3_gram13_run0 := by decide +kernel

private theorem box5148_3_gram13_run : box5148_3_gram11_right.bind (run row5148Orientation.signs 1 0xba32) = box5148_3_gram13_run0 :=
  box5148_3_gram13_run0_eq

def box5148_3_gram13 : Tree 12 := .close 1 0xba32
private theorem box5148_3_gram13_checked : box5148_3_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box5148_3_gram13_run (by decide +kernel)

def box5148_3_gram11 : Tree 12 := .split 40 0xa031a387b063b3a2a062a632a132326187a0ba7061302130b063b3a2a0628062a63260323261a031ba70613021308263b063a062a632a13260323261a03161302130ba73b362a1326032326172302130 3 10 (-109342212799399) box5148_3_gram12 box5148_3_gram13
private theorem box5148_3_gram11_checked : box5148_3_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_3_gram11_run box5148_3_gram11_left_eq box5148_3_gram11_right_eq box5148_3_gram12_checked box5148_3_gram13_checked

private def box5148_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram10_right.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a13240314321423021304210321042a882634031432121304210321042a88263a1622130))).map Grid.toRows)
private def box5148_3_gram14_run0 : Option (Grid 12) := box5148_3_gram14_run0Rows.map Grid.ofRows
private theorem box5148_3_gram14_run0_eq : (box5148_3_gram10_right.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a13240314321423021304210321042a882634031432121304210321042a88263a1622130)) = box5148_3_gram14_run0 := by decide +kernel

private def box5148_3_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram14_run0.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a13240314321423021304210321042a882634031))).map Grid.toRows)
private def box5148_3_gram14_run8 : Option (Grid 12) := box5148_3_gram14_run8Rows.map Grid.ofRows
private theorem box5148_3_gram14_run8_eq : (box5148_3_gram14_run0.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a13240314321423021304210321042a882634031)) = box5148_3_gram14_run8 := by decide +kernel

private def box5148_3_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram14_run8.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a1324031))).map Grid.toRows)
private def box5148_3_gram14_run16 : Option (Grid 12) := box5148_3_gram14_run16Rows.map Grid.ofRows
private theorem box5148_3_gram14_run16_eq : (box5148_3_gram14_run8.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a1324031)) = box5148_3_gram14_run16 := by decide +kernel

private def box5148_3_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram14_run16.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431))).map Grid.toRows)
private def box5148_3_gram14_run24 : Option (Grid 12) := box5148_3_gram14_run24Rows.map Grid.ofRows
private theorem box5148_3_gram14_run24_eq : (box5148_3_gram14_run16.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431)) = box5148_3_gram14_run24 := by decide +kernel

private def box5148_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram14_run24.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0))).map Grid.toRows)
private def box5148_3_gram14_run32 : Option (Grid 12) := box5148_3_gram14_run32Rows.map Grid.ofRows
private theorem box5148_3_gram14_run32_eq : (box5148_3_gram14_run24.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0)) = box5148_3_gram14_run32 := by decide +kernel

private def box5148_3_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram14_run32.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a4324031))).map Grid.toRows)
private def box5148_3_gram14_run40 : Option (Grid 12) := box5148_3_gram14_run40Rows.map Grid.ofRows
private theorem box5148_3_gram14_run40_eq : (box5148_3_gram14_run32.bind (run row5148Orientation.signs 8 0x8142423042a8a483824381438162a4324031)) = box5148_3_gram14_run40 := by decide +kernel

private def box5148_3_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram14_run40.bind (run row5148Orientation.signs 1 0x8142))).map Grid.toRows)
private def box5148_3_gram14_run48 : Option (Grid 12) := box5148_3_gram14_run48Rows.map Grid.ofRows
private theorem box5148_3_gram14_run48_eq : (box5148_3_gram14_run40.bind (run row5148Orientation.signs 1 0x8142)) = box5148_3_gram14_run48 := by decide +kernel

private theorem box5148_3_gram14_run : box5148_3_gram10_right.bind (run row5148Orientation.signs 49 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a13240314321423021304210321042a882634031432121304210321042a88263a1622130) = box5148_3_gram14_run48 :=
  run_from_eq row5148Orientation.signs 8 41 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a13240314321423021304210321042a882634031432121304210321042a88263a1622130 box5148_3_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 33 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a13240314321423021304210321042a882634031 box5148_3_gram14_run8_eq (run_from_eq row5148Orientation.signs 8 25 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a1324031 box5148_3_gram14_run16_eq (run_from_eq row5148Orientation.signs 8 17 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431 box5148_3_gram14_run24_eq (run_from_eq row5148Orientation.signs 8 9 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0 box5148_3_gram14_run32_eq (run_from_eq row5148Orientation.signs 8 1 0x8142423042a8a483824381438162a4324031 box5148_3_gram14_run40_eq (box5148_3_gram14_run48_eq))))))

def box5148_3_gram14 : Tree 12 := .close 49 0x8142423042a8a483824381438162a432403143214230a387428382434031432187a0423042a88243a0628062a6326032a431a03140314321423042a88263a13240314321423021304210321042a882634031432121304210321042a88263a1622130
private theorem box5148_3_gram14_checked : box5148_3_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box5148_3_gram14_run (by decide +kernel)

def box5148_3_gram10 : Tree 12 := .split 5 0xa38787a3a162a387a683 2 3 (78904284286297) box5148_3_gram11 box5148_3_gram14
private theorem box5148_3_gram10_checked : box5148_3_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_3_gram10_run box5148_3_gram10_left_eq box5148_3_gram10_right_eq box5148_3_gram11_checked box5148_3_gram14_checked

private def box5148_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram9_right.bind (run row5148Orientation.signs 6 0xa38787a3a38787a3a387a652))).map Grid.toRows)
private def box5148_3_gram15_run0 : Option (Grid 12) := box5148_3_gram15_run0Rows.map Grid.ofRows
private theorem box5148_3_gram15_run0_eq : (box5148_3_gram9_right.bind (run row5148Orientation.signs 6 0xa38787a3a38787a3a387a652)) = box5148_3_gram15_run0 := by decide +kernel

private theorem box5148_3_gram15_run : box5148_3_gram9_right.bind (run row5148Orientation.signs 6 0xa38787a3a38787a3a387a652) = box5148_3_gram15_run0 :=
  box5148_3_gram15_run0_eq

private def box5148_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram15_run0 0 0 2 3 (78904284286297) false).map Grid.toRows)
private def box5148_3_gram15_left : Option (Grid 12) := box5148_3_gram15_leftRows.map Grid.ofRows
private theorem box5148_3_gram15_left_eq : splitChild? row5148Orientation.signs box5148_3_gram15_run0 0 0 2 3 (78904284286297) false = box5148_3_gram15_left := by decide +kernel

private def box5148_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram15_run0 0 0 2 3 (78904284286297) true).map Grid.toRows)
private def box5148_3_gram15_right : Option (Grid 12) := box5148_3_gram15_rightRows.map Grid.ofRows
private theorem box5148_3_gram15_right_eq : splitChild? row5148Orientation.signs box5148_3_gram15_run0 0 0 2 3 (78904284286297) true = box5148_3_gram15_right := by decide +kernel

private def box5148_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram15_left.bind (run row5148Orientation.signs 8 0x4210806232612130826385a2603232616130213082636032))).map Grid.toRows)
private def box5148_3_gram16_run0 : Option (Grid 12) := box5148_3_gram16_run0Rows.map Grid.ofRows
private theorem box5148_3_gram16_run0_eq : (box5148_3_gram15_left.bind (run row5148Orientation.signs 8 0x4210806232612130826385a2603232616130213082636032)) = box5148_3_gram16_run0 := by decide +kernel

private def box5148_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram16_run0.bind (run row5148Orientation.signs 4 0x4210806232612130))).map Grid.toRows)
private def box5148_3_gram16_run8 : Option (Grid 12) := box5148_3_gram16_run8Rows.map Grid.ofRows
private theorem box5148_3_gram16_run8_eq : (box5148_3_gram16_run0.bind (run row5148Orientation.signs 4 0x4210806232612130)) = box5148_3_gram16_run8 := by decide +kernel

private theorem box5148_3_gram16_run : box5148_3_gram15_left.bind (run row5148Orientation.signs 12 0x4210806232612130826385a2603232616130213082636032) = box5148_3_gram16_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0x4210806232612130826385a2603232616130213082636032 box5148_3_gram16_run0_eq (box5148_3_gram16_run8_eq)

private def box5148_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram16_run8 0 0 3 10 (-109918985863968) false).map Grid.toRows)
private def box5148_3_gram16_left : Option (Grid 12) := box5148_3_gram16_leftRows.map Grid.ofRows
private theorem box5148_3_gram16_left_eq : splitChild? row5148Orientation.signs box5148_3_gram16_run8 0 0 3 10 (-109918985863968) false = box5148_3_gram16_left := by decide +kernel

private def box5148_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram16_run8 0 0 3 10 (-109918985863968) true).map Grid.toRows)
private def box5148_3_gram16_right : Option (Grid 12) := box5148_3_gram16_rightRows.map Grid.ofRows
private theorem box5148_3_gram16_right_eq : splitChild? row5148Orientation.signs box5148_3_gram16_run8 0 0 3 10 (-109918985863968) true = box5148_3_gram16_right := by decide +kernel

private def box5148_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram16_left.bind (run row5148Orientation.signs 8 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a2806243217580421042a8a38787a3a6838263806350624031432142a883a7a38787a3a48365a2a632))).map Grid.toRows)
private def box5148_3_gram17_run0 : Option (Grid 12) := box5148_3_gram17_run0Rows.map Grid.ofRows
private theorem box5148_3_gram17_run0_eq : (box5148_3_gram16_left.bind (run row5148Orientation.signs 8 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a2806243217580421042a8a38787a3a6838263806350624031432142a883a7a38787a3a48365a2a632)) = box5148_3_gram17_run0 := by decide +kernel

private def box5148_3_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram17_run0.bind (run row5148Orientation.signs 8 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a2806243217580421042a8a38787a3a6838263806350624031))).map Grid.toRows)
private def box5148_3_gram17_run8 : Option (Grid 12) := box5148_3_gram17_run8Rows.map Grid.ofRows
private theorem box5148_3_gram17_run8_eq : (box5148_3_gram17_run0.bind (run row5148Orientation.signs 8 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a2806243217580421042a8a38787a3a6838263806350624031)) = box5148_3_gram17_run8 := by decide +kernel

private def box5148_3_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram17_run8.bind (run row5148Orientation.signs 8 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a28062432175804210))).map Grid.toRows)
private def box5148_3_gram17_run16 : Option (Grid 12) := box5148_3_gram17_run16Rows.map Grid.ofRows
private theorem box5148_3_gram17_run16_eq : (box5148_3_gram17_run8.bind (run row5148Orientation.signs 8 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a28062432175804210)) = box5148_3_gram17_run16 := by decide +kernel

private def box5148_3_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram17_run16.bind (run row5148Orientation.signs 8 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a7))).map Grid.toRows)
private def box5148_3_gram17_run24 : Option (Grid 12) := box5148_3_gram17_run24Rows.map Grid.ofRows
private theorem box5148_3_gram17_run24_eq : (box5148_3_gram17_run16.bind (run row5148Orientation.signs 8 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a7)) = box5148_3_gram17_run24 := by decide +kernel

private def box5148_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram17_run24.bind (run row5148Orientation.signs 8 0x20a5a08585a3a0835083805380435043506285324031432153a7))).map Grid.toRows)
private def box5148_3_gram17_run32 : Option (Grid 12) := box5148_3_gram17_run32Rows.map Grid.ofRows
private theorem box5148_3_gram17_run32_eq : (box5148_3_gram17_run24.bind (run row5148Orientation.signs 8 0x20a5a08585a3a0835083805380435043506285324031432153a7)) = box5148_3_gram17_run32 := by decide +kernel

private def box5148_3_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram17_run32.bind (run row5148Orientation.signs 5 0x20a5a08585a3a0835083))).map Grid.toRows)
private def box5148_3_gram17_run40 : Option (Grid 12) := box5148_3_gram17_run40Rows.map Grid.ofRows
private theorem box5148_3_gram17_run40_eq : (box5148_3_gram17_run32.bind (run row5148Orientation.signs 5 0x20a5a08585a3a0835083)) = box5148_3_gram17_run40 := by decide +kernel

private theorem box5148_3_gram17_run : box5148_3_gram16_left.bind (run row5148Orientation.signs 45 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a2806243217580421042a8a38787a3a6838263806350624031432142a883a7a38787a3a48365a2a632) = box5148_3_gram17_run40 :=
  run_from_eq row5148Orientation.signs 8 37 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a2806243217580421042a8a38787a3a6838263806350624031432142a883a7a38787a3a48365a2a632 box5148_3_gram17_run0_eq (run_from_eq row5148Orientation.signs 8 29 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a2806243217580421042a8a38787a3a6838263806350624031 box5148_3_gram17_run8_eq (run_from_eq row5148Orientation.signs 8 21 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a28062432175804210 box5148_3_gram17_run16_eq (run_from_eq row5148Orientation.signs 8 13 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a7 box5148_3_gram17_run24_eq (run_from_eq row5148Orientation.signs 8 5 0x20a5a08585a3a0835083805380435043506285324031432153a7 box5148_3_gram17_run32_eq (box5148_3_gram17_run40_eq)))))

def box5148_3_gram17 : Tree 12 := .close 45 0x20a5a08585a3a0835083805380435043506285324031432153a7a38785a354a3758342835362432153a787a3428385a265a2806243217580421042a8a38787a3a6838263806350624031432142a883a7a38787a3a48365a2a632
private theorem box5148_3_gram17_checked : box5148_3_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram17_run (by decide +kernel)

private def box5148_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram16_right.bind (run row5148Orientation.signs 5 0x506265a253a787a3a683))).map Grid.toRows)
private def box5148_3_gram18_run0 : Option (Grid 12) := box5148_3_gram18_run0Rows.map Grid.ofRows
private theorem box5148_3_gram18_run0_eq : (box5148_3_gram16_right.bind (run row5148Orientation.signs 5 0x506265a253a787a3a683)) = box5148_3_gram18_run0 := by decide +kernel

private theorem box5148_3_gram18_run : box5148_3_gram16_right.bind (run row5148Orientation.signs 5 0x506265a253a787a3a683) = box5148_3_gram18_run0 :=
  box5148_3_gram18_run0_eq

private def box5148_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram18_run0 0 0 2 10 (181710956565044) false).map Grid.toRows)
private def box5148_3_gram18_left : Option (Grid 12) := box5148_3_gram18_leftRows.map Grid.ofRows
private theorem box5148_3_gram18_left_eq : splitChild? row5148Orientation.signs box5148_3_gram18_run0 0 0 2 10 (181710956565044) false = box5148_3_gram18_left := by decide +kernel

private def box5148_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram18_run0 0 0 2 10 (181710956565044) true).map Grid.toRows)
private def box5148_3_gram18_right : Option (Grid 12) := box5148_3_gram18_rightRows.map Grid.ofRows
private theorem box5148_3_gram18_right_eq : splitChild? row5148Orientation.signs box5148_3_gram18_run0 0 0 2 10 (181710956565044) true = box5148_3_gram18_right := by decide +kernel

private def box5148_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram18_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2))).map Grid.toRows)
private def box5148_3_gram19_run0 : Option (Grid 12) := box5148_3_gram19_run0Rows.map Grid.ofRows
private theorem box5148_3_gram19_run0_eq : (box5148_3_gram18_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2)) = box5148_3_gram19_run0 := by decide +kernel

private theorem box5148_3_gram19_run : box5148_3_gram18_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2) = box5148_3_gram19_run0 :=
  box5148_3_gram19_run0_eq

def box5148_3_gram19 : Tree 12 := .close 7 0xa53253a753a25362758085a265a2
private theorem box5148_3_gram19_checked : box5148_3_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram19_run (by decide +kernel)

private def box5148_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram18_right.bind (run row5148Orientation.signs 8 0x2063605353a25062a352653253a7508785a353a25362758085a265a2a652a632))).map Grid.toRows)
private def box5148_3_gram20_run0 : Option (Grid 12) := box5148_3_gram20_run0Rows.map Grid.ofRows
private theorem box5148_3_gram20_run0_eq : (box5148_3_gram18_right.bind (run row5148Orientation.signs 8 0x2063605353a25062a352653253a7508785a353a25362758085a265a2a652a632)) = box5148_3_gram20_run0 := by decide +kernel

private def box5148_3_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram20_run0.bind (run row5148Orientation.signs 8 0x2063605353a25062a352653253a75087))).map Grid.toRows)
private def box5148_3_gram20_run8 : Option (Grid 12) := box5148_3_gram20_run8Rows.map Grid.ofRows
private theorem box5148_3_gram20_run8_eq : (box5148_3_gram20_run0.bind (run row5148Orientation.signs 8 0x2063605353a25062a352653253a75087)) = box5148_3_gram20_run8 := by decide +kernel

private theorem box5148_3_gram20_run : box5148_3_gram18_right.bind (run row5148Orientation.signs 16 0x2063605353a25062a352653253a7508785a353a25362758085a265a2a652a632) = box5148_3_gram20_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0x2063605353a25062a352653253a7508785a353a25362758085a265a2a652a632 box5148_3_gram20_run0_eq (box5148_3_gram20_run8_eq)

def box5148_3_gram20 : Tree 12 := .close 16 0x2063605353a25062a352653253a7508785a353a25362758085a265a2a652a632
private theorem box5148_3_gram20_checked : box5148_3_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box5148_3_gram20_run (by decide +kernel)

def box5148_3_gram18 : Tree 12 := .split 5 0x506265a253a787a3a683 2 10 (181710956565044) box5148_3_gram19 box5148_3_gram20
private theorem box5148_3_gram18_checked : box5148_3_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box5148_3_gram18_run box5148_3_gram18_left_eq box5148_3_gram18_right_eq box5148_3_gram19_checked box5148_3_gram20_checked

def box5148_3_gram16 : Tree 12 := .split 12 0x4210806232612130826385a2603232616130213082636032 3 10 (-109918985863968) box5148_3_gram17 box5148_3_gram18
private theorem box5148_3_gram16_checked : box5148_3_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box5148_3_gram16_run box5148_3_gram16_left_eq box5148_3_gram16_right_eq box5148_3_gram17_checked box5148_3_gram18_checked

private def box5148_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram15_right.bind (run row5148Orientation.signs 8 0x403180624381826381626132603221303210826321303210213032102130))).map Grid.toRows)
private def box5148_3_gram21_run0 : Option (Grid 12) := box5148_3_gram21_run0Rows.map Grid.ofRows
private theorem box5148_3_gram21_run0_eq : (box5148_3_gram15_right.bind (run row5148Orientation.signs 8 0x403180624381826381626132603221303210826321303210213032102130)) = box5148_3_gram21_run0 := by decide +kernel

private def box5148_3_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram21_run0.bind (run row5148Orientation.signs 7 0x4031806243818263816261326032))).map Grid.toRows)
private def box5148_3_gram21_run8 : Option (Grid 12) := box5148_3_gram21_run8Rows.map Grid.ofRows
private theorem box5148_3_gram21_run8_eq : (box5148_3_gram21_run0.bind (run row5148Orientation.signs 7 0x4031806243818263816261326032)) = box5148_3_gram21_run8 := by decide +kernel

private theorem box5148_3_gram21_run : box5148_3_gram15_right.bind (run row5148Orientation.signs 15 0x403180624381826381626132603221303210826321303210213032102130) = box5148_3_gram21_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x403180624381826381626132603221303210826321303210213032102130 box5148_3_gram21_run0_eq (box5148_3_gram21_run8_eq)

private def box5148_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram21_run8 0 0 3 10 (-109918985863968) false).map Grid.toRows)
private def box5148_3_gram21_left : Option (Grid 12) := box5148_3_gram21_leftRows.map Grid.ofRows
private theorem box5148_3_gram21_left_eq : splitChild? row5148Orientation.signs box5148_3_gram21_run8 0 0 3 10 (-109918985863968) false = box5148_3_gram21_left := by decide +kernel

private def box5148_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram21_run8 0 0 3 10 (-109918985863968) true).map Grid.toRows)
private def box5148_3_gram21_right : Option (Grid 12) := box5148_3_gram21_rightRows.map Grid.ofRows
private theorem box5148_3_gram21_right_eq : splitChild? row5148Orientation.signs box5148_3_gram21_run8 0 0 3 10 (-109918985863968) true = box5148_3_gram21_right := by decide +kernel

private def box5148_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram21_left.bind (run row5148Orientation.signs 8 0x1043438240328241324143214230428382438143816240314321423042a8a48340314321423042a8a38787a3a48382634031432142a883a7a38787a382a3a4834210))).map Grid.toRows)
private def box5148_3_gram22_run0 : Option (Grid 12) := box5148_3_gram22_run0Rows.map Grid.ofRows
private theorem box5148_3_gram22_run0_eq : (box5148_3_gram21_left.bind (run row5148Orientation.signs 8 0x1043438240328241324143214230428382438143816240314321423042a8a48340314321423042a8a38787a3a48382634031432142a883a7a38787a382a3a4834210)) = box5148_3_gram22_run0 := by decide +kernel

private def box5148_3_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram22_run0.bind (run row5148Orientation.signs 8 0x1043438240328241324143214230428382438143816240314321423042a8a48340314321423042a8a38787a3a48382634031))).map Grid.toRows)
private def box5148_3_gram22_run8 : Option (Grid 12) := box5148_3_gram22_run8Rows.map Grid.ofRows
private theorem box5148_3_gram22_run8_eq : (box5148_3_gram22_run0.bind (run row5148Orientation.signs 8 0x1043438240328241324143214230428382438143816240314321423042a8a48340314321423042a8a38787a3a48382634031)) = box5148_3_gram22_run8 := by decide +kernel

private def box5148_3_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram22_run8.bind (run row5148Orientation.signs 8 0x1043438240328241324143214230428382438143816240314321423042a8a4834031))).map Grid.toRows)
private def box5148_3_gram22_run16 : Option (Grid 12) := box5148_3_gram22_run16Rows.map Grid.ofRows
private theorem box5148_3_gram22_run16_eq : (box5148_3_gram22_run8.bind (run row5148Orientation.signs 8 0x1043438240328241324143214230428382438143816240314321423042a8a4834031)) = box5148_3_gram22_run16 := by decide +kernel

private def box5148_3_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram22_run16.bind (run row5148Orientation.signs 8 0x104343824032824132414321423042838243))).map Grid.toRows)
private def box5148_3_gram22_run24 : Option (Grid 12) := box5148_3_gram22_run24Rows.map Grid.ofRows
private theorem box5148_3_gram22_run24_eq : (box5148_3_gram22_run16.bind (run row5148Orientation.signs 8 0x104343824032824132414321423042838243)) = box5148_3_gram22_run24 := by decide +kernel

private def box5148_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram22_run24.bind (run row5148Orientation.signs 1 0x1043))).map Grid.toRows)
private def box5148_3_gram22_run32 : Option (Grid 12) := box5148_3_gram22_run32Rows.map Grid.ofRows
private theorem box5148_3_gram22_run32_eq : (box5148_3_gram22_run24.bind (run row5148Orientation.signs 1 0x1043)) = box5148_3_gram22_run32 := by decide +kernel

private theorem box5148_3_gram22_run : box5148_3_gram21_left.bind (run row5148Orientation.signs 33 0x1043438240328241324143214230428382438143816240314321423042a8a48340314321423042a8a38787a3a48382634031432142a883a7a38787a382a3a4834210) = box5148_3_gram22_run32 :=
  run_from_eq row5148Orientation.signs 8 25 0x1043438240328241324143214230428382438143816240314321423042a8a48340314321423042a8a38787a3a48382634031432142a883a7a38787a382a3a4834210 box5148_3_gram22_run0_eq (run_from_eq row5148Orientation.signs 8 17 0x1043438240328241324143214230428382438143816240314321423042a8a48340314321423042a8a38787a3a48382634031 box5148_3_gram22_run8_eq (run_from_eq row5148Orientation.signs 8 9 0x1043438240328241324143214230428382438143816240314321423042a8a4834031 box5148_3_gram22_run16_eq (run_from_eq row5148Orientation.signs 8 1 0x104343824032824132414321423042838243 box5148_3_gram22_run24_eq (box5148_3_gram22_run32_eq))))

def box5148_3_gram22 : Tree 12 := .close 33 0x1043438240328241324143214230428382438143816240314321423042a8a48340314321423042a8a38787a3a48382634031432142a883a7a38787a382a3a4834210
private theorem box5148_3_gram22_checked : box5148_3_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram22_run (by decide +kernel)

private def box5148_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram21_right.bind (run row5148Orientation.signs 5 0x506265a287a3a6834210))).map Grid.toRows)
private def box5148_3_gram23_run0 : Option (Grid 12) := box5148_3_gram23_run0Rows.map Grid.ofRows
private theorem box5148_3_gram23_run0_eq : (box5148_3_gram21_right.bind (run row5148Orientation.signs 5 0x506265a287a3a6834210)) = box5148_3_gram23_run0 := by decide +kernel

private theorem box5148_3_gram23_run : box5148_3_gram21_right.bind (run row5148Orientation.signs 5 0x506265a287a3a6834210) = box5148_3_gram23_run0 :=
  box5148_3_gram23_run0_eq

private def box5148_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram23_run0 0 0 2 10 (181710956565044) false).map Grid.toRows)
private def box5148_3_gram23_left : Option (Grid 12) := box5148_3_gram23_leftRows.map Grid.ofRows
private theorem box5148_3_gram23_left_eq : splitChild? row5148Orientation.signs box5148_3_gram23_run0 0 0 2 10 (181710956565044) false = box5148_3_gram23_left := by decide +kernel

private def box5148_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram23_run0 0 0 2 10 (181710956565044) true).map Grid.toRows)
private def box5148_3_gram23_right : Option (Grid 12) := box5148_3_gram23_rightRows.map Grid.ofRows
private theorem box5148_3_gram23_right_eq : splitChild? row5148Orientation.signs box5148_3_gram23_run0 0 0 2 10 (181710956565044) true = box5148_3_gram23_right := by decide +kernel

private def box5148_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram23_left.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a483a431403143214230a1324031432142a8a162))).map Grid.toRows)
private def box5148_3_gram24_run0 : Option (Grid 12) := box5148_3_gram24_run0Rows.map Grid.ofRows
private theorem box5148_3_gram24_run0_eq : (box5148_3_gram23_left.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a483a431403143214230a1324031432142a8a162)) = box5148_3_gram24_run0 := by decide +kernel

private def box5148_3_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram24_run0.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a483a431))).map Grid.toRows)
private def box5148_3_gram24_run8 : Option (Grid 12) := box5148_3_gram24_run8Rows.map Grid.ofRows
private theorem box5148_3_gram24_run8_eq : (box5148_3_gram24_run0.bind (run row5148Orientation.signs 8 0x432042a3a48340314321423042a8a483a431)) = box5148_3_gram24_run8 := by decide +kernel

private def box5148_3_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram24_run8.bind (run row5148Orientation.signs 1 0x4320))).map Grid.toRows)
private def box5148_3_gram24_run16 : Option (Grid 12) := box5148_3_gram24_run16Rows.map Grid.ofRows
private theorem box5148_3_gram24_run16_eq : (box5148_3_gram24_run8.bind (run row5148Orientation.signs 1 0x4320)) = box5148_3_gram24_run16 := by decide +kernel

private theorem box5148_3_gram24_run : box5148_3_gram23_left.bind (run row5148Orientation.signs 17 0x432042a3a48340314321423042a8a483a431403143214230a1324031432142a8a162) = box5148_3_gram24_run16 :=
  run_from_eq row5148Orientation.signs 8 9 0x432042a3a48340314321423042a8a483a431403143214230a1324031432142a8a162 box5148_3_gram24_run0_eq (run_from_eq row5148Orientation.signs 8 1 0x432042a3a48340314321423042a8a483a431 box5148_3_gram24_run8_eq (box5148_3_gram24_run16_eq))

def box5148_3_gram24 : Tree 12 := .close 17 0x432042a3a48340314321423042a8a483a431403143214230a1324031432142a8a162
private theorem box5148_3_gram24_checked : box5148_3_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram24_run (by decide +kernel)

private def box5148_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram23_right.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483403143214230421053a75362506240314321758042a885a265a2a062a652a632))).map Grid.toRows)
private def box5148_3_gram25_run0 : Option (Grid 12) := box5148_3_gram25_run0Rows.map Grid.ofRows
private theorem box5148_3_gram25_run0_eq : (box5148_3_gram23_right.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483403143214230421053a75362506240314321758042a885a265a2a062a652a632)) = box5148_3_gram25_run0 := by decide +kernel

private def box5148_3_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram25_run0.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483403143214230421053a7536250624031))).map Grid.toRows)
private def box5148_3_gram25_run8 : Option (Grid 12) := box5148_3_gram25_run8Rows.map Grid.ofRows
private theorem box5148_3_gram25_run8_eq : (box5148_3_gram25_run0.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483403143214230421053a7536250624031)) = box5148_3_gram25_run8 := by decide +kernel

private def box5148_3_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram25_run8.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483))).map Grid.toRows)
private def box5148_3_gram25_run16 : Option (Grid 12) := box5148_3_gram25_run16Rows.map Grid.ofRows
private theorem box5148_3_gram25_run16_eq : (box5148_3_gram25_run8.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483)) = box5148_3_gram25_run16 := by decide +kernel

private def box5148_3_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram25_run16.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a8))).map Grid.toRows)
private def box5148_3_gram25_run24 : Option (Grid 12) := box5148_3_gram25_run24Rows.map Grid.ofRows
private theorem box5148_3_gram25_run24_eq : (box5148_3_gram25_run16.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a8)) = box5148_3_gram25_run24 := by decide +kernel

private def box5148_3_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram25_run24.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321))).map Grid.toRows)
private def box5148_3_gram25_run32 : Option (Grid 12) := box5148_3_gram25_run32Rows.map Grid.ofRows
private theorem box5148_3_gram25_run32_eq : (box5148_3_gram25_run24.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321)) = box5148_3_gram25_run32 := by decide +kernel

private def box5148_3_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram25_run32.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a28241403143214230))).map Grid.toRows)
private def box5148_3_gram25_run40 : Option (Grid 12) := box5148_3_gram25_run40Rows.map Grid.ofRows
private theorem box5148_3_gram25_run40_eq : (box5148_3_gram25_run32.bind (run row5148Orientation.signs 8 0x6152653251325320512053a750a77583a04385a28241403143214230)) = box5148_3_gram25_run40 := by decide +kernel

private def box5148_3_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram25_run40.bind (run row5148Orientation.signs 6 0x6152653251325320512053a7))).map Grid.toRows)
private def box5148_3_gram25_run48 : Option (Grid 12) := box5148_3_gram25_run48Rows.map Grid.ofRows
private theorem box5148_3_gram25_run48_eq : (box5148_3_gram25_run40.bind (run row5148Orientation.signs 6 0x6152653251325320512053a7)) = box5148_3_gram25_run48 := by decide +kernel

private theorem box5148_3_gram25_run : box5148_3_gram23_right.bind (run row5148Orientation.signs 54 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483403143214230421053a75362506240314321758042a885a265a2a062a652a632) = box5148_3_gram25_run48 :=
  run_from_eq row5148Orientation.signs 8 46 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483403143214230421053a75362506240314321758042a885a265a2a062a652a632 box5148_3_gram25_run0_eq (run_from_eq row5148Orientation.signs 8 38 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483403143214230421053a7536250624031 box5148_3_gram25_run8_eq (run_from_eq row5148Orientation.signs 8 30 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483 box5148_3_gram25_run16_eq (run_from_eq row5148Orientation.signs 8 22 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a8 box5148_3_gram25_run24_eq (run_from_eq row5148Orientation.signs 8 14 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321 box5148_3_gram25_run32_eq (run_from_eq row5148Orientation.signs 8 6 0x6152653251325320512053a750a77583a04385a28241403143214230 box5148_3_gram25_run40_eq (box5148_3_gram25_run48_eq))))))

def box5148_3_gram25 : Tree 12 := .close 54 0x6152653251325320512053a750a77583a04385a2824140314321423042a8a483824381438162824140314321423042a8a483814340314321423042a853a7a48343217580423042a885a3a483403143214230421053a75362506240314321758042a885a265a2a062a652a632
private theorem box5148_3_gram25_checked : box5148_3_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram23_right = true :=
  Tree.checkToFrom_close_eq box5148_3_gram25_run (by decide +kernel)

def box5148_3_gram23 : Tree 12 := .split 5 0x506265a287a3a6834210 2 10 (181710956565044) box5148_3_gram24 box5148_3_gram25
private theorem box5148_3_gram23_checked : box5148_3_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box5148_3_gram23_run box5148_3_gram23_left_eq box5148_3_gram23_right_eq box5148_3_gram24_checked box5148_3_gram25_checked

def box5148_3_gram21 : Tree 12 := .split 15 0x403180624381826381626132603221303210826321303210213032102130 3 10 (-109918985863968) box5148_3_gram22 box5148_3_gram23
private theorem box5148_3_gram21_checked : box5148_3_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box5148_3_gram21_run box5148_3_gram21_left_eq box5148_3_gram21_right_eq box5148_3_gram22_checked box5148_3_gram23_checked

def box5148_3_gram15 : Tree 12 := .split 6 0xa38787a3a38787a3a387a652 2 3 (78904284286297) box5148_3_gram16 box5148_3_gram21
private theorem box5148_3_gram15_checked : box5148_3_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_3_gram15_run box5148_3_gram15_left_eq box5148_3_gram15_right_eq box5148_3_gram16_checked box5148_3_gram21_checked

def box5148_3_gram9 : Tree 12 := .split 2 0xa483a163 2 10 (158156286363844) box5148_3_gram10 box5148_3_gram15
private theorem box5148_3_gram9_checked : box5148_3_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_3_gram9_run box5148_3_gram9_left_eq box5148_3_gram9_right_eq box5148_3_gram10_checked box5148_3_gram15_checked

private def box5148_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_3_gram26_run0 : Option (Grid 12) := box5148_3_gram26_run0Rows.map Grid.ofRows
private theorem box5148_3_gram26_run0_eq : (box5148_3_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_3_gram26_run0 := by decide +kernel

private theorem box5148_3_gram26_run : box5148_3_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_3_gram26_run0 :=
  box5148_3_gram26_run0_eq

private def box5148_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram26_run0 0 0 2 10 (158156286363844) false).map Grid.toRows)
private def box5148_3_gram26_left : Option (Grid 12) := box5148_3_gram26_leftRows.map Grid.ofRows
private theorem box5148_3_gram26_left_eq : splitChild? row5148Orientation.signs box5148_3_gram26_run0 0 0 2 10 (158156286363844) false = box5148_3_gram26_left := by decide +kernel

private def box5148_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram26_run0 0 0 2 10 (158156286363844) true).map Grid.toRows)
private def box5148_3_gram26_right : Option (Grid 12) := box5148_3_gram26_rightRows.map Grid.ofRows
private theorem box5148_3_gram26_right_eq : splitChild? row5148Orientation.signs box5148_3_gram26_run0 0 0 2 10 (158156286363844) true = box5148_3_gram26_right := by decide +kernel

private def box5148_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram26_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32))).map Grid.toRows)
private def box5148_3_gram27_run0 : Option (Grid 12) := box5148_3_gram27_run0Rows.map Grid.ofRows
private theorem box5148_3_gram27_run0_eq : (box5148_3_gram26_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32)) = box5148_3_gram27_run0 := by decide +kernel

private theorem box5148_3_gram27_run : box5148_3_gram26_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32) = box5148_3_gram27_run0 :=
  box5148_3_gram27_run0_eq

private def box5148_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram27_run0 0 0 2 3 (78904284286297) false).map Grid.toRows)
private def box5148_3_gram27_left : Option (Grid 12) := box5148_3_gram27_leftRows.map Grid.ofRows
private theorem box5148_3_gram27_left_eq : splitChild? row5148Orientation.signs box5148_3_gram27_run0 0 0 2 3 (78904284286297) false = box5148_3_gram27_left := by decide +kernel

private def box5148_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram27_run0 0 0 2 3 (78904284286297) true).map Grid.toRows)
private def box5148_3_gram27_right : Option (Grid 12) := box5148_3_gram27_rightRows.map Grid.ofRows
private theorem box5148_3_gram27_right_eq : splitChild? row5148Orientation.signs box5148_3_gram27_run0 0 0 2 3 (78904284286297) true = box5148_3_gram27_right := by decide +kernel

private def box5148_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram27_left.bind (run row5148Orientation.signs 3 0x32a882a38263))).map Grid.toRows)
private def box5148_3_gram28_run0 : Option (Grid 12) := box5148_3_gram28_run0Rows.map Grid.ofRows
private theorem box5148_3_gram28_run0_eq : (box5148_3_gram27_left.bind (run row5148Orientation.signs 3 0x32a882a38263)) = box5148_3_gram28_run0 := by decide +kernel

private theorem box5148_3_gram28_run : box5148_3_gram27_left.bind (run row5148Orientation.signs 3 0x32a882a38263) = box5148_3_gram28_run0 :=
  box5148_3_gram28_run0_eq

def box5148_3_gram28 : Tree 12 := .close 3 0x32a882a38263
private theorem box5148_3_gram28_checked : box5148_3_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram27_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram28_run (by decide +kernel)

private def box5148_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram27_right.bind (run row5148Orientation.signs 8 0xa320a0b7b063b362ba32a03260323210b3622130))).map Grid.toRows)
private def box5148_3_gram29_run0 : Option (Grid 12) := box5148_3_gram29_run0Rows.map Grid.ofRows
private theorem box5148_3_gram29_run0_eq : (box5148_3_gram27_right.bind (run row5148Orientation.signs 8 0xa320a0b7b063b362ba32a03260323210b3622130)) = box5148_3_gram29_run0 := by decide +kernel

private def box5148_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram29_run0.bind (run row5148Orientation.signs 2 0xa320a0b7))).map Grid.toRows)
private def box5148_3_gram29_run8 : Option (Grid 12) := box5148_3_gram29_run8Rows.map Grid.ofRows
private theorem box5148_3_gram29_run8_eq : (box5148_3_gram29_run0.bind (run row5148Orientation.signs 2 0xa320a0b7)) = box5148_3_gram29_run8 := by decide +kernel

private theorem box5148_3_gram29_run : box5148_3_gram27_right.bind (run row5148Orientation.signs 10 0xa320a0b7b063b362ba32a03260323210b3622130) = box5148_3_gram29_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xa320a0b7b063b362ba32a03260323210b3622130 box5148_3_gram29_run0_eq (box5148_3_gram29_run8_eq)

def box5148_3_gram29 : Tree 12 := .close 10 0xa320a0b7b063b362ba32a03260323210b3622130
private theorem box5148_3_gram29_checked : box5148_3_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box5148_3_gram29_run (by decide +kernel)

def box5148_3_gram27 : Tree 12 := .split 3 0xa062a6b2ba32 2 3 (78904284286297) box5148_3_gram28 box5148_3_gram29
private theorem box5148_3_gram27_checked : box5148_3_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram26_left = true :=
  Tree.checkToFrom_split_eq box5148_3_gram27_run box5148_3_gram27_left_eq box5148_3_gram27_right_eq box5148_3_gram28_checked box5148_3_gram29_checked

private theorem box5148_3_gram30_run : box5148_3_gram26_right.bind (run row5148Orientation.signs 0 0x0) = box5148_3_gram26_right :=
  run_from_zero row5148Orientation.signs 0 box5148_3_gram26_right

private def box5148_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram26_right 0 0 2 3 (78904284286297) false).map Grid.toRows)
private def box5148_3_gram30_left : Option (Grid 12) := box5148_3_gram30_leftRows.map Grid.ofRows
private theorem box5148_3_gram30_left_eq : splitChild? row5148Orientation.signs box5148_3_gram26_right 0 0 2 3 (78904284286297) false = box5148_3_gram30_left := by decide +kernel

private def box5148_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram26_right 0 0 2 3 (78904284286297) true).map Grid.toRows)
private def box5148_3_gram30_right : Option (Grid 12) := box5148_3_gram30_rightRows.map Grid.ofRows
private theorem box5148_3_gram30_right_eq : splitChild? row5148Orientation.signs box5148_3_gram26_right 0 0 2 3 (78904284286297) true = box5148_3_gram30_right := by decide +kernel

private def box5148_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram30_left.bind (run row5148Orientation.signs 6 0x3261613021308263b3626032))).map Grid.toRows)
private def box5148_3_gram31_run0 : Option (Grid 12) := box5148_3_gram31_run0Rows.map Grid.ofRows
private theorem box5148_3_gram31_run0_eq : (box5148_3_gram30_left.bind (run row5148Orientation.signs 6 0x3261613021308263b3626032)) = box5148_3_gram31_run0 := by decide +kernel

private theorem box5148_3_gram31_run : box5148_3_gram30_left.bind (run row5148Orientation.signs 6 0x3261613021308263b3626032) = box5148_3_gram31_run0 :=
  box5148_3_gram31_run0_eq

private def box5148_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram31_run0 0 0 3 10 (-48612783411230) false).map Grid.toRows)
private def box5148_3_gram31_left : Option (Grid 12) := box5148_3_gram31_leftRows.map Grid.ofRows
private theorem box5148_3_gram31_left_eq : splitChild? row5148Orientation.signs box5148_3_gram31_run0 0 0 3 10 (-48612783411230) false = box5148_3_gram31_left := by decide +kernel

private def box5148_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram31_run0 0 0 3 10 (-48612783411230) true).map Grid.toRows)
private def box5148_3_gram31_right : Option (Grid 12) := box5148_3_gram31_rightRows.map Grid.ofRows
private theorem box5148_3_gram31_right_eq : splitChild? row5148Orientation.signs box5148_3_gram31_run0 0 0 3 10 (-48612783411230) true = box5148_3_gram31_right := by decide +kernel

private def box5148_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram31_left.bind (run row5148Orientation.signs 8 0xb0a8ba32b832b3a783b6ba32b832b3a7ba32))).map Grid.toRows)
private def box5148_3_gram32_run0 : Option (Grid 12) := box5148_3_gram32_run0Rows.map Grid.ofRows
private theorem box5148_3_gram32_run0_eq : (box5148_3_gram31_left.bind (run row5148Orientation.signs 8 0xb0a8ba32b832b3a783b6ba32b832b3a7ba32)) = box5148_3_gram32_run0 := by decide +kernel

private def box5148_3_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram32_run0.bind (run row5148Orientation.signs 1 0xb0a8))).map Grid.toRows)
private def box5148_3_gram32_run8 : Option (Grid 12) := box5148_3_gram32_run8Rows.map Grid.ofRows
private theorem box5148_3_gram32_run8_eq : (box5148_3_gram32_run0.bind (run row5148Orientation.signs 1 0xb0a8)) = box5148_3_gram32_run8 := by decide +kernel

private theorem box5148_3_gram32_run : box5148_3_gram31_left.bind (run row5148Orientation.signs 9 0xb0a8ba32b832b3a783b6ba32b832b3a7ba32) = box5148_3_gram32_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xb0a8ba32b832b3a783b6ba32b832b3a7ba32 box5148_3_gram32_run0_eq (box5148_3_gram32_run8_eq)

def box5148_3_gram32 : Tree 12 := .close 9 0xb0a8ba32b832b3a783b6ba32b832b3a7ba32
private theorem box5148_3_gram32_checked : box5148_3_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram32_run (by decide +kernel)

private def box5148_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram31_right.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_3_gram33_run0 : Option (Grid 12) := box5148_3_gram33_run0Rows.map Grid.ofRows
private theorem box5148_3_gram33_run0_eq : (box5148_3_gram31_right.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_3_gram33_run0 := by decide +kernel

private theorem box5148_3_gram33_run : box5148_3_gram31_right.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_3_gram33_run0 :=
  box5148_3_gram33_run0_eq

def box5148_3_gram33 : Tree 12 := .close 2 0x328682a3
private theorem box5148_3_gram33_checked : box5148_3_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box5148_3_gram33_run (by decide +kernel)

def box5148_3_gram31 : Tree 12 := .split 6 0x3261613021308263b3626032 3 10 (-48612783411230) box5148_3_gram32 box5148_3_gram33
private theorem box5148_3_gram31_checked : box5148_3_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram30_left = true :=
  Tree.checkToFrom_split_eq box5148_3_gram31_run box5148_3_gram31_left_eq box5148_3_gram31_right_eq box5148_3_gram32_checked box5148_3_gram33_checked

private def box5148_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram30_right.bind (run row5148Orientation.signs 8 0x438140318162806243818263b3623210a183816261326032213032108263213032102130))).map Grid.toRows)
private def box5148_3_gram34_run0 : Option (Grid 12) := box5148_3_gram34_run0Rows.map Grid.ofRows
private theorem box5148_3_gram34_run0_eq : (box5148_3_gram30_right.bind (run row5148Orientation.signs 8 0x438140318162806243818263b3623210a183816261326032213032108263213032102130)) = box5148_3_gram34_run0 := by decide +kernel

private def box5148_3_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram34_run0.bind (run row5148Orientation.signs 8 0x438140318162806243818263b3623210a1838162))).map Grid.toRows)
private def box5148_3_gram34_run8 : Option (Grid 12) := box5148_3_gram34_run8Rows.map Grid.ofRows
private theorem box5148_3_gram34_run8_eq : (box5148_3_gram34_run0.bind (run row5148Orientation.signs 8 0x438140318162806243818263b3623210a1838162)) = box5148_3_gram34_run8 := by decide +kernel

private def box5148_3_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram34_run8.bind (run row5148Orientation.signs 2 0x43814031))).map Grid.toRows)
private def box5148_3_gram34_run16 : Option (Grid 12) := box5148_3_gram34_run16Rows.map Grid.ofRows
private theorem box5148_3_gram34_run16_eq : (box5148_3_gram34_run8.bind (run row5148Orientation.signs 2 0x43814031)) = box5148_3_gram34_run16 := by decide +kernel

private theorem box5148_3_gram34_run : box5148_3_gram30_right.bind (run row5148Orientation.signs 18 0x438140318162806243818263b3623210a183816261326032213032108263213032102130) = box5148_3_gram34_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0x438140318162806243818263b3623210a183816261326032213032108263213032102130 box5148_3_gram34_run0_eq (run_from_eq row5148Orientation.signs 8 2 0x438140318162806243818263b3623210a1838162 box5148_3_gram34_run8_eq (box5148_3_gram34_run16_eq))

private def box5148_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram34_run16 0 0 3 10 (-48612783411230) false).map Grid.toRows)
private def box5148_3_gram34_left : Option (Grid 12) := box5148_3_gram34_leftRows.map Grid.ofRows
private theorem box5148_3_gram34_left_eq : splitChild? row5148Orientation.signs box5148_3_gram34_run16 0 0 3 10 (-48612783411230) false = box5148_3_gram34_left := by decide +kernel

private def box5148_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram34_run16 0 0 3 10 (-48612783411230) true).map Grid.toRows)
private def box5148_3_gram34_right : Option (Grid 12) := box5148_3_gram34_rightRows.map Grid.ofRows
private theorem box5148_3_gram34_right_eq : splitChild? row5148Orientation.signs box5148_3_gram34_run16 0 0 3 10 (-48612783411230) true = box5148_3_gram34_right := by decide +kernel

private def box5148_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram34_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_3_gram35_run0 : Option (Grid 12) := box5148_3_gram35_run0Rows.map Grid.ofRows
private theorem box5148_3_gram35_run0_eq : (box5148_3_gram34_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_3_gram35_run0 := by decide +kernel

private theorem box5148_3_gram35_run : box5148_3_gram34_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_3_gram35_run0 :=
  box5148_3_gram35_run0_eq

private def box5148_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram35_run0 0 0 2 10 (181710956565044) false).map Grid.toRows)
private def box5148_3_gram35_left : Option (Grid 12) := box5148_3_gram35_leftRows.map Grid.ofRows
private theorem box5148_3_gram35_left_eq : splitChild? row5148Orientation.signs box5148_3_gram35_run0 0 0 2 10 (181710956565044) false = box5148_3_gram35_left := by decide +kernel

private def box5148_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram35_run0 0 0 2 10 (181710956565044) true).map Grid.toRows)
private def box5148_3_gram35_right : Option (Grid 12) := box5148_3_gram35_rightRows.map Grid.ofRows
private theorem box5148_3_gram35_right_eq : splitChild? row5148Orientation.signs box5148_3_gram35_run0 0 0 2 10 (181710956565044) true = box5148_3_gram35_right := by decide +kernel

private def box5148_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram35_left.bind (run row5148Orientation.signs 6 0xba82ba32b832b3a782a3ba32))).map Grid.toRows)
private def box5148_3_gram36_run0 : Option (Grid 12) := box5148_3_gram36_run0Rows.map Grid.ofRows
private theorem box5148_3_gram36_run0_eq : (box5148_3_gram35_left.bind (run row5148Orientation.signs 6 0xba82ba32b832b3a782a3ba32)) = box5148_3_gram36_run0 := by decide +kernel

private theorem box5148_3_gram36_run : box5148_3_gram35_left.bind (run row5148Orientation.signs 6 0xba82ba32b832b3a782a3ba32) = box5148_3_gram36_run0 :=
  box5148_3_gram36_run0_eq

def box5148_3_gram36 : Tree 12 := .close 6 0xba82ba32b832b3a782a3ba32
private theorem box5148_3_gram36_checked : box5148_3_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram36_run (by decide +kernel)

private def box5148_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram35_right.bind (run row5148Orientation.signs 8 0xa53253a7758085a353a25362506285a265a2a652))).map Grid.toRows)
private def box5148_3_gram37_run0 : Option (Grid 12) := box5148_3_gram37_run0Rows.map Grid.ofRows
private theorem box5148_3_gram37_run0_eq : (box5148_3_gram35_right.bind (run row5148Orientation.signs 8 0xa53253a7758085a353a25362506285a265a2a652)) = box5148_3_gram37_run0 := by decide +kernel

private def box5148_3_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram37_run0.bind (run row5148Orientation.signs 2 0xa53253a7))).map Grid.toRows)
private def box5148_3_gram37_run8 : Option (Grid 12) := box5148_3_gram37_run8Rows.map Grid.ofRows
private theorem box5148_3_gram37_run8_eq : (box5148_3_gram37_run0.bind (run row5148Orientation.signs 2 0xa53253a7)) = box5148_3_gram37_run8 := by decide +kernel

private theorem box5148_3_gram37_run : box5148_3_gram35_right.bind (run row5148Orientation.signs 10 0xa53253a7758085a353a25362506285a265a2a652) = box5148_3_gram37_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xa53253a7758085a353a25362506285a265a2a652 box5148_3_gram37_run0_eq (box5148_3_gram37_run8_eq)

def box5148_3_gram37 : Tree 12 := .close 10 0xa53253a7758085a353a25362506285a265a2a652
private theorem box5148_3_gram37_checked : box5148_3_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram35_right = true :=
  Tree.checkToFrom_close_eq box5148_3_gram37_run (by decide +kernel)

def box5148_3_gram35 : Tree 12 := .split 1 0x87a3 2 10 (181710956565044) box5148_3_gram36 box5148_3_gram37
private theorem box5148_3_gram35_checked : box5148_3_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box5148_3_gram35_run box5148_3_gram35_left_eq box5148_3_gram35_right_eq box5148_3_gram36_checked box5148_3_gram37_checked

private def box5148_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram34_right.bind (run row5148Orientation.signs 2 0xa4834210))).map Grid.toRows)
private def box5148_3_gram38_run0 : Option (Grid 12) := box5148_3_gram38_run0Rows.map Grid.ofRows
private theorem box5148_3_gram38_run0_eq : (box5148_3_gram34_right.bind (run row5148Orientation.signs 2 0xa4834210)) = box5148_3_gram38_run0 := by decide +kernel

private theorem box5148_3_gram38_run : box5148_3_gram34_right.bind (run row5148Orientation.signs 2 0xa4834210) = box5148_3_gram38_run0 :=
  box5148_3_gram38_run0_eq

private def box5148_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram38_run0 0 0 2 10 (181710956565044) false).map Grid.toRows)
private def box5148_3_gram38_left : Option (Grid 12) := box5148_3_gram38_leftRows.map Grid.ofRows
private theorem box5148_3_gram38_left_eq : splitChild? row5148Orientation.signs box5148_3_gram38_run0 0 0 2 10 (181710956565044) false = box5148_3_gram38_left := by decide +kernel

private def box5148_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_3_gram38_run0 0 0 2 10 (181710956565044) true).map Grid.toRows)
private def box5148_3_gram38_right : Option (Grid 12) := box5148_3_gram38_rightRows.map Grid.ofRows
private theorem box5148_3_gram38_right_eq : splitChild? row5148Orientation.signs box5148_3_gram38_run0 0 0 2 10 (181710956565044) true = box5148_3_gram38_right := by decide +kernel

private def box5148_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram38_left.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_3_gram39_run0 : Option (Grid 12) := box5148_3_gram39_run0Rows.map Grid.ofRows
private theorem box5148_3_gram39_run0_eq : (box5148_3_gram38_left.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_3_gram39_run0 := by decide +kernel

private theorem box5148_3_gram39_run : box5148_3_gram38_left.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_3_gram39_run0 :=
  box5148_3_gram39_run0_eq

def box5148_3_gram39 : Tree 12 := .close 2 0x328682a3
private theorem box5148_3_gram39_checked : box5148_3_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box5148_3_gram39_run (by decide +kernel)

private def box5148_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram38_right.bind (run row5148Orientation.signs 8 0x108440a3a48381438132a0328032a4314031432142a882a3a162a062a652))).map Grid.toRows)
private def box5148_3_gram40_run0 : Option (Grid 12) := box5148_3_gram40_run0Rows.map Grid.ofRows
private theorem box5148_3_gram40_run0_eq : (box5148_3_gram38_right.bind (run row5148Orientation.signs 8 0x108440a3a48381438132a0328032a4314031432142a882a3a162a062a652)) = box5148_3_gram40_run0 := by decide +kernel

private def box5148_3_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_3_gram40_run0.bind (run row5148Orientation.signs 7 0x108440a3a48381438132a0328032))).map Grid.toRows)
private def box5148_3_gram40_run8 : Option (Grid 12) := box5148_3_gram40_run8Rows.map Grid.ofRows
private theorem box5148_3_gram40_run8_eq : (box5148_3_gram40_run0.bind (run row5148Orientation.signs 7 0x108440a3a48381438132a0328032)) = box5148_3_gram40_run8 := by decide +kernel

private theorem box5148_3_gram40_run : box5148_3_gram38_right.bind (run row5148Orientation.signs 15 0x108440a3a48381438132a0328032a4314031432142a882a3a162a062a652) = box5148_3_gram40_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x108440a3a48381438132a0328032a4314031432142a882a3a162a062a652 box5148_3_gram40_run0_eq (box5148_3_gram40_run8_eq)

def box5148_3_gram40 : Tree 12 := .close 15 0x108440a3a48381438132a0328032a4314031432142a882a3a162a062a652
private theorem box5148_3_gram40_checked : box5148_3_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box5148_3_gram40_run (by decide +kernel)

def box5148_3_gram38 : Tree 12 := .split 2 0xa4834210 2 10 (181710956565044) box5148_3_gram39 box5148_3_gram40
private theorem box5148_3_gram38_checked : box5148_3_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box5148_3_gram38_run box5148_3_gram38_left_eq box5148_3_gram38_right_eq box5148_3_gram39_checked box5148_3_gram40_checked

def box5148_3_gram34 : Tree 12 := .split 18 0x438140318162806243818263b3623210a183816261326032213032108263213032102130 3 10 (-48612783411230) box5148_3_gram35 box5148_3_gram38
private theorem box5148_3_gram34_checked : box5148_3_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram30_right = true :=
  Tree.checkToFrom_split_eq box5148_3_gram34_run box5148_3_gram34_left_eq box5148_3_gram34_right_eq box5148_3_gram35_checked box5148_3_gram38_checked

def box5148_3_gram30 : Tree 12 := .split 0 0x0 2 3 (78904284286297) box5148_3_gram31 box5148_3_gram34
private theorem box5148_3_gram30_checked : box5148_3_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram26_right = true :=
  Tree.checkToFrom_split_eq box5148_3_gram30_run box5148_3_gram30_left_eq box5148_3_gram30_right_eq box5148_3_gram31_checked box5148_3_gram34_checked

def box5148_3_gram26 : Tree 12 := .split 2 0x53a7a073 2 10 (158156286363844) box5148_3_gram27 box5148_3_gram30
private theorem box5148_3_gram26_checked : box5148_3_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_3_gram26_run box5148_3_gram26_left_eq box5148_3_gram26_right_eq box5148_3_gram27_checked box5148_3_gram30_checked

def box5148_3_gram8 : Tree 12 := .split 12 0x321060322130321032612130321032612130326121303210 3 10 (-80397301665817) box5148_3_gram9 box5148_3_gram26
private theorem box5148_3_gram8_checked : box5148_3_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_3_gram8_run box5148_3_gram8_left_eq box5148_3_gram8_right_eq box5148_3_gram9_checked box5148_3_gram26_checked

def box5148_3_gram0 : Tree 12 := .split 8 0x32614031213032104381326121303210 2 10 (111046945961443) box5148_3_gram1 box5148_3_gram8
private theorem box5148_3_gram0_checked : box5148_3_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_3_start = true :=
  Tree.checkToFrom_split_eq box5148_3_gram0_run box5148_3_gram0_left_eq box5148_3_gram0_right_eq box5148_3_gram1_checked box5148_3_gram8_checked

def box5148_3 : CoherenceTree 12 := .box box5148_3_gram0

theorem box5148_3_checked : box5148_3.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box5148_3_gram0)
    box5148_3_start_eq box5148_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
