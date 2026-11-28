module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5148_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box5148_4_start : Option (Grid 12) := box5148_4_startRows.map Grid.ofRows
private theorem box5148_4_start_eq : (some (angleStart row5148Pattern row5148Cuts (205265626766245, 205635062673177))) = box5148_4_start := by decide +kernel

private def box5148_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_start.bind (run row5148Orientation.signs 3 0x438132612130))).map Grid.toRows)
private def box5148_4_gram0_run0 : Option (Grid 12) := box5148_4_gram0_run0Rows.map Grid.ofRows
private theorem box5148_4_gram0_run0_eq : (box5148_4_start.bind (run row5148Orientation.signs 3 0x438132612130)) = box5148_4_gram0_run0 := by decide +kernel

private theorem box5148_4_gram0_run : box5148_4_start.bind (run row5148Orientation.signs 3 0x438132612130) = box5148_4_gram0_run0 :=
  box5148_4_gram0_run0_eq

private def box5148_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram0_run0 0 0 2 10 (111770001300543) false).map Grid.toRows)
private def box5148_4_gram0_left : Option (Grid 12) := box5148_4_gram0_leftRows.map Grid.ofRows
private theorem box5148_4_gram0_left_eq : splitChild? row5148Orientation.signs box5148_4_gram0_run0 0 0 2 10 (111770001300543) false = box5148_4_gram0_left := by decide +kernel

private def box5148_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram0_run0 0 0 2 10 (111770001300543) true).map Grid.toRows)
private def box5148_4_gram0_right : Option (Grid 12) := box5148_4_gram0_rightRows.map Grid.ofRows
private theorem box5148_4_gram0_right_eq : splitChild? row5148Orientation.signs box5148_4_gram0_run0 0 0 2 10 (111770001300543) true = box5148_4_gram0_right := by decide +kernel

private def box5148_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram0_left.bind (run row5148Orientation.signs 8 0x21303210213032103261213032106032326121303210326121303210))).map Grid.toRows)
private def box5148_4_gram1_run0 : Option (Grid 12) := box5148_4_gram1_run0Rows.map Grid.ofRows
private theorem box5148_4_gram1_run0_eq : (box5148_4_gram0_left.bind (run row5148Orientation.signs 8 0x21303210213032103261213032106032326121303210326121303210)) = box5148_4_gram1_run0 := by decide +kernel

private def box5148_4_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram1_run0.bind (run row5148Orientation.signs 6 0x213032102130321032612130))).map Grid.toRows)
private def box5148_4_gram1_run8 : Option (Grid 12) := box5148_4_gram1_run8Rows.map Grid.ofRows
private theorem box5148_4_gram1_run8_eq : (box5148_4_gram1_run0.bind (run row5148Orientation.signs 6 0x213032102130321032612130)) = box5148_4_gram1_run8 := by decide +kernel

private theorem box5148_4_gram1_run : box5148_4_gram0_left.bind (run row5148Orientation.signs 14 0x21303210213032103261213032106032326121303210326121303210) = box5148_4_gram1_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x21303210213032103261213032106032326121303210326121303210 box5148_4_gram1_run0_eq (box5148_4_gram1_run8_eq)

private def box5148_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram1_run8 0 0 3 10 (-81027817457450) false).map Grid.toRows)
private def box5148_4_gram1_left : Option (Grid 12) := box5148_4_gram1_leftRows.map Grid.ofRows
private theorem box5148_4_gram1_left_eq : splitChild? row5148Orientation.signs box5148_4_gram1_run8 0 0 3 10 (-81027817457450) false = box5148_4_gram1_left := by decide +kernel

private def box5148_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram1_run8 0 0 3 10 (-81027817457450) true).map Grid.toRows)
private def box5148_4_gram1_right : Option (Grid 12) := box5148_4_gram1_rightRows.map Grid.ofRows
private theorem box5148_4_gram1_right_eq : splitChild? row5148Orientation.signs box5148_4_gram1_run8 0 0 3 10 (-81027817457450) true = box5148_4_gram1_right := by decide +kernel

private def box5148_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163))).map Grid.toRows)
private def box5148_4_gram2_run0 : Option (Grid 12) := box5148_4_gram2_run0Rows.map Grid.ofRows
private theorem box5148_4_gram2_run0_eq : (box5148_4_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163)) = box5148_4_gram2_run0 := by decide +kernel

private theorem box5148_4_gram2_run : box5148_4_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163) = box5148_4_gram2_run0 :=
  box5148_4_gram2_run0_eq

private def box5148_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram2_run0 0 0 2 10 (64837470614226) false).map Grid.toRows)
private def box5148_4_gram2_left : Option (Grid 12) := box5148_4_gram2_leftRows.map Grid.ofRows
private theorem box5148_4_gram2_left_eq : splitChild? row5148Orientation.signs box5148_4_gram2_run0 0 0 2 10 (64837470614226) false = box5148_4_gram2_left := by decide +kernel

private def box5148_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram2_run0 0 0 2 10 (64837470614226) true).map Grid.toRows)
private def box5148_4_gram2_right : Option (Grid 12) := box5148_4_gram2_rightRows.map Grid.ofRows
private theorem box5148_4_gram2_right_eq : splitChild? row5148Orientation.signs box5148_4_gram2_run0 0 0 2 10 (64837470614226) true = box5148_4_gram2_right := by decide +kernel

private def box5148_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621))).map Grid.toRows)
private def box5148_4_gram3_run0 : Option (Grid 12) := box5148_4_gram3_run0Rows.map Grid.ofRows
private theorem box5148_4_gram3_run0_eq : (box5148_4_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621)) = box5148_4_gram3_run0 := by decide +kernel

private theorem box5148_4_gram3_run : box5148_4_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621) = box5148_4_gram3_run0 :=
  box5148_4_gram3_run0_eq

def box5148_4_gram3 : Tree 12 := .close 5 0xa3b2b3a2ba62ba32a621
private theorem box5148_4_gram3_checked : box5148_4_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram3_run (by decide +kernel)

private def box5148_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162))).map Grid.toRows)
private def box5148_4_gram4_run0 : Option (Grid 12) := box5148_4_gram4_run0Rows.map Grid.ofRows
private theorem box5148_4_gram4_run0_eq : (box5148_4_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162)) = box5148_4_gram4_run0 := by decide +kernel

private theorem box5148_4_gram4_run : box5148_4_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162) = box5148_4_gram4_run0 :=
  box5148_4_gram4_run0_eq

private def box5148_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram4_run0 0 0 2 3 (79665673219826) false).map Grid.toRows)
private def box5148_4_gram4_left : Option (Grid 12) := box5148_4_gram4_leftRows.map Grid.ofRows
private theorem box5148_4_gram4_left_eq : splitChild? row5148Orientation.signs box5148_4_gram4_run0 0 0 2 3 (79665673219826) false = box5148_4_gram4_left := by decide +kernel

private def box5148_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram4_run0 0 0 2 3 (79665673219826) true).map Grid.toRows)
private def box5148_4_gram4_right : Option (Grid 12) := box5148_4_gram4_rightRows.map Grid.ofRows
private theorem box5148_4_gram4_right_eq : splitChild? row5148Orientation.signs box5148_4_gram4_run0 0 0 2 3 (79665673219826) true = box5148_4_gram4_right := by decide +kernel

private def box5148_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram4_left.bind (run row5148Orientation.signs 8 0x10a3a062a63260323261a231a3212130))).map Grid.toRows)
private def box5148_4_gram5_run0 : Option (Grid 12) := box5148_4_gram5_run0Rows.map Grid.ofRows
private theorem box5148_4_gram5_run0_eq : (box5148_4_gram4_left.bind (run row5148Orientation.signs 8 0x10a3a062a63260323261a231a3212130)) = box5148_4_gram5_run0 := by decide +kernel

private theorem box5148_4_gram5_run : box5148_4_gram4_left.bind (run row5148Orientation.signs 8 0x10a3a062a63260323261a231a3212130) = box5148_4_gram5_run0 :=
  box5148_4_gram5_run0_eq

def box5148_4_gram5 : Tree 12 := .close 8 0x10a3a062a63260323261a231a3212130
private theorem box5148_4_gram5_checked : box5148_4_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram5_run (by decide +kernel)

private def box5148_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram4_right.bind (run row5148Orientation.signs 4 0x321021a3a3212130))).map Grid.toRows)
private def box5148_4_gram6_run0 : Option (Grid 12) := box5148_4_gram6_run0Rows.map Grid.ofRows
private theorem box5148_4_gram6_run0_eq : (box5148_4_gram4_right.bind (run row5148Orientation.signs 4 0x321021a3a3212130)) = box5148_4_gram6_run0 := by decide +kernel

private theorem box5148_4_gram6_run : box5148_4_gram4_right.bind (run row5148Orientation.signs 4 0x321021a3a3212130) = box5148_4_gram6_run0 :=
  box5148_4_gram6_run0_eq

def box5148_4_gram6 : Tree 12 := .close 4 0x321021a3a3212130
private theorem box5148_4_gram6_checked : box5148_4_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_4_gram6_run (by decide +kernel)

def box5148_4_gram4 : Tree 12 := .split 2 0xa132a162 2 3 (79665673219826) box5148_4_gram5 box5148_4_gram6
private theorem box5148_4_gram4_checked : box5148_4_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_4_gram4_run box5148_4_gram4_left_eq box5148_4_gram4_right_eq box5148_4_gram5_checked box5148_4_gram6_checked

def box5148_4_gram2 : Tree 12 := .split 7 0xa38787a3a683a38787a3a387a163 2 10 (64837470614226) box5148_4_gram3 box5148_4_gram4
private theorem box5148_4_gram2_checked : box5148_4_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_4_gram2_run box5148_4_gram2_left_eq box5148_4_gram2_right_eq box5148_4_gram3_checked box5148_4_gram4_checked

private def box5148_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063b362603232a0a062a073a6b2ba32))).map Grid.toRows)
private def box5148_4_gram7_run0 : Option (Grid 12) := box5148_4_gram7_run0Rows.map Grid.ofRows
private theorem box5148_4_gram7_run0_eq : (box5148_4_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063b362603232a0a062a073a6b2ba32)) = box5148_4_gram7_run0 := by decide +kernel

private def box5148_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram7_run0.bind (run row5148Orientation.signs 2 0xb0a7b0a6))).map Grid.toRows)
private def box5148_4_gram7_run8 : Option (Grid 12) := box5148_4_gram7_run8Rows.map Grid.ofRows
private theorem box5148_4_gram7_run8_eq : (box5148_4_gram7_run0.bind (run row5148Orientation.signs 2 0xb0a7b0a6)) = box5148_4_gram7_run8 := by decide +kernel

private theorem box5148_4_gram7_run : box5148_4_gram1_right.bind (run row5148Orientation.signs 10 0xb0a7b0a6b063b362603232a0a062a073a6b2ba32) = box5148_4_gram7_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xb0a7b0a6b063b362603232a0a062a073a6b2ba32 box5148_4_gram7_run0_eq (box5148_4_gram7_run8_eq)

def box5148_4_gram7 : Tree 12 := .close 10 0xb0a7b0a6b063b362603232a0a062a073a6b2ba32
private theorem box5148_4_gram7_checked : box5148_4_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_4_gram7_run (by decide +kernel)

def box5148_4_gram1 : Tree 12 := .split 14 0x21303210213032103261213032106032326121303210326121303210 3 10 (-81027817457450) box5148_4_gram2 box5148_4_gram7
private theorem box5148_4_gram1_checked : box5148_4_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_4_gram1_run box5148_4_gram1_left_eq box5148_4_gram1_right_eq box5148_4_gram2_checked box5148_4_gram7_checked

private def box5148_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram0_right.bind (run row5148Orientation.signs 8 0x3210603221303210326121303210326121303210))).map Grid.toRows)
private def box5148_4_gram8_run0 : Option (Grid 12) := box5148_4_gram8_run0Rows.map Grid.ofRows
private theorem box5148_4_gram8_run0_eq : (box5148_4_gram0_right.bind (run row5148Orientation.signs 8 0x3210603221303210326121303210326121303210)) = box5148_4_gram8_run0 := by decide +kernel

private def box5148_4_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram8_run0.bind (run row5148Orientation.signs 2 0x32106032))).map Grid.toRows)
private def box5148_4_gram8_run8 : Option (Grid 12) := box5148_4_gram8_run8Rows.map Grid.ofRows
private theorem box5148_4_gram8_run8_eq : (box5148_4_gram8_run0.bind (run row5148Orientation.signs 2 0x32106032)) = box5148_4_gram8_run8 := by decide +kernel

private theorem box5148_4_gram8_run : box5148_4_gram0_right.bind (run row5148Orientation.signs 10 0x3210603221303210326121303210326121303210) = box5148_4_gram8_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x3210603221303210326121303210326121303210 box5148_4_gram8_run0_eq (box5148_4_gram8_run8_eq)

private def box5148_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram8_run8 0 0 3 10 (-81027817457450) false).map Grid.toRows)
private def box5148_4_gram8_left : Option (Grid 12) := box5148_4_gram8_leftRows.map Grid.ofRows
private theorem box5148_4_gram8_left_eq : splitChild? row5148Orientation.signs box5148_4_gram8_run8 0 0 3 10 (-81027817457450) false = box5148_4_gram8_left := by decide +kernel

private def box5148_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram8_run8 0 0 3 10 (-81027817457450) true).map Grid.toRows)
private def box5148_4_gram8_right : Option (Grid 12) := box5148_4_gram8_rightRows.map Grid.ofRows
private theorem box5148_4_gram8_right_eq : splitChild? row5148Orientation.signs box5148_4_gram8_run8 0 0 3 10 (-81027817457450) true = box5148_4_gram8_right := by decide +kernel

private def box5148_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram8_left.bind (run row5148Orientation.signs 8 0xa38787a3a683a38787a3a387a483a163))).map Grid.toRows)
private def box5148_4_gram9_run0 : Option (Grid 12) := box5148_4_gram9_run0Rows.map Grid.ofRows
private theorem box5148_4_gram9_run0_eq : (box5148_4_gram8_left.bind (run row5148Orientation.signs 8 0xa38787a3a683a38787a3a387a483a163)) = box5148_4_gram9_run0 := by decide +kernel

private theorem box5148_4_gram9_run : box5148_4_gram8_left.bind (run row5148Orientation.signs 8 0xa38787a3a683a38787a3a387a483a163) = box5148_4_gram9_run0 :=
  box5148_4_gram9_run0_eq

private def box5148_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram9_run0 0 0 2 10 (158702531986860) false).map Grid.toRows)
private def box5148_4_gram9_left : Option (Grid 12) := box5148_4_gram9_leftRows.map Grid.ofRows
private theorem box5148_4_gram9_left_eq : splitChild? row5148Orientation.signs box5148_4_gram9_run0 0 0 2 10 (158702531986860) false = box5148_4_gram9_left := by decide +kernel

private def box5148_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram9_run0 0 0 2 10 (158702531986860) true).map Grid.toRows)
private def box5148_4_gram9_right : Option (Grid 12) := box5148_4_gram9_rightRows.map Grid.ofRows
private theorem box5148_4_gram9_right_eq : splitChild? row5148Orientation.signs box5148_4_gram9_run0 0 0 2 10 (158702531986860) true = box5148_4_gram9_right := by decide +kernel

private def box5148_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram9_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_4_gram10_run0 : Option (Grid 12) := box5148_4_gram10_run0Rows.map Grid.ofRows
private theorem box5148_4_gram10_run0_eq : (box5148_4_gram9_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_4_gram10_run0 := by decide +kernel

private theorem box5148_4_gram10_run : box5148_4_gram9_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_4_gram10_run0 :=
  box5148_4_gram10_run0_eq

private def box5148_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram10_run0 0 0 2 3 (79665673219826) false).map Grid.toRows)
private def box5148_4_gram10_left : Option (Grid 12) := box5148_4_gram10_leftRows.map Grid.ofRows
private theorem box5148_4_gram10_left_eq : splitChild? row5148Orientation.signs box5148_4_gram10_run0 0 0 2 3 (79665673219826) false = box5148_4_gram10_left := by decide +kernel

private def box5148_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram10_run0 0 0 2 3 (79665673219826) true).map Grid.toRows)
private def box5148_4_gram10_right : Option (Grid 12) := box5148_4_gram10_rightRows.map Grid.ofRows
private theorem box5148_4_gram10_right_eq : splitChild? row5148Orientation.signs box5148_4_gram10_run0 0 0 2 3 (79665673219826) true = box5148_4_gram10_right := by decide +kernel

private def box5148_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram10_left.bind (run row5148Orientation.signs 8 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130b063a0628062a632a13260323261a0312130ba738263b362a132613232612130))).map Grid.toRows)
private def box5148_4_gram11_run0 : Option (Grid 12) := box5148_4_gram11_run0Rows.map Grid.ofRows
private theorem box5148_4_gram11_run0_eq : (box5148_4_gram10_left.bind (run row5148Orientation.signs 8 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130b063a0628062a632a13260323261a0312130ba738263b362a132613232612130)) = box5148_4_gram11_run0 := by decide +kernel

private def box5148_4_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram11_run0.bind (run row5148Orientation.signs 8 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130b063a0628062a632a13260323261a031))).map Grid.toRows)
private def box5148_4_gram11_run8 : Option (Grid 12) := box5148_4_gram11_run8Rows.map Grid.ofRows
private theorem box5148_4_gram11_run8_eq : (box5148_4_gram11_run0.bind (run row5148Orientation.signs 8 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130b063a0628062a632a13260323261a031)) = box5148_4_gram11_run8 := by decide +kernel

private def box5148_4_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram11_run8.bind (run row5148Orientation.signs 8 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130))).map Grid.toRows)
private def box5148_4_gram11_run16 : Option (Grid 12) := box5148_4_gram11_run16Rows.map Grid.ofRows
private theorem box5148_4_gram11_run16_eq : (box5148_4_gram11_run8.bind (run row5148Orientation.signs 8 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130)) = box5148_4_gram11_run16 := by decide +kernel

private def box5148_4_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram11_run16.bind (run row5148Orientation.signs 8 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a0))).map Grid.toRows)
private def box5148_4_gram11_run24 : Option (Grid 12) := box5148_4_gram11_run24Rows.map Grid.ofRows
private theorem box5148_4_gram11_run24_eq : (box5148_4_gram11_run16.bind (run row5148Orientation.signs 8 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a0)) = box5148_4_gram11_run24 := by decide +kernel

private def box5148_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram11_run24.bind (run row5148Orientation.signs 8 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130))).map Grid.toRows)
private def box5148_4_gram11_run32 : Option (Grid 12) := box5148_4_gram11_run32Rows.map Grid.ofRows
private theorem box5148_4_gram11_run32_eq : (box5148_4_gram11_run24.bind (run row5148Orientation.signs 8 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130)) = box5148_4_gram11_run32 := by decide +kernel

private def box5148_4_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram11_run32.bind (run row5148Orientation.signs 5 0xa38787a02130b063b3a2))).map Grid.toRows)
private def box5148_4_gram11_run40 : Option (Grid 12) := box5148_4_gram11_run40Rows.map Grid.ofRows
private theorem box5148_4_gram11_run40_eq : (box5148_4_gram11_run32.bind (run row5148Orientation.signs 5 0xa38787a02130b063b3a2)) = box5148_4_gram11_run40 := by decide +kernel

private theorem box5148_4_gram11_run : box5148_4_gram10_left.bind (run row5148Orientation.signs 45 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130b063a0628062a632a13260323261a0312130ba738263b362a132613232612130) = box5148_4_gram11_run40 :=
  run_from_eq row5148Orientation.signs 8 37 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130b063a0628062a632a13260323261a0312130ba738263b362a132613232612130 box5148_4_gram11_run0_eq (run_from_eq row5148Orientation.signs 8 29 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130b063a0628062a632a13260323261a031 box5148_4_gram11_run8_eq (run_from_eq row5148Orientation.signs 8 21 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130 box5148_4_gram11_run16_eq (run_from_eq row5148Orientation.signs 8 13 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a0 box5148_4_gram11_run24_eq (run_from_eq row5148Orientation.signs 8 5 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130 box5148_4_gram11_run32_eq (box5148_4_gram11_run40_eq)))))

private def box5148_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram11_run40 0 0 3 10 (-109750894924140) false).map Grid.toRows)
private def box5148_4_gram11_left : Option (Grid 12) := box5148_4_gram11_leftRows.map Grid.ofRows
private theorem box5148_4_gram11_left_eq : splitChild? row5148Orientation.signs box5148_4_gram11_run40 0 0 3 10 (-109750894924140) false = box5148_4_gram11_left := by decide +kernel

private def box5148_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram11_run40 0 0 3 10 (-109750894924140) true).map Grid.toRows)
private def box5148_4_gram11_right : Option (Grid 12) := box5148_4_gram11_rightRows.map Grid.ofRows
private theorem box5148_4_gram11_right_eq : splitChild? row5148Orientation.signs box5148_4_gram11_run40 0 0 3 10 (-109750894924140) true = box5148_4_gram11_right := by decide +kernel

private def box5148_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram11_left.bind (run row5148Orientation.signs 8 0xba32a231213032bab3a7a38787a3b2a3a3b2b3a2ba32a132a231b3a783a7a38787a3b3a2a132ba70))).map Grid.toRows)
private def box5148_4_gram12_run0 : Option (Grid 12) := box5148_4_gram12_run0Rows.map Grid.ofRows
private theorem box5148_4_gram12_run0_eq : (box5148_4_gram11_left.bind (run row5148Orientation.signs 8 0xba32a231213032bab3a7a38787a3b2a3a3b2b3a2ba32a132a231b3a783a7a38787a3b3a2a132ba70)) = box5148_4_gram12_run0 := by decide +kernel

private def box5148_4_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram12_run0.bind (run row5148Orientation.signs 8 0xba32a231213032bab3a7a38787a3b2a3a3b2b3a2ba32a132))).map Grid.toRows)
private def box5148_4_gram12_run8 : Option (Grid 12) := box5148_4_gram12_run8Rows.map Grid.ofRows
private theorem box5148_4_gram12_run8_eq : (box5148_4_gram12_run0.bind (run row5148Orientation.signs 8 0xba32a231213032bab3a7a38787a3b2a3a3b2b3a2ba32a132)) = box5148_4_gram12_run8 := by decide +kernel

private def box5148_4_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram12_run8.bind (run row5148Orientation.signs 4 0xba32a231213032ba))).map Grid.toRows)
private def box5148_4_gram12_run16 : Option (Grid 12) := box5148_4_gram12_run16Rows.map Grid.ofRows
private theorem box5148_4_gram12_run16_eq : (box5148_4_gram12_run8.bind (run row5148Orientation.signs 4 0xba32a231213032ba)) = box5148_4_gram12_run16 := by decide +kernel

private theorem box5148_4_gram12_run : box5148_4_gram11_left.bind (run row5148Orientation.signs 20 0xba32a231213032bab3a7a38787a3b2a3a3b2b3a2ba32a132a231b3a783a7a38787a3b3a2a132ba70) = box5148_4_gram12_run16 :=
  run_from_eq row5148Orientation.signs 8 12 0xba32a231213032bab3a7a38787a3b2a3a3b2b3a2ba32a132a231b3a783a7a38787a3b3a2a132ba70 box5148_4_gram12_run0_eq (run_from_eq row5148Orientation.signs 8 4 0xba32a231213032bab3a7a38787a3b2a3a3b2b3a2ba32a132 box5148_4_gram12_run8_eq (box5148_4_gram12_run16_eq))

def box5148_4_gram12 : Tree 12 := .close 20 0xba32a231213032bab3a7a38787a3b2a3a3b2b3a2ba32a132a231b3a783a7a38787a3b3a2a132ba70
private theorem box5148_4_gram12_checked : box5148_4_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram12_run (by decide +kernel)

private def box5148_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram11_right.bind (run row5148Orientation.signs 1 0xba32))).map Grid.toRows)
private def box5148_4_gram13_run0 : Option (Grid 12) := box5148_4_gram13_run0Rows.map Grid.ofRows
private theorem box5148_4_gram13_run0_eq : (box5148_4_gram11_right.bind (run row5148Orientation.signs 1 0xba32)) = box5148_4_gram13_run0 := by decide +kernel

private theorem box5148_4_gram13_run : box5148_4_gram11_right.bind (run row5148Orientation.signs 1 0xba32) = box5148_4_gram13_run0 :=
  box5148_4_gram13_run0_eq

def box5148_4_gram13 : Tree 12 := .close 1 0xba32
private theorem box5148_4_gram13_checked : box5148_4_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box5148_4_gram13_run (by decide +kernel)

def box5148_4_gram11 : Tree 12 := .split 45 0xa38787a02130b063b3a2a0628062a6323261a031ba7061302130a3878263b063b3a2a1326032326187a02130a3873261a03187a0ba7061302130b063a0628062a632a13260323261a0312130ba738263b362a132613232612130 3 10 (-109750894924140) box5148_4_gram12 box5148_4_gram13
private theorem box5148_4_gram11_checked : box5148_4_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_4_gram11_run box5148_4_gram11_left_eq box5148_4_gram11_right_eq box5148_4_gram12_checked box5148_4_gram13_checked

private def box5148_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram10_right.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a1324031432142302130321042a882634031432121304210321042a88263403121303210a1622130))).map Grid.toRows)
private def box5148_4_gram14_run0 : Option (Grid 12) := box5148_4_gram14_run0Rows.map Grid.ofRows
private theorem box5148_4_gram14_run0_eq : (box5148_4_gram10_right.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a1324031432142302130321042a882634031432121304210321042a88263403121303210a1622130)) = box5148_4_gram14_run0 := by decide +kernel

private def box5148_4_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram14_run0.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a1324031432142302130321042a882634031432121304210))).map Grid.toRows)
private def box5148_4_gram14_run8 : Option (Grid 12) := box5148_4_gram14_run8Rows.map Grid.ofRows
private theorem box5148_4_gram14_run8_eq : (box5148_4_gram14_run0.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a1324031432142302130321042a882634031432121304210)) = box5148_4_gram14_run8 := by decide +kernel

private def box5148_4_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram14_run8.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a132403143214230))).map Grid.toRows)
private def box5148_4_gram14_run16 : Option (Grid 12) := box5148_4_gram14_run16Rows.map Grid.ofRows
private theorem box5148_4_gram14_run16_eq : (box5148_4_gram14_run8.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a132403143214230)) = box5148_4_gram14_run16 := by decide +kernel

private def box5148_4_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram14_run16.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a4314031))).map Grid.toRows)
private def box5148_4_gram14_run24 : Option (Grid 12) := box5148_4_gram14_run24Rows.map Grid.ofRows
private theorem box5148_4_gram14_run24_eq : (box5148_4_gram14_run16.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a4314031)) = box5148_4_gram14_run24 := by decide +kernel

private def box5148_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram14_run24.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162))).map Grid.toRows)
private def box5148_4_gram14_run32 : Option (Grid 12) := box5148_4_gram14_run32Rows.map Grid.ofRows
private theorem box5148_4_gram14_run32_eq : (box5148_4_gram14_run24.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162)) = box5148_4_gram14_run32 := by decide +kernel

private def box5148_4_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram14_run32.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a4326032))).map Grid.toRows)
private def box5148_4_gram14_run40 : Option (Grid 12) := box5148_4_gram14_run40Rows.map Grid.ofRows
private theorem box5148_4_gram14_run40_eq : (box5148_4_gram14_run32.bind (run row5148Orientation.signs 8 0x8342824143218340423042a882438143804381628062a4326032)) = box5148_4_gram14_run40 := by decide +kernel

private def box5148_4_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram14_run40.bind (run row5148Orientation.signs 5 0x83428241432183404230))).map Grid.toRows)
private def box5148_4_gram14_run48 : Option (Grid 12) := box5148_4_gram14_run48Rows.map Grid.ofRows
private theorem box5148_4_gram14_run48_eq : (box5148_4_gram14_run40.bind (run row5148Orientation.signs 5 0x83428241432183404230)) = box5148_4_gram14_run48 := by decide +kernel

private theorem box5148_4_gram14_run : box5148_4_gram10_right.bind (run row5148Orientation.signs 53 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a1324031432142302130321042a882634031432121304210321042a88263403121303210a1622130) = box5148_4_gram14_run48 :=
  run_from_eq row5148Orientation.signs 8 45 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a1324031432142302130321042a882634031432121304210321042a88263403121303210a1622130 box5148_4_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 37 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a1324031432142302130321042a882634031432121304210 box5148_4_gram14_run8_eq (run_from_eq row5148Orientation.signs 8 29 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a132403143214230 box5148_4_gram14_run16_eq (run_from_eq row5148Orientation.signs 8 21 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a4314031 box5148_4_gram14_run24_eq (run_from_eq row5148Orientation.signs 8 13 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162 box5148_4_gram14_run32_eq (run_from_eq row5148Orientation.signs 8 5 0x8342824143218340423042a882438143804381628062a4326032 box5148_4_gram14_run40_eq (box5148_4_gram14_run48_eq))))))

def box5148_4_gram14 : Tree 12 := .close 53 0x8342824143218340423042a882438143804381628062a432603240328241403143214230428382438162403143214230321042a88243a43140314321423042a88263a1324031432142302130321042a882634031432121304210321042a88263403121303210a1622130
private theorem box5148_4_gram14_checked : box5148_4_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box5148_4_gram14_run (by decide +kernel)

def box5148_4_gram10 : Tree 12 := .split 1 0xa162 2 3 (79665673219826) box5148_4_gram11 box5148_4_gram14
private theorem box5148_4_gram10_checked : box5148_4_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_4_gram10_run box5148_4_gram10_left_eq box5148_4_gram10_right_eq box5148_4_gram11_checked box5148_4_gram14_checked

private def box5148_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram9_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_4_gram15_run0 : Option (Grid 12) := box5148_4_gram15_run0Rows.map Grid.ofRows
private theorem box5148_4_gram15_run0_eq : (box5148_4_gram9_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_4_gram15_run0 := by decide +kernel

private theorem box5148_4_gram15_run : box5148_4_gram9_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_4_gram15_run0 :=
  box5148_4_gram15_run0_eq

private def box5148_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram15_run0 0 0 2 3 (79665673219826) false).map Grid.toRows)
private def box5148_4_gram15_left : Option (Grid 12) := box5148_4_gram15_leftRows.map Grid.ofRows
private theorem box5148_4_gram15_left_eq : splitChild? row5148Orientation.signs box5148_4_gram15_run0 0 0 2 3 (79665673219826) false = box5148_4_gram15_left := by decide +kernel

private def box5148_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram15_run0 0 0 2 3 (79665673219826) true).map Grid.toRows)
private def box5148_4_gram15_right : Option (Grid 12) := box5148_4_gram15_rightRows.map Grid.ofRows
private theorem box5148_4_gram15_right_eq : splitChild? row5148Orientation.signs box5148_4_gram15_run0 0 0 2 3 (79665673219826) true = box5148_4_gram15_right := by decide +kernel

private def box5148_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram15_left.bind (run row5148Orientation.signs 8 0x85a2806260323261613021308263603232612130))).map Grid.toRows)
private def box5148_4_gram16_run0 : Option (Grid 12) := box5148_4_gram16_run0Rows.map Grid.ofRows
private theorem box5148_4_gram16_run0_eq : (box5148_4_gram15_left.bind (run row5148Orientation.signs 8 0x85a2806260323261613021308263603232612130)) = box5148_4_gram16_run0 := by decide +kernel

private def box5148_4_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram16_run0.bind (run row5148Orientation.signs 2 0x85a28062))).map Grid.toRows)
private def box5148_4_gram16_run8 : Option (Grid 12) := box5148_4_gram16_run8Rows.map Grid.ofRows
private theorem box5148_4_gram16_run8_eq : (box5148_4_gram16_run0.bind (run row5148Orientation.signs 2 0x85a28062)) = box5148_4_gram16_run8 := by decide +kernel

private theorem box5148_4_gram16_run : box5148_4_gram15_left.bind (run row5148Orientation.signs 10 0x85a2806260323261613021308263603232612130) = box5148_4_gram16_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x85a2806260323261613021308263603232612130 box5148_4_gram16_run0_eq (box5148_4_gram16_run8_eq)

private def box5148_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram16_run8 0 0 3 10 (-110410416425343) false).map Grid.toRows)
private def box5148_4_gram16_left : Option (Grid 12) := box5148_4_gram16_leftRows.map Grid.ofRows
private theorem box5148_4_gram16_left_eq : splitChild? row5148Orientation.signs box5148_4_gram16_run8 0 0 3 10 (-110410416425343) false = box5148_4_gram16_left := by decide +kernel

private def box5148_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram16_run8 0 0 3 10 (-110410416425343) true).map Grid.toRows)
private def box5148_4_gram16_right : Option (Grid 12) := box5148_4_gram16_rightRows.map Grid.ofRows
private theorem box5148_4_gram16_right_eq : splitChild? row5148Orientation.signs box5148_4_gram16_run8 0 0 3 10 (-110410416425343) true = box5148_4_gram16_right := by decide +kernel

private def box5148_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram16_left.bind (run row5148Orientation.signs 8 0x53a853a783a5a38585a37583853253a7a3877583536253a787a385a265a27580a38787a3a68382638063506283a7a38787a365a2a632))).map Grid.toRows)
private def box5148_4_gram17_run0 : Option (Grid 12) := box5148_4_gram17_run0Rows.map Grid.ofRows
private theorem box5148_4_gram17_run0_eq : (box5148_4_gram16_left.bind (run row5148Orientation.signs 8 0x53a853a783a5a38585a37583853253a7a3877583536253a787a385a265a27580a38787a3a68382638063506283a7a38787a365a2a632)) = box5148_4_gram17_run0 := by decide +kernel

private def box5148_4_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram17_run0.bind (run row5148Orientation.signs 8 0x53a853a783a5a38585a37583853253a7a3877583536253a787a385a265a27580a38787a3a683))).map Grid.toRows)
private def box5148_4_gram17_run8 : Option (Grid 12) := box5148_4_gram17_run8Rows.map Grid.ofRows
private theorem box5148_4_gram17_run8_eq : (box5148_4_gram17_run0.bind (run row5148Orientation.signs 8 0x53a853a783a5a38585a37583853253a7a3877583536253a787a385a265a27580a38787a3a683)) = box5148_4_gram17_run8 := by decide +kernel

private def box5148_4_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram17_run8.bind (run row5148Orientation.signs 8 0x53a853a783a5a38585a37583853253a7a38775835362))).map Grid.toRows)
private def box5148_4_gram17_run16 : Option (Grid 12) := box5148_4_gram17_run16Rows.map Grid.ofRows
private theorem box5148_4_gram17_run16_eq : (box5148_4_gram17_run8.bind (run row5148Orientation.signs 8 0x53a853a783a5a38585a37583853253a7a38775835362)) = box5148_4_gram17_run16 := by decide +kernel

private def box5148_4_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram17_run16.bind (run row5148Orientation.signs 3 0x53a853a783a5))).map Grid.toRows)
private def box5148_4_gram17_run24 : Option (Grid 12) := box5148_4_gram17_run24Rows.map Grid.ofRows
private theorem box5148_4_gram17_run24_eq : (box5148_4_gram17_run16.bind (run row5148Orientation.signs 3 0x53a853a783a5)) = box5148_4_gram17_run24 := by decide +kernel

private theorem box5148_4_gram17_run : box5148_4_gram16_left.bind (run row5148Orientation.signs 27 0x53a853a783a5a38585a37583853253a7a3877583536253a787a385a265a27580a38787a3a68382638063506283a7a38787a365a2a632) = box5148_4_gram17_run24 :=
  run_from_eq row5148Orientation.signs 8 19 0x53a853a783a5a38585a37583853253a7a3877583536253a787a385a265a27580a38787a3a68382638063506283a7a38787a365a2a632 box5148_4_gram17_run0_eq (run_from_eq row5148Orientation.signs 8 11 0x53a853a783a5a38585a37583853253a7a3877583536253a787a385a265a27580a38787a3a683 box5148_4_gram17_run8_eq (run_from_eq row5148Orientation.signs 8 3 0x53a853a783a5a38585a37583853253a7a38775835362 box5148_4_gram17_run16_eq (box5148_4_gram17_run24_eq)))

def box5148_4_gram17 : Tree 12 := .close 27 0x53a853a783a5a38585a37583853253a7a3877583536253a787a385a265a27580a38787a3a68382638063506283a7a38787a365a2a632
private theorem box5148_4_gram17_checked : box5148_4_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram17_run (by decide +kernel)

private def box5148_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram16_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683))).map Grid.toRows)
private def box5148_4_gram18_run0 : Option (Grid 12) := box5148_4_gram18_run0Rows.map Grid.ofRows
private theorem box5148_4_gram18_run0_eq : (box5148_4_gram16_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683)) = box5148_4_gram18_run0 := by decide +kernel

private theorem box5148_4_gram18_run : box5148_4_gram16_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683) = box5148_4_gram18_run0 :=
  box5148_4_gram18_run0_eq

private def box5148_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram18_run0 0 0 2 10 (182168797330018) false).map Grid.toRows)
private def box5148_4_gram18_left : Option (Grid 12) := box5148_4_gram18_leftRows.map Grid.ofRows
private theorem box5148_4_gram18_left_eq : splitChild? row5148Orientation.signs box5148_4_gram18_run0 0 0 2 10 (182168797330018) false = box5148_4_gram18_left := by decide +kernel

private def box5148_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram18_run0 0 0 2 10 (182168797330018) true).map Grid.toRows)
private def box5148_4_gram18_right : Option (Grid 12) := box5148_4_gram18_rightRows.map Grid.ofRows
private theorem box5148_4_gram18_right_eq : splitChild? row5148Orientation.signs box5148_4_gram18_run0 0 0 2 10 (182168797330018) true = box5148_4_gram18_right := by decide +kernel

private def box5148_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram18_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2))).map Grid.toRows)
private def box5148_4_gram19_run0 : Option (Grid 12) := box5148_4_gram19_run0Rows.map Grid.ofRows
private theorem box5148_4_gram19_run0_eq : (box5148_4_gram18_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2)) = box5148_4_gram19_run0 := by decide +kernel

private theorem box5148_4_gram19_run : box5148_4_gram18_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2) = box5148_4_gram19_run0 :=
  box5148_4_gram19_run0_eq

def box5148_4_gram19 : Tree 12 := .close 7 0xa53253a753a25362758085a265a2
private theorem box5148_4_gram19_checked : box5148_4_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram19_run (by decide +kernel)

private def box5148_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram18_right.bind (run row5148Orientation.signs 8 0x32a5a37575a3758353a25362a352653253a75362758085a265a2a652a632))).map Grid.toRows)
private def box5148_4_gram20_run0 : Option (Grid 12) := box5148_4_gram20_run0Rows.map Grid.ofRows
private theorem box5148_4_gram20_run0_eq : (box5148_4_gram18_right.bind (run row5148Orientation.signs 8 0x32a5a37575a3758353a25362a352653253a75362758085a265a2a652a632)) = box5148_4_gram20_run0 := by decide +kernel

private def box5148_4_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram20_run0.bind (run row5148Orientation.signs 7 0x32a5a37575a3758353a25362a352))).map Grid.toRows)
private def box5148_4_gram20_run8 : Option (Grid 12) := box5148_4_gram20_run8Rows.map Grid.ofRows
private theorem box5148_4_gram20_run8_eq : (box5148_4_gram20_run0.bind (run row5148Orientation.signs 7 0x32a5a37575a3758353a25362a352)) = box5148_4_gram20_run8 := by decide +kernel

private theorem box5148_4_gram20_run : box5148_4_gram18_right.bind (run row5148Orientation.signs 15 0x32a5a37575a3758353a25362a352653253a75362758085a265a2a652a632) = box5148_4_gram20_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x32a5a37575a3758353a25362a352653253a75362758085a265a2a652a632 box5148_4_gram20_run0_eq (box5148_4_gram20_run8_eq)

def box5148_4_gram20 : Tree 12 := .close 15 0x32a5a37575a3758353a25362a352653253a75362758085a265a2a652a632
private theorem box5148_4_gram20_checked : box5148_4_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box5148_4_gram20_run (by decide +kernel)

def box5148_4_gram18 : Tree 12 := .split 4 0x506265a287a3a683 2 10 (182168797330018) box5148_4_gram19 box5148_4_gram20
private theorem box5148_4_gram18_checked : box5148_4_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box5148_4_gram18_run box5148_4_gram18_left_eq box5148_4_gram18_right_eq box5148_4_gram19_checked box5148_4_gram20_checked

def box5148_4_gram16 : Tree 12 := .split 10 0x85a2806260323261613021308263603232612130 3 10 (-110410416425343) box5148_4_gram17 box5148_4_gram18
private theorem box5148_4_gram16_checked : box5148_4_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box5148_4_gram16_run box5148_4_gram16_left_eq box5148_4_gram16_right_eq box5148_4_gram17_checked box5148_4_gram18_checked

private def box5148_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram15_right.bind (run row5148Orientation.signs 8 0x403143818162603221303210826321303210213032102130))).map Grid.toRows)
private def box5148_4_gram21_run0 : Option (Grid 12) := box5148_4_gram21_run0Rows.map Grid.ofRows
private theorem box5148_4_gram21_run0_eq : (box5148_4_gram15_right.bind (run row5148Orientation.signs 8 0x403143818162603221303210826321303210213032102130)) = box5148_4_gram21_run0 := by decide +kernel

private def box5148_4_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram21_run0.bind (run row5148Orientation.signs 4 0x4031438181626032))).map Grid.toRows)
private def box5148_4_gram21_run8 : Option (Grid 12) := box5148_4_gram21_run8Rows.map Grid.ofRows
private theorem box5148_4_gram21_run8_eq : (box5148_4_gram21_run0.bind (run row5148Orientation.signs 4 0x4031438181626032)) = box5148_4_gram21_run8 := by decide +kernel

private theorem box5148_4_gram21_run : box5148_4_gram15_right.bind (run row5148Orientation.signs 12 0x403143818162603221303210826321303210213032102130) = box5148_4_gram21_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0x403143818162603221303210826321303210213032102130 box5148_4_gram21_run0_eq (box5148_4_gram21_run8_eq)

private def box5148_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram21_run8 0 0 3 10 (-110410416425343) false).map Grid.toRows)
private def box5148_4_gram21_left : Option (Grid 12) := box5148_4_gram21_leftRows.map Grid.ofRows
private theorem box5148_4_gram21_left_eq : splitChild? row5148Orientation.signs box5148_4_gram21_run8 0 0 3 10 (-110410416425343) false = box5148_4_gram21_left := by decide +kernel

private def box5148_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram21_run8 0 0 3 10 (-110410416425343) true).map Grid.toRows)
private def box5148_4_gram21_right : Option (Grid 12) := box5148_4_gram21_rightRows.map Grid.ofRows
private theorem box5148_4_gram21_right_eq : splitChild? row5148Orientation.signs box5148_4_gram21_run8 0 0 3 10 (-110410416425343) true = box5148_4_gram21_right := by decide +kernel

private def box5148_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram21_left.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a28162403143214230512042a8a38787a3a683a4838263432142a883a7a38787a382a3a4834210))).map Grid.toRows)
private def box5148_4_gram22_run0 : Option (Grid 12) := box5148_4_gram22_run0Rows.map Grid.ofRows
private theorem box5148_4_gram22_run0_eq : (box5148_4_gram21_left.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a28162403143214230512042a8a38787a3a683a4838263432142a883a7a38787a382a3a4834210)) = box5148_4_gram22_run0 := by decide +kernel

private def box5148_4_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram22_run0.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a28162403143214230512042a8a38787a3a683a4838263))).map Grid.toRows)
private def box5148_4_gram22_run8 : Option (Grid 12) := box5148_4_gram22_run8Rows.map Grid.ofRows
private theorem box5148_4_gram22_run8_eq : (box5148_4_gram22_run0.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a28162403143214230512042a8a38787a3a683a4838263)) = box5148_4_gram22_run8 := by decide +kernel

private def box5148_4_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram22_run8.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a2816240314321))).map Grid.toRows)
private def box5148_4_gram22_run16 : Option (Grid 12) := box5148_4_gram22_run16Rows.map Grid.ofRows
private theorem box5148_4_gram22_run16_eq : (box5148_4_gram22_run8.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a2816240314321)) = box5148_4_gram22_run16 := by decide +kernel

private def box5148_4_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram22_run16.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8))).map Grid.toRows)
private def box5148_4_gram22_run24 : Option (Grid 12) := box5148_4_gram22_run24Rows.map Grid.ofRows
private theorem box5148_4_gram22_run24_eq : (box5148_4_gram22_run16.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8)) = box5148_4_gram22_run24 := by decide +kernel

private def box5148_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram22_run24.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062))).map Grid.toRows)
private def box5148_4_gram22_run32 : Option (Grid 12) := box5148_4_gram22_run32Rows.map Grid.ofRows
private theorem box5148_4_gram22_run32_eq : (box5148_4_gram22_run24.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062)) = box5148_4_gram22_run32 := by decide +kernel

private def box5148_4_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram22_run32.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283))).map Grid.toRows)
private def box5148_4_gram22_run40 : Option (Grid 12) := box5148_4_gram22_run40Rows.map Grid.ofRows
private theorem box5148_4_gram22_run40_eq : (box5148_4_gram22_run32.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283)) = box5148_4_gram22_run40 := by decide +kernel

private def box5148_4_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram22_run40.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032))).map Grid.toRows)
private def box5148_4_gram22_run48 : Option (Grid 12) := box5148_4_gram22_run48Rows.map Grid.ofRows
private theorem box5148_4_gram22_run48_eq : (box5148_4_gram22_run40.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a04380438062506260324032)) = box5148_4_gram22_run48 := by decide +kernel

private def box5148_4_gram22_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram22_run48.bind (run row5148Orientation.signs 3 0x532053a750a7))).map Grid.toRows)
private def box5148_4_gram22_run56 : Option (Grid 12) := box5148_4_gram22_run56Rows.map Grid.ofRows
private theorem box5148_4_gram22_run56_eq : (box5148_4_gram22_run48.bind (run row5148Orientation.signs 3 0x532053a750a7)) = box5148_4_gram22_run56 := by decide +kernel

private theorem box5148_4_gram22_run : box5148_4_gram21_left.bind (run row5148Orientation.signs 59 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a28162403143214230512042a8a38787a3a683a4838263432142a883a7a38787a382a3a4834210) = box5148_4_gram22_run56 :=
  run_from_eq row5148Orientation.signs 8 51 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a28162403143214230512042a8a38787a3a683a4838263432142a883a7a38787a382a3a4834210 box5148_4_gram22_run0_eq (run_from_eq row5148Orientation.signs 8 43 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a28162403143214230512042a8a38787a3a683a4838263 box5148_4_gram22_run8_eq (run_from_eq row5148Orientation.signs 8 35 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a2816240314321 box5148_4_gram22_run16_eq (run_from_eq row5148Orientation.signs 8 27 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8 box5148_4_gram22_run24_eq (run_from_eq row5148Orientation.signs 8 19 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062 box5148_4_gram22_run32_eq (run_from_eq row5148Orientation.signs 8 11 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283 box5148_4_gram22_run40_eq (run_from_eq row5148Orientation.signs 8 3 0x532053a750a7a0837083a04380438062506260324032 box5148_4_gram22_run48_eq (box5148_4_gram22_run56_eq)))))))

def box5148_4_gram22 : Tree 12 := .close 59 0x532053a750a7a0837083a04380438062506260324032824132414031652143217580a4834283a083708382438143804385a281628062506251428241403143214021423042a8a38787a3a483814365a28162403143214230512042a8a38787a3a683a4838263432142a883a7a38787a382a3a4834210
private theorem box5148_4_gram22_checked : box5148_4_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram22_run (by decide +kernel)

private def box5148_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram21_right.bind (run row5148Orientation.signs 2 0x87a34210))).map Grid.toRows)
private def box5148_4_gram23_run0 : Option (Grid 12) := box5148_4_gram23_run0Rows.map Grid.ofRows
private theorem box5148_4_gram23_run0_eq : (box5148_4_gram21_right.bind (run row5148Orientation.signs 2 0x87a34210)) = box5148_4_gram23_run0 := by decide +kernel

private theorem box5148_4_gram23_run : box5148_4_gram21_right.bind (run row5148Orientation.signs 2 0x87a34210) = box5148_4_gram23_run0 :=
  box5148_4_gram23_run0_eq

private def box5148_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram23_run0 0 0 2 10 (182168797330018) false).map Grid.toRows)
private def box5148_4_gram23_left : Option (Grid 12) := box5148_4_gram23_leftRows.map Grid.ofRows
private theorem box5148_4_gram23_left_eq : splitChild? row5148Orientation.signs box5148_4_gram23_run0 0 0 2 10 (182168797330018) false = box5148_4_gram23_left := by decide +kernel

private def box5148_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram23_run0 0 0 2 10 (182168797330018) true).map Grid.toRows)
private def box5148_4_gram23_right : Option (Grid 12) := box5148_4_gram23_rightRows.map Grid.ofRows
private theorem box5148_4_gram23_right_eq : splitChild? row5148Orientation.signs box5148_4_gram23_run0 0 0 2 10 (182168797330018) true = box5148_4_gram23_right := by decide +kernel

private def box5148_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram23_left.bind (run row5148Orientation.signs 8 0x324142a3a4834321423042a8a4838243a43140314321423042a8a483a1324031432142a8a162))).map Grid.toRows)
private def box5148_4_gram24_run0 : Option (Grid 12) := box5148_4_gram24_run0Rows.map Grid.ofRows
private theorem box5148_4_gram24_run0_eq : (box5148_4_gram23_left.bind (run row5148Orientation.signs 8 0x324142a3a4834321423042a8a4838243a43140314321423042a8a483a1324031432142a8a162)) = box5148_4_gram24_run0 := by decide +kernel

private def box5148_4_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram24_run0.bind (run row5148Orientation.signs 8 0x324142a3a4834321423042a8a4838243a43140314321))).map Grid.toRows)
private def box5148_4_gram24_run8 : Option (Grid 12) := box5148_4_gram24_run8Rows.map Grid.ofRows
private theorem box5148_4_gram24_run8_eq : (box5148_4_gram24_run0.bind (run row5148Orientation.signs 8 0x324142a3a4834321423042a8a4838243a43140314321)) = box5148_4_gram24_run8 := by decide +kernel

private def box5148_4_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram24_run8.bind (run row5148Orientation.signs 3 0x324142a3a483))).map Grid.toRows)
private def box5148_4_gram24_run16 : Option (Grid 12) := box5148_4_gram24_run16Rows.map Grid.ofRows
private theorem box5148_4_gram24_run16_eq : (box5148_4_gram24_run8.bind (run row5148Orientation.signs 3 0x324142a3a483)) = box5148_4_gram24_run16 := by decide +kernel

private theorem box5148_4_gram24_run : box5148_4_gram23_left.bind (run row5148Orientation.signs 19 0x324142a3a4834321423042a8a4838243a43140314321423042a8a483a1324031432142a8a162) = box5148_4_gram24_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0x324142a3a4834321423042a8a4838243a43140314321423042a8a483a1324031432142a8a162 box5148_4_gram24_run0_eq (run_from_eq row5148Orientation.signs 8 3 0x324142a3a4834321423042a8a4838243a43140314321 box5148_4_gram24_run8_eq (box5148_4_gram24_run16_eq))

def box5148_4_gram24 : Tree 12 := .close 19 0x324142a3a4834321423042a8a4838243a43140314321423042a8a483a1324031432142a8a162
private theorem box5148_4_gram24_checked : box5148_4_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram24_run (by decide +kernel)

private def box5148_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram23_right.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a25362806250624031432142a882a365a2a062a652a632))).map Grid.toRows)
private def box5148_4_gram25_run0 : Option (Grid 12) := box5148_4_gram25_run0Rows.map Grid.ofRows
private theorem box5148_4_gram25_run0_eq : (box5148_4_gram23_right.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a25362806250624031432142a882a365a2a062a652a632)) = box5148_4_gram25_run0 := by decide +kernel

private def box5148_4_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram25_run0.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a2536280625062))).map Grid.toRows)
private def box5148_4_gram25_run8 : Option (Grid 12) := box5148_4_gram25_run8Rows.map Grid.ofRows
private theorem box5148_4_gram25_run8_eq : (box5148_4_gram25_run0.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a2536280625062)) = box5148_4_gram25_run8 := by decide +kernel

private def box5148_4_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram25_run8.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031))).map Grid.toRows)
private def box5148_4_gram25_run16 : Option (Grid 12) := box5148_4_gram25_run16Rows.map Grid.ofRows
private theorem box5148_4_gram25_run16_eq : (box5148_4_gram25_run8.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031)) = box5148_4_gram25_run16 := by decide +kernel

private def box5148_4_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram25_run16.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321))).map Grid.toRows)
private def box5148_4_gram25_run24 : Option (Grid 12) := box5148_4_gram25_run24Rows.map Grid.ofRows
private theorem box5148_4_gram25_run24_eq : (box5148_4_gram25_run16.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321)) = box5148_4_gram25_run24 := by decide +kernel

private def box5148_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram25_run24.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483))).map Grid.toRows)
private def box5148_4_gram25_run32 : Option (Grid 12) := box5148_4_gram25_run32Rows.map Grid.ofRows
private theorem box5148_4_gram25_run32_eq : (box5148_4_gram25_run24.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483)) = box5148_4_gram25_run32 := by decide +kernel

private def box5148_4_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram25_run32.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a48382438143))).map Grid.toRows)
private def box5148_4_gram25_run40 : Option (Grid 12) := box5148_4_gram25_run40Rows.map Grid.ofRows
private theorem box5148_4_gram25_run40_eq : (box5148_4_gram25_run32.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a48382438143)) = box5148_4_gram25_run40 := by decide +kernel

private def box5148_4_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram25_run40.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241))).map Grid.toRows)
private def box5148_4_gram25_run48 : Option (Grid 12) := box5148_4_gram25_run48Rows.map Grid.ofRows
private theorem box5148_4_gram25_run48_eq : (box5148_4_gram25_run40.bind (run row5148Orientation.signs 8 0x316261525132532053a750a77583a04385a251428241)) = box5148_4_gram25_run48 := by decide +kernel

private def box5148_4_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram25_run48.bind (run row5148Orientation.signs 3 0x316261525132))).map Grid.toRows)
private def box5148_4_gram25_run56 : Option (Grid 12) := box5148_4_gram25_run56Rows.map Grid.ofRows
private theorem box5148_4_gram25_run56_eq : (box5148_4_gram25_run48.bind (run row5148Orientation.signs 3 0x316261525132)) = box5148_4_gram25_run56 := by decide +kernel

private theorem box5148_4_gram25_run : box5148_4_gram23_right.bind (run row5148Orientation.signs 59 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a25362806250624031432142a882a365a2a062a652a632) = box5148_4_gram25_run56 :=
  run_from_eq row5148Orientation.signs 8 51 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a25362806250624031432142a882a365a2a062a652a632 box5148_4_gram25_run0_eq (run_from_eq row5148Orientation.signs 8 43 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a2536280625062 box5148_4_gram25_run8_eq (run_from_eq row5148Orientation.signs 8 35 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031 box5148_4_gram25_run16_eq (run_from_eq row5148Orientation.signs 8 27 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321 box5148_4_gram25_run24_eq (run_from_eq row5148Orientation.signs 8 19 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483 box5148_4_gram25_run32_eq (run_from_eq row5148Orientation.signs 8 11 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a48382438143 box5148_4_gram25_run40_eq (run_from_eq row5148Orientation.signs 8 3 0x316261525132532053a750a77583a04385a251428241 box5148_4_gram25_run48_eq (box5148_4_gram25_run56_eq)))))))

def box5148_4_gram25 : Tree 12 := .close 59 0x316261525132532053a750a77583a04385a251428241403143217580423042a8a4838243814381628062824140314321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a25362806250624031432142a882a365a2a062a652a632
private theorem box5148_4_gram25_checked : box5148_4_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box5148_4_gram25_run (by decide +kernel)

def box5148_4_gram23 : Tree 12 := .split 2 0x87a34210 2 10 (182168797330018) box5148_4_gram24 box5148_4_gram25
private theorem box5148_4_gram23_checked : box5148_4_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box5148_4_gram23_run box5148_4_gram23_left_eq box5148_4_gram23_right_eq box5148_4_gram24_checked box5148_4_gram25_checked

def box5148_4_gram21 : Tree 12 := .split 12 0x403143818162603221303210826321303210213032102130 3 10 (-110410416425343) box5148_4_gram22 box5148_4_gram23
private theorem box5148_4_gram21_checked : box5148_4_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box5148_4_gram21_run box5148_4_gram21_left_eq box5148_4_gram21_right_eq box5148_4_gram22_checked box5148_4_gram23_checked

def box5148_4_gram15 : Tree 12 := .split 1 0xa652 2 3 (79665673219826) box5148_4_gram16 box5148_4_gram21
private theorem box5148_4_gram15_checked : box5148_4_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_4_gram15_run box5148_4_gram15_left_eq box5148_4_gram15_right_eq box5148_4_gram16_checked box5148_4_gram21_checked

def box5148_4_gram9 : Tree 12 := .split 8 0xa38787a3a683a38787a3a387a483a163 2 10 (158702531986860) box5148_4_gram10 box5148_4_gram15
private theorem box5148_4_gram9_checked : box5148_4_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_4_gram9_run box5148_4_gram9_left_eq box5148_4_gram9_right_eq box5148_4_gram10_checked box5148_4_gram15_checked

private def box5148_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_4_gram26_run0 : Option (Grid 12) := box5148_4_gram26_run0Rows.map Grid.ofRows
private theorem box5148_4_gram26_run0_eq : (box5148_4_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_4_gram26_run0 := by decide +kernel

private theorem box5148_4_gram26_run : box5148_4_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_4_gram26_run0 :=
  box5148_4_gram26_run0_eq

private def box5148_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram26_run0 0 0 2 10 (158702531986860) false).map Grid.toRows)
private def box5148_4_gram26_left : Option (Grid 12) := box5148_4_gram26_leftRows.map Grid.ofRows
private theorem box5148_4_gram26_left_eq : splitChild? row5148Orientation.signs box5148_4_gram26_run0 0 0 2 10 (158702531986860) false = box5148_4_gram26_left := by decide +kernel

private def box5148_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram26_run0 0 0 2 10 (158702531986860) true).map Grid.toRows)
private def box5148_4_gram26_right : Option (Grid 12) := box5148_4_gram26_rightRows.map Grid.ofRows
private theorem box5148_4_gram26_right_eq : splitChild? row5148Orientation.signs box5148_4_gram26_run0 0 0 2 10 (158702531986860) true = box5148_4_gram26_right := by decide +kernel

private def box5148_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram26_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32))).map Grid.toRows)
private def box5148_4_gram27_run0 : Option (Grid 12) := box5148_4_gram27_run0Rows.map Grid.ofRows
private theorem box5148_4_gram27_run0_eq : (box5148_4_gram26_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32)) = box5148_4_gram27_run0 := by decide +kernel

private theorem box5148_4_gram27_run : box5148_4_gram26_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32) = box5148_4_gram27_run0 :=
  box5148_4_gram27_run0_eq

private def box5148_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram27_run0 0 0 2 3 (79665673219826) false).map Grid.toRows)
private def box5148_4_gram27_left : Option (Grid 12) := box5148_4_gram27_leftRows.map Grid.ofRows
private theorem box5148_4_gram27_left_eq : splitChild? row5148Orientation.signs box5148_4_gram27_run0 0 0 2 3 (79665673219826) false = box5148_4_gram27_left := by decide +kernel

private def box5148_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram27_run0 0 0 2 3 (79665673219826) true).map Grid.toRows)
private def box5148_4_gram27_right : Option (Grid 12) := box5148_4_gram27_rightRows.map Grid.ofRows
private theorem box5148_4_gram27_right_eq : splitChild? row5148Orientation.signs box5148_4_gram27_run0 0 0 2 3 (79665673219826) true = box5148_4_gram27_right := by decide +kernel

private def box5148_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram27_left.bind (run row5148Orientation.signs 3 0x32a882a38263))).map Grid.toRows)
private def box5148_4_gram28_run0 : Option (Grid 12) := box5148_4_gram28_run0Rows.map Grid.ofRows
private theorem box5148_4_gram28_run0_eq : (box5148_4_gram27_left.bind (run row5148Orientation.signs 3 0x32a882a38263)) = box5148_4_gram28_run0 := by decide +kernel

private theorem box5148_4_gram28_run : box5148_4_gram27_left.bind (run row5148Orientation.signs 3 0x32a882a38263) = box5148_4_gram28_run0 :=
  box5148_4_gram28_run0_eq

def box5148_4_gram28 : Tree 12 := .close 3 0x32a882a38263
private theorem box5148_4_gram28_checked : box5148_4_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram28_run (by decide +kernel)

private def box5148_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram27_right.bind (run row5148Orientation.signs 8 0xba60a630a0b7b0a7b063b362ba32a032603232102130))).map Grid.toRows)
private def box5148_4_gram29_run0 : Option (Grid 12) := box5148_4_gram29_run0Rows.map Grid.ofRows
private theorem box5148_4_gram29_run0_eq : (box5148_4_gram27_right.bind (run row5148Orientation.signs 8 0xba60a630a0b7b0a7b063b362ba32a032603232102130)) = box5148_4_gram29_run0 := by decide +kernel

private def box5148_4_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram29_run0.bind (run row5148Orientation.signs 3 0xba60a630a0b7))).map Grid.toRows)
private def box5148_4_gram29_run8 : Option (Grid 12) := box5148_4_gram29_run8Rows.map Grid.ofRows
private theorem box5148_4_gram29_run8_eq : (box5148_4_gram29_run0.bind (run row5148Orientation.signs 3 0xba60a630a0b7)) = box5148_4_gram29_run8 := by decide +kernel

private theorem box5148_4_gram29_run : box5148_4_gram27_right.bind (run row5148Orientation.signs 11 0xba60a630a0b7b0a7b063b362ba32a032603232102130) = box5148_4_gram29_run8 :=
  run_from_eq row5148Orientation.signs 8 3 0xba60a630a0b7b0a7b063b362ba32a032603232102130 box5148_4_gram29_run0_eq (box5148_4_gram29_run8_eq)

def box5148_4_gram29 : Tree 12 := .close 11 0xba60a630a0b7b0a7b063b362ba32a032603232102130
private theorem box5148_4_gram29_checked : box5148_4_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box5148_4_gram29_run (by decide +kernel)

def box5148_4_gram27 : Tree 12 := .split 3 0xa062a6b2ba32 2 3 (79665673219826) box5148_4_gram28 box5148_4_gram29
private theorem box5148_4_gram27_checked : box5148_4_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box5148_4_gram27_run box5148_4_gram27_left_eq box5148_4_gram27_right_eq box5148_4_gram28_checked box5148_4_gram29_checked

private def box5148_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram26_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_4_gram30_run0 : Option (Grid 12) := box5148_4_gram30_run0Rows.map Grid.ofRows
private theorem box5148_4_gram30_run0_eq : (box5148_4_gram26_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_4_gram30_run0 := by decide +kernel

private theorem box5148_4_gram30_run : box5148_4_gram26_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_4_gram30_run0 :=
  box5148_4_gram30_run0_eq

private def box5148_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram30_run0 0 0 2 3 (79665673219826) false).map Grid.toRows)
private def box5148_4_gram30_left : Option (Grid 12) := box5148_4_gram30_leftRows.map Grid.ofRows
private theorem box5148_4_gram30_left_eq : splitChild? row5148Orientation.signs box5148_4_gram30_run0 0 0 2 3 (79665673219826) false = box5148_4_gram30_left := by decide +kernel

private def box5148_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram30_run0 0 0 2 3 (79665673219826) true).map Grid.toRows)
private def box5148_4_gram30_right : Option (Grid 12) := box5148_4_gram30_rightRows.map Grid.ofRows
private theorem box5148_4_gram30_right_eq : splitChild? row5148Orientation.signs box5148_4_gram30_run0 0 0 2 3 (79665673219826) true = box5148_4_gram30_right := by decide +kernel

private def box5148_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram30_left.bind (run row5148Orientation.signs 2 0x8263b362))).map Grid.toRows)
private def box5148_4_gram31_run0 : Option (Grid 12) := box5148_4_gram31_run0Rows.map Grid.ofRows
private theorem box5148_4_gram31_run0_eq : (box5148_4_gram30_left.bind (run row5148Orientation.signs 2 0x8263b362)) = box5148_4_gram31_run0 := by decide +kernel

private theorem box5148_4_gram31_run : box5148_4_gram30_left.bind (run row5148Orientation.signs 2 0x8263b362) = box5148_4_gram31_run0 :=
  box5148_4_gram31_run0_eq

private def box5148_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram31_run0 0 0 3 10 (-49466378692680) false).map Grid.toRows)
private def box5148_4_gram31_left : Option (Grid 12) := box5148_4_gram31_leftRows.map Grid.ofRows
private theorem box5148_4_gram31_left_eq : splitChild? row5148Orientation.signs box5148_4_gram31_run0 0 0 3 10 (-49466378692680) false = box5148_4_gram31_left := by decide +kernel

private def box5148_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram31_run0 0 0 3 10 (-49466378692680) true).map Grid.toRows)
private def box5148_4_gram31_right : Option (Grid 12) := box5148_4_gram31_rightRows.map Grid.ofRows
private theorem box5148_4_gram31_right_eq : splitChild? row5148Orientation.signs box5148_4_gram31_run0 0 0 3 10 (-49466378692680) true = box5148_4_gram31_right := by decide +kernel

private def box5148_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram31_left.bind (run row5148Orientation.signs 8 0xb0a8ba32b832b3a783b632b6b28682b3b8a3ba32b3a783b6ba32b832b3a7ba32))).map Grid.toRows)
private def box5148_4_gram32_run0 : Option (Grid 12) := box5148_4_gram32_run0Rows.map Grid.ofRows
private theorem box5148_4_gram32_run0_eq : (box5148_4_gram31_left.bind (run row5148Orientation.signs 8 0xb0a8ba32b832b3a783b632b6b28682b3b8a3ba32b3a783b6ba32b832b3a7ba32)) = box5148_4_gram32_run0 := by decide +kernel

private def box5148_4_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram32_run0.bind (run row5148Orientation.signs 8 0xb0a8ba32b832b3a783b632b6b28682b3))).map Grid.toRows)
private def box5148_4_gram32_run8 : Option (Grid 12) := box5148_4_gram32_run8Rows.map Grid.ofRows
private theorem box5148_4_gram32_run8_eq : (box5148_4_gram32_run0.bind (run row5148Orientation.signs 8 0xb0a8ba32b832b3a783b632b6b28682b3)) = box5148_4_gram32_run8 := by decide +kernel

private theorem box5148_4_gram32_run : box5148_4_gram31_left.bind (run row5148Orientation.signs 16 0xb0a8ba32b832b3a783b632b6b28682b3b8a3ba32b3a783b6ba32b832b3a7ba32) = box5148_4_gram32_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0xb0a8ba32b832b3a783b632b6b28682b3b8a3ba32b3a783b6ba32b832b3a7ba32 box5148_4_gram32_run0_eq (box5148_4_gram32_run8_eq)

def box5148_4_gram32 : Tree 12 := .close 16 0xb0a8ba32b832b3a783b632b6b28682b3b8a3ba32b3a783b6ba32b832b3a7ba32
private theorem box5148_4_gram32_checked : box5148_4_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram32_run (by decide +kernel)

private def box5148_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram31_right.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_4_gram33_run0 : Option (Grid 12) := box5148_4_gram33_run0Rows.map Grid.ofRows
private theorem box5148_4_gram33_run0_eq : (box5148_4_gram31_right.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_4_gram33_run0 := by decide +kernel

private theorem box5148_4_gram33_run : box5148_4_gram31_right.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_4_gram33_run0 :=
  box5148_4_gram33_run0_eq

def box5148_4_gram33 : Tree 12 := .close 2 0x328682a3
private theorem box5148_4_gram33_checked : box5148_4_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box5148_4_gram33_run (by decide +kernel)

def box5148_4_gram31 : Tree 12 := .split 2 0x8263b362 3 10 (-49466378692680) box5148_4_gram32 box5148_4_gram33
private theorem box5148_4_gram31_checked : box5148_4_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box5148_4_gram31_run box5148_4_gram31_left_eq box5148_4_gram31_right_eq box5148_4_gram32_checked box5148_4_gram33_checked

private def box5148_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram30_right.bind (run row5148Orientation.signs 8 0xb36232108263213032102130321021303210213032102130))).map Grid.toRows)
private def box5148_4_gram34_run0 : Option (Grid 12) := box5148_4_gram34_run0Rows.map Grid.ofRows
private theorem box5148_4_gram34_run0_eq : (box5148_4_gram30_right.bind (run row5148Orientation.signs 8 0xb36232108263213032102130321021303210213032102130)) = box5148_4_gram34_run0 := by decide +kernel

private def box5148_4_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram34_run0.bind (run row5148Orientation.signs 4 0xb362321082632130))).map Grid.toRows)
private def box5148_4_gram34_run8 : Option (Grid 12) := box5148_4_gram34_run8Rows.map Grid.ofRows
private theorem box5148_4_gram34_run8_eq : (box5148_4_gram34_run0.bind (run row5148Orientation.signs 4 0xb362321082632130)) = box5148_4_gram34_run8 := by decide +kernel

private theorem box5148_4_gram34_run : box5148_4_gram30_right.bind (run row5148Orientation.signs 12 0xb36232108263213032102130321021303210213032102130) = box5148_4_gram34_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0xb36232108263213032102130321021303210213032102130 box5148_4_gram34_run0_eq (box5148_4_gram34_run8_eq)

private def box5148_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram34_run8 0 0 3 10 (-49466378692680) false).map Grid.toRows)
private def box5148_4_gram34_left : Option (Grid 12) := box5148_4_gram34_leftRows.map Grid.ofRows
private theorem box5148_4_gram34_left_eq : splitChild? row5148Orientation.signs box5148_4_gram34_run8 0 0 3 10 (-49466378692680) false = box5148_4_gram34_left := by decide +kernel

private def box5148_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram34_run8 0 0 3 10 (-49466378692680) true).map Grid.toRows)
private def box5148_4_gram34_right : Option (Grid 12) := box5148_4_gram34_rightRows.map Grid.ofRows
private theorem box5148_4_gram34_right_eq : splitChild? row5148Orientation.signs box5148_4_gram34_run8 0 0 3 10 (-49466378692680) true = box5148_4_gram34_right := by decide +kernel

private def box5148_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram34_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_4_gram35_run0 : Option (Grid 12) := box5148_4_gram35_run0Rows.map Grid.ofRows
private theorem box5148_4_gram35_run0_eq : (box5148_4_gram34_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_4_gram35_run0 := by decide +kernel

private theorem box5148_4_gram35_run : box5148_4_gram34_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_4_gram35_run0 :=
  box5148_4_gram35_run0_eq

private def box5148_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram35_run0 0 0 2 10 (182168797330018) false).map Grid.toRows)
private def box5148_4_gram35_left : Option (Grid 12) := box5148_4_gram35_leftRows.map Grid.ofRows
private theorem box5148_4_gram35_left_eq : splitChild? row5148Orientation.signs box5148_4_gram35_run0 0 0 2 10 (182168797330018) false = box5148_4_gram35_left := by decide +kernel

private def box5148_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram35_run0 0 0 2 10 (182168797330018) true).map Grid.toRows)
private def box5148_4_gram35_right : Option (Grid 12) := box5148_4_gram35_rightRows.map Grid.ofRows
private theorem box5148_4_gram35_right_eq : splitChild? row5148Orientation.signs box5148_4_gram35_run0 0 0 2 10 (182168797330018) true = box5148_4_gram35_right := by decide +kernel

private def box5148_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram35_left.bind (run row5148Orientation.signs 8 0x53bab3a753a7b586b8a385a375a3ba83b87365a253a25362ba32b832b3a7a6b285a265a2ba32))).map Grid.toRows)
private def box5148_4_gram36_run0 : Option (Grid 12) := box5148_4_gram36_run0Rows.map Grid.ofRows
private theorem box5148_4_gram36_run0_eq : (box5148_4_gram35_left.bind (run row5148Orientation.signs 8 0x53bab3a753a7b586b8a385a375a3ba83b87365a253a25362ba32b832b3a7a6b285a265a2ba32)) = box5148_4_gram36_run0 := by decide +kernel

private def box5148_4_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram36_run0.bind (run row5148Orientation.signs 8 0x53bab3a753a7b586b8a385a375a3ba83b87365a253a2))).map Grid.toRows)
private def box5148_4_gram36_run8 : Option (Grid 12) := box5148_4_gram36_run8Rows.map Grid.ofRows
private theorem box5148_4_gram36_run8_eq : (box5148_4_gram36_run0.bind (run row5148Orientation.signs 8 0x53bab3a753a7b586b8a385a375a3ba83b87365a253a2)) = box5148_4_gram36_run8 := by decide +kernel

private def box5148_4_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram36_run8.bind (run row5148Orientation.signs 3 0x53bab3a753a7))).map Grid.toRows)
private def box5148_4_gram36_run16 : Option (Grid 12) := box5148_4_gram36_run16Rows.map Grid.ofRows
private theorem box5148_4_gram36_run16_eq : (box5148_4_gram36_run8.bind (run row5148Orientation.signs 3 0x53bab3a753a7)) = box5148_4_gram36_run16 := by decide +kernel

private theorem box5148_4_gram36_run : box5148_4_gram35_left.bind (run row5148Orientation.signs 19 0x53bab3a753a7b586b8a385a375a3ba83b87365a253a25362ba32b832b3a7a6b285a265a2ba32) = box5148_4_gram36_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0x53bab3a753a7b586b8a385a375a3ba83b87365a253a25362ba32b832b3a7a6b285a265a2ba32 box5148_4_gram36_run0_eq (run_from_eq row5148Orientation.signs 8 3 0x53bab3a753a7b586b8a385a375a3ba83b87365a253a2 box5148_4_gram36_run8_eq (box5148_4_gram36_run16_eq))

def box5148_4_gram36 : Tree 12 := .close 19 0x53bab3a753a7b586b8a385a375a3ba83b87365a253a25362ba32b832b3a7a6b285a265a2ba32
private theorem box5148_4_gram36_checked : box5148_4_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram36_run (by decide +kernel)

private def box5148_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram35_right.bind (run row5148Orientation.signs 8 0xa53253a7758375a853a785a375a353a2536285a265a2a652))).map Grid.toRows)
private def box5148_4_gram37_run0 : Option (Grid 12) := box5148_4_gram37_run0Rows.map Grid.ofRows
private theorem box5148_4_gram37_run0_eq : (box5148_4_gram35_right.bind (run row5148Orientation.signs 8 0xa53253a7758375a853a785a375a353a2536285a265a2a652)) = box5148_4_gram37_run0 := by decide +kernel

private def box5148_4_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram37_run0.bind (run row5148Orientation.signs 4 0xa53253a7758375a8))).map Grid.toRows)
private def box5148_4_gram37_run8 : Option (Grid 12) := box5148_4_gram37_run8Rows.map Grid.ofRows
private theorem box5148_4_gram37_run8_eq : (box5148_4_gram37_run0.bind (run row5148Orientation.signs 4 0xa53253a7758375a8)) = box5148_4_gram37_run8 := by decide +kernel

private theorem box5148_4_gram37_run : box5148_4_gram35_right.bind (run row5148Orientation.signs 12 0xa53253a7758375a853a785a375a353a2536285a265a2a652) = box5148_4_gram37_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0xa53253a7758375a853a785a375a353a2536285a265a2a652 box5148_4_gram37_run0_eq (box5148_4_gram37_run8_eq)

def box5148_4_gram37 : Tree 12 := .close 12 0xa53253a7758375a853a785a375a353a2536285a265a2a652
private theorem box5148_4_gram37_checked : box5148_4_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box5148_4_gram37_run (by decide +kernel)

def box5148_4_gram35 : Tree 12 := .split 1 0x87a3 2 10 (182168797330018) box5148_4_gram36 box5148_4_gram37
private theorem box5148_4_gram35_checked : box5148_4_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box5148_4_gram35_run box5148_4_gram35_left_eq box5148_4_gram35_right_eq box5148_4_gram36_checked box5148_4_gram37_checked

private theorem box5148_4_gram38_run : box5148_4_gram34_right.bind (run row5148Orientation.signs 0 0x0) = box5148_4_gram34_right :=
  run_from_zero row5148Orientation.signs 0 box5148_4_gram34_right

private def box5148_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram34_right 0 0 2 10 (182168797330018) false).map Grid.toRows)
private def box5148_4_gram38_left : Option (Grid 12) := box5148_4_gram38_leftRows.map Grid.ofRows
private theorem box5148_4_gram38_left_eq : splitChild? row5148Orientation.signs box5148_4_gram34_right 0 0 2 10 (182168797330018) false = box5148_4_gram38_left := by decide +kernel

private def box5148_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_4_gram34_right 0 0 2 10 (182168797330018) true).map Grid.toRows)
private def box5148_4_gram38_right : Option (Grid 12) := box5148_4_gram38_rightRows.map Grid.ofRows
private theorem box5148_4_gram38_right_eq : splitChild? row5148Orientation.signs box5148_4_gram34_right 0 0 2 10 (182168797330018) true = box5148_4_gram38_right := by decide +kernel

private def box5148_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram38_left.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_4_gram39_run0 : Option (Grid 12) := box5148_4_gram39_run0Rows.map Grid.ofRows
private theorem box5148_4_gram39_run0_eq : (box5148_4_gram38_left.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_4_gram39_run0 := by decide +kernel

private theorem box5148_4_gram39_run : box5148_4_gram38_left.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_4_gram39_run0 :=
  box5148_4_gram39_run0_eq

def box5148_4_gram39 : Tree 12 := .close 2 0x328682a3
private theorem box5148_4_gram39_checked : box5148_4_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box5148_4_gram39_run (by decide +kernel)

private def box5148_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_4_gram38_right.bind (run row5148Orientation.signs 8 0x82ba82b6b2a3ba82b382b83282a3ba32))).map Grid.toRows)
private def box5148_4_gram40_run0 : Option (Grid 12) := box5148_4_gram40_run0Rows.map Grid.ofRows
private theorem box5148_4_gram40_run0_eq : (box5148_4_gram38_right.bind (run row5148Orientation.signs 8 0x82ba82b6b2a3ba82b382b83282a3ba32)) = box5148_4_gram40_run0 := by decide +kernel

private theorem box5148_4_gram40_run : box5148_4_gram38_right.bind (run row5148Orientation.signs 8 0x82ba82b6b2a3ba82b382b83282a3ba32) = box5148_4_gram40_run0 :=
  box5148_4_gram40_run0_eq

def box5148_4_gram40 : Tree 12 := .close 8 0x82ba82b6b2a3ba82b382b83282a3ba32
private theorem box5148_4_gram40_checked : box5148_4_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box5148_4_gram40_run (by decide +kernel)

def box5148_4_gram38 : Tree 12 := .split 0 0x0 2 10 (182168797330018) box5148_4_gram39 box5148_4_gram40
private theorem box5148_4_gram38_checked : box5148_4_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box5148_4_gram38_run box5148_4_gram38_left_eq box5148_4_gram38_right_eq box5148_4_gram39_checked box5148_4_gram40_checked

def box5148_4_gram34 : Tree 12 := .split 12 0xb36232108263213032102130321021303210213032102130 3 10 (-49466378692680) box5148_4_gram35 box5148_4_gram38
private theorem box5148_4_gram34_checked : box5148_4_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram30_right = true :=
  Tree.checkToFrom_split_eq box5148_4_gram34_run box5148_4_gram34_left_eq box5148_4_gram34_right_eq box5148_4_gram35_checked box5148_4_gram38_checked

def box5148_4_gram30 : Tree 12 := .split 1 0xa652 2 3 (79665673219826) box5148_4_gram31 box5148_4_gram34
private theorem box5148_4_gram30_checked : box5148_4_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box5148_4_gram30_run box5148_4_gram30_left_eq box5148_4_gram30_right_eq box5148_4_gram31_checked box5148_4_gram34_checked

def box5148_4_gram26 : Tree 12 := .split 2 0x53a7a073 2 10 (158702531986860) box5148_4_gram27 box5148_4_gram30
private theorem box5148_4_gram26_checked : box5148_4_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_4_gram26_run box5148_4_gram26_left_eq box5148_4_gram26_right_eq box5148_4_gram27_checked box5148_4_gram30_checked

def box5148_4_gram8 : Tree 12 := .split 10 0x3210603221303210326121303210326121303210 3 10 (-81027817457450) box5148_4_gram9 box5148_4_gram26
private theorem box5148_4_gram8_checked : box5148_4_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_4_gram8_run box5148_4_gram8_left_eq box5148_4_gram8_right_eq box5148_4_gram9_checked box5148_4_gram26_checked

def box5148_4_gram0 : Tree 12 := .split 3 0x438132612130 2 10 (111770001300543) box5148_4_gram1 box5148_4_gram8
private theorem box5148_4_gram0_checked : box5148_4_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_4_start = true :=
  Tree.checkToFrom_split_eq box5148_4_gram0_run box5148_4_gram0_left_eq box5148_4_gram0_right_eq box5148_4_gram1_checked box5148_4_gram8_checked

def box5148_4 : CoherenceTree 12 := .box box5148_4_gram0

theorem box5148_4_checked : box5148_4.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box5148_4_gram0)
    box5148_4_start_eq box5148_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
