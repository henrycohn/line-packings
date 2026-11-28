module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5148_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box5148_5_start : Option (Grid 12) := box5148_5_startRows.map Grid.ofRows
private theorem box5148_5_start_eq : (some (angleStart row5148Pattern row5148Cuts (205635062673177, 206004498580110))) = box5148_5_start := by decide +kernel

private def box5148_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_start.bind (run row5148Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box5148_5_gram0_run0 : Option (Grid 12) := box5148_5_gram0_run0Rows.map Grid.ofRows
private theorem box5148_5_gram0_run0_eq : (box5148_5_start.bind (run row5148Orientation.signs 2 0x40314381)) = box5148_5_gram0_run0 := by decide +kernel

private theorem box5148_5_gram0_run : box5148_5_start.bind (run row5148Orientation.signs 2 0x40314381) = box5148_5_gram0_run0 :=
  box5148_5_gram0_run0_eq

private def box5148_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram0_run0 0 0 2 10 (112494026408898) false).map Grid.toRows)
private def box5148_5_gram0_left : Option (Grid 12) := box5148_5_gram0_leftRows.map Grid.ofRows
private theorem box5148_5_gram0_left_eq : splitChild? row5148Orientation.signs box5148_5_gram0_run0 0 0 2 10 (112494026408898) false = box5148_5_gram0_left := by decide +kernel

private def box5148_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram0_run0 0 0 2 10 (112494026408898) true).map Grid.toRows)
private def box5148_5_gram0_right : Option (Grid 12) := box5148_5_gram0_rightRows.map Grid.ofRows
private theorem box5148_5_gram0_right_eq : splitChild? row5148Orientation.signs box5148_5_gram0_run0 0 0 2 10 (112494026408898) true = box5148_5_gram0_right := by decide +kernel

private def box5148_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram0_left.bind (run row5148Orientation.signs 8 0x60323210213032612130321021303210326121303210326121303210))).map Grid.toRows)
private def box5148_5_gram1_run0 : Option (Grid 12) := box5148_5_gram1_run0Rows.map Grid.ofRows
private theorem box5148_5_gram1_run0_eq : (box5148_5_gram0_left.bind (run row5148Orientation.signs 8 0x60323210213032612130321021303210326121303210326121303210)) = box5148_5_gram1_run0 := by decide +kernel

private def box5148_5_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram1_run0.bind (run row5148Orientation.signs 6 0x603232102130326121303210))).map Grid.toRows)
private def box5148_5_gram1_run8 : Option (Grid 12) := box5148_5_gram1_run8Rows.map Grid.ofRows
private theorem box5148_5_gram1_run8_eq : (box5148_5_gram1_run0.bind (run row5148Orientation.signs 6 0x603232102130326121303210)) = box5148_5_gram1_run8 := by decide +kernel

private theorem box5148_5_gram1_run : box5148_5_gram0_left.bind (run row5148Orientation.signs 14 0x60323210213032612130321021303210326121303210326121303210) = box5148_5_gram1_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x60323210213032612130321021303210326121303210326121303210 box5148_5_gram1_run0_eq (box5148_5_gram1_run8_eq)

private def box5148_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram1_run8 0 0 3 10 (-81660115695471) false).map Grid.toRows)
private def box5148_5_gram1_left : Option (Grid 12) := box5148_5_gram1_leftRows.map Grid.ofRows
private theorem box5148_5_gram1_left_eq : splitChild? row5148Orientation.signs box5148_5_gram1_run8 0 0 3 10 (-81660115695471) false = box5148_5_gram1_left := by decide +kernel

private def box5148_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram1_run8 0 0 3 10 (-81660115695471) true).map Grid.toRows)
private def box5148_5_gram1_right : Option (Grid 12) := box5148_5_gram1_rightRows.map Grid.ofRows
private theorem box5148_5_gram1_right_eq : splitChild? row5148Orientation.signs box5148_5_gram1_run8 0 0 3 10 (-81660115695471) true = box5148_5_gram1_right := by decide +kernel

private def box5148_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram1_left.bind (run row5148Orientation.signs 8 0xa162a38787a3a683a38787a3a387a163))).map Grid.toRows)
private def box5148_5_gram2_run0 : Option (Grid 12) := box5148_5_gram2_run0Rows.map Grid.ofRows
private theorem box5148_5_gram2_run0_eq : (box5148_5_gram1_left.bind (run row5148Orientation.signs 8 0xa162a38787a3a683a38787a3a387a163)) = box5148_5_gram2_run0 := by decide +kernel

private theorem box5148_5_gram2_run : box5148_5_gram1_left.bind (run row5148Orientation.signs 8 0xa162a38787a3a683a38787a3a387a163) = box5148_5_gram2_run0 :=
  box5148_5_gram2_run0_eq

private def box5148_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram2_run0 0 0 2 10 (65738790323292) false).map Grid.toRows)
private def box5148_5_gram2_left : Option (Grid 12) := box5148_5_gram2_leftRows.map Grid.ofRows
private theorem box5148_5_gram2_left_eq : splitChild? row5148Orientation.signs box5148_5_gram2_run0 0 0 2 10 (65738790323292) false = box5148_5_gram2_left := by decide +kernel

private def box5148_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram2_run0 0 0 2 10 (65738790323292) true).map Grid.toRows)
private def box5148_5_gram2_right : Option (Grid 12) := box5148_5_gram2_rightRows.map Grid.ofRows
private theorem box5148_5_gram2_right_eq : splitChild? row5148Orientation.signs box5148_5_gram2_run0 0 0 2 10 (65738790323292) true = box5148_5_gram2_right := by decide +kernel

private def box5148_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621))).map Grid.toRows)
private def box5148_5_gram3_run0 : Option (Grid 12) := box5148_5_gram3_run0Rows.map Grid.ofRows
private theorem box5148_5_gram3_run0_eq : (box5148_5_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621)) = box5148_5_gram3_run0 := by decide +kernel

private theorem box5148_5_gram3_run : box5148_5_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621) = box5148_5_gram3_run0 :=
  box5148_5_gram3_run0_eq

def box5148_5_gram3 : Tree 12 := .close 5 0xa3b2b3a2ba62ba32a621
private theorem box5148_5_gram3_checked : box5148_5_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram3_run (by decide +kernel)

private def box5148_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162))).map Grid.toRows)
private def box5148_5_gram4_run0 : Option (Grid 12) := box5148_5_gram4_run0Rows.map Grid.ofRows
private theorem box5148_5_gram4_run0_eq : (box5148_5_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162)) = box5148_5_gram4_run0 := by decide +kernel

private theorem box5148_5_gram4_run : box5148_5_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162) = box5148_5_gram4_run0 :=
  box5148_5_gram4_run0_eq

private def box5148_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram4_run0 0 0 2 3 (80429427556316) false).map Grid.toRows)
private def box5148_5_gram4_left : Option (Grid 12) := box5148_5_gram4_leftRows.map Grid.ofRows
private theorem box5148_5_gram4_left_eq : splitChild? row5148Orientation.signs box5148_5_gram4_run0 0 0 2 3 (80429427556316) false = box5148_5_gram4_left := by decide +kernel

private def box5148_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram4_run0 0 0 2 3 (80429427556316) true).map Grid.toRows)
private def box5148_5_gram4_right : Option (Grid 12) := box5148_5_gram4_rightRows.map Grid.ofRows
private theorem box5148_5_gram4_right_eq : splitChild? row5148Orientation.signs box5148_5_gram4_run0 0 0 2 3 (80429427556316) true = box5148_5_gram4_right := by decide +kernel

private def box5148_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram4_left.bind (run row5148Orientation.signs 5 0xb2a3ba73b362a3212130))).map Grid.toRows)
private def box5148_5_gram5_run0 : Option (Grid 12) := box5148_5_gram5_run0Rows.map Grid.ofRows
private theorem box5148_5_gram5_run0_eq : (box5148_5_gram4_left.bind (run row5148Orientation.signs 5 0xb2a3ba73b362a3212130)) = box5148_5_gram5_run0 := by decide +kernel

private theorem box5148_5_gram5_run : box5148_5_gram4_left.bind (run row5148Orientation.signs 5 0xb2a3ba73b362a3212130) = box5148_5_gram5_run0 :=
  box5148_5_gram5_run0_eq

def box5148_5_gram5 : Tree 12 := .close 5 0xb2a3ba73b362a3212130
private theorem box5148_5_gram5_checked : box5148_5_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram5_run (by decide +kernel)

private def box5148_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram4_right.bind (run row5148Orientation.signs 5 0x321021a3a132a3212130))).map Grid.toRows)
private def box5148_5_gram6_run0 : Option (Grid 12) := box5148_5_gram6_run0Rows.map Grid.ofRows
private theorem box5148_5_gram6_run0_eq : (box5148_5_gram4_right.bind (run row5148Orientation.signs 5 0x321021a3a132a3212130)) = box5148_5_gram6_run0 := by decide +kernel

private theorem box5148_5_gram6_run : box5148_5_gram4_right.bind (run row5148Orientation.signs 5 0x321021a3a132a3212130) = box5148_5_gram6_run0 :=
  box5148_5_gram6_run0_eq

def box5148_5_gram6 : Tree 12 := .close 5 0x321021a3a132a3212130
private theorem box5148_5_gram6_checked : box5148_5_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_5_gram6_run (by decide +kernel)

def box5148_5_gram4 : Tree 12 := .split 2 0xa132a162 2 3 (80429427556316) box5148_5_gram5 box5148_5_gram6
private theorem box5148_5_gram4_checked : box5148_5_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_5_gram4_run box5148_5_gram4_left_eq box5148_5_gram4_right_eq box5148_5_gram5_checked box5148_5_gram6_checked

def box5148_5_gram2 : Tree 12 := .split 8 0xa162a38787a3a683a38787a3a387a163 2 10 (65738790323292) box5148_5_gram3 box5148_5_gram4
private theorem box5148_5_gram2_checked : box5148_5_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_5_gram2_run box5148_5_gram2_left_eq box5148_5_gram2_right_eq box5148_5_gram3_checked box5148_5_gram4_checked

private def box5148_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b063b362ba32603232a0a062a073a6b2ba32))).map Grid.toRows)
private def box5148_5_gram7_run0 : Option (Grid 12) := box5148_5_gram7_run0Rows.map Grid.ofRows
private theorem box5148_5_gram7_run0_eq : (box5148_5_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b063b362ba32603232a0a062a073a6b2ba32)) = box5148_5_gram7_run0 := by decide +kernel

private def box5148_5_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram7_run0.bind (run row5148Orientation.signs 2 0xb0a7b063))).map Grid.toRows)
private def box5148_5_gram7_run8 : Option (Grid 12) := box5148_5_gram7_run8Rows.map Grid.ofRows
private theorem box5148_5_gram7_run8_eq : (box5148_5_gram7_run0.bind (run row5148Orientation.signs 2 0xb0a7b063)) = box5148_5_gram7_run8 := by decide +kernel

private theorem box5148_5_gram7_run : box5148_5_gram1_right.bind (run row5148Orientation.signs 10 0xb0a7b063b362ba32603232a0a062a073a6b2ba32) = box5148_5_gram7_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xb0a7b063b362ba32603232a0a062a073a6b2ba32 box5148_5_gram7_run0_eq (box5148_5_gram7_run8_eq)

def box5148_5_gram7 : Tree 12 := .close 10 0xb0a7b063b362ba32603232a0a062a073a6b2ba32
private theorem box5148_5_gram7_checked : box5148_5_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_5_gram7_run (by decide +kernel)

def box5148_5_gram1 : Tree 12 := .split 14 0x60323210213032612130321021303210326121303210326121303210 3 10 (-81660115695471) box5148_5_gram2 box5148_5_gram7
private theorem box5148_5_gram1_checked : box5148_5_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_5_gram1_run box5148_5_gram1_left_eq box5148_5_gram1_right_eq box5148_5_gram2_checked box5148_5_gram7_checked

private def box5148_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram0_right.bind (run row5148Orientation.signs 8 0x3210213032106032326121303210326121303210326121303210))).map Grid.toRows)
private def box5148_5_gram8_run0 : Option (Grid 12) := box5148_5_gram8_run0Rows.map Grid.ofRows
private theorem box5148_5_gram8_run0_eq : (box5148_5_gram0_right.bind (run row5148Orientation.signs 8 0x3210213032106032326121303210326121303210326121303210)) = box5148_5_gram8_run0 := by decide +kernel

private def box5148_5_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram8_run0.bind (run row5148Orientation.signs 5 0x32102130321060323261))).map Grid.toRows)
private def box5148_5_gram8_run8 : Option (Grid 12) := box5148_5_gram8_run8Rows.map Grid.ofRows
private theorem box5148_5_gram8_run8_eq : (box5148_5_gram8_run0.bind (run row5148Orientation.signs 5 0x32102130321060323261)) = box5148_5_gram8_run8 := by decide +kernel

private theorem box5148_5_gram8_run : box5148_5_gram0_right.bind (run row5148Orientation.signs 13 0x3210213032106032326121303210326121303210326121303210) = box5148_5_gram8_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x3210213032106032326121303210326121303210326121303210 box5148_5_gram8_run0_eq (box5148_5_gram8_run8_eq)

private def box5148_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram8_run8 0 0 3 10 (-81660115695471) false).map Grid.toRows)
private def box5148_5_gram8_left : Option (Grid 12) := box5148_5_gram8_leftRows.map Grid.ofRows
private theorem box5148_5_gram8_left_eq : splitChild? row5148Orientation.signs box5148_5_gram8_run8 0 0 3 10 (-81660115695471) false = box5148_5_gram8_left := by decide +kernel

private def box5148_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram8_run8 0 0 3 10 (-81660115695471) true).map Grid.toRows)
private def box5148_5_gram8_right : Option (Grid 12) := box5148_5_gram8_rightRows.map Grid.ofRows
private theorem box5148_5_gram8_right_eq : splitChild? row5148Orientation.signs box5148_5_gram8_run8 0 0 3 10 (-81660115695471) true = box5148_5_gram8_right := by decide +kernel

private def box5148_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram8_left.bind (run row5148Orientation.signs 5 0x87a3a683a387a483a163))).map Grid.toRows)
private def box5148_5_gram9_run0 : Option (Grid 12) := box5148_5_gram9_run0Rows.map Grid.ofRows
private theorem box5148_5_gram9_run0_eq : (box5148_5_gram8_left.bind (run row5148Orientation.signs 5 0x87a3a683a387a483a163)) = box5148_5_gram9_run0 := by decide +kernel

private theorem box5148_5_gram9_run : box5148_5_gram8_left.bind (run row5148Orientation.signs 5 0x87a3a683a387a483a163) = box5148_5_gram9_run0 :=
  box5148_5_gram9_run0_eq

private def box5148_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram9_run0 0 0 2 10 (159249262494504) false).map Grid.toRows)
private def box5148_5_gram9_left : Option (Grid 12) := box5148_5_gram9_leftRows.map Grid.ofRows
private theorem box5148_5_gram9_left_eq : splitChild? row5148Orientation.signs box5148_5_gram9_run0 0 0 2 10 (159249262494504) false = box5148_5_gram9_left := by decide +kernel

private def box5148_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram9_run0 0 0 2 10 (159249262494504) true).map Grid.toRows)
private def box5148_5_gram9_right : Option (Grid 12) := box5148_5_gram9_rightRows.map Grid.ofRows
private theorem box5148_5_gram9_right_eq : splitChild? row5148Orientation.signs box5148_5_gram9_run0 0 0 2 10 (159249262494504) true = box5148_5_gram9_right := by decide +kernel

private def box5148_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram9_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_5_gram10_run0 : Option (Grid 12) := box5148_5_gram10_run0Rows.map Grid.ofRows
private theorem box5148_5_gram10_run0_eq : (box5148_5_gram9_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_5_gram10_run0 := by decide +kernel

private theorem box5148_5_gram10_run : box5148_5_gram9_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_5_gram10_run0 :=
  box5148_5_gram10_run0_eq

private def box5148_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram10_run0 0 0 2 3 (80429427556316) false).map Grid.toRows)
private def box5148_5_gram10_left : Option (Grid 12) := box5148_5_gram10_leftRows.map Grid.ofRows
private theorem box5148_5_gram10_left_eq : splitChild? row5148Orientation.signs box5148_5_gram10_run0 0 0 2 3 (80429427556316) false = box5148_5_gram10_left := by decide +kernel

private def box5148_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram10_run0 0 0 2 3 (80429427556316) true).map Grid.toRows)
private def box5148_5_gram10_right : Option (Grid 12) := box5148_5_gram10_rightRows.map Grid.ofRows
private theorem box5148_5_gram10_right_eq : splitChild? row5148Orientation.signs box5148_5_gram10_run0 0 0 2 3 (80429427556316) true = box5148_5_gram10_right := by decide +kernel

private def box5148_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram10_left.bind (run row5148Orientation.signs 8 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387b063a0628062a632a13260323261a03161302130ba738263b362603232612130))).map Grid.toRows)
private def box5148_5_gram11_run0 : Option (Grid 12) := box5148_5_gram11_run0Rows.map Grid.ofRows
private theorem box5148_5_gram11_run0_eq : (box5148_5_gram10_left.bind (run row5148Orientation.signs 8 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387b063a0628062a632a13260323261a03161302130ba738263b362603232612130)) = box5148_5_gram11_run0 := by decide +kernel

private def box5148_5_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram11_run0.bind (run row5148Orientation.signs 8 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387b063a0628062a632a13260323261a031))).map Grid.toRows)
private def box5148_5_gram11_run8 : Option (Grid 12) := box5148_5_gram11_run8Rows.map Grid.ofRows
private theorem box5148_5_gram11_run8_eq : (box5148_5_gram11_run0.bind (run row5148Orientation.signs 8 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387b063a0628062a632a13260323261a031)) = box5148_5_gram11_run8 := by decide +kernel

private def box5148_5_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram11_run8.bind (run row5148Orientation.signs 8 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387))).map Grid.toRows)
private def box5148_5_gram11_run16 : Option (Grid 12) := box5148_5_gram11_run16Rows.map Grid.ofRows
private theorem box5148_5_gram11_run16_eq : (box5148_5_gram11_run8.bind (run row5148Orientation.signs 8 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387)) = box5148_5_gram11_run16 := by decide +kernel

private def box5148_5_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram11_run16.bind (run row5148Orientation.signs 8 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70))).map Grid.toRows)
private def box5148_5_gram11_run24 : Option (Grid 12) := box5148_5_gram11_run24Rows.map Grid.ofRows
private theorem box5148_5_gram11_run24_eq : (box5148_5_gram11_run16.bind (run row5148Orientation.signs 8 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70)) = box5148_5_gram11_run24 := by decide +kernel

private def box5148_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram11_run24.bind (run row5148Orientation.signs 2 0xb063b3a2))).map Grid.toRows)
private def box5148_5_gram11_run32 : Option (Grid 12) := box5148_5_gram11_run32Rows.map Grid.ofRows
private theorem box5148_5_gram11_run32_eq : (box5148_5_gram11_run24.bind (run row5148Orientation.signs 2 0xb063b3a2)) = box5148_5_gram11_run32 := by decide +kernel

private theorem box5148_5_gram11_run : box5148_5_gram10_left.bind (run row5148Orientation.signs 34 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387b063a0628062a632a13260323261a03161302130ba738263b362603232612130) = box5148_5_gram11_run32 :=
  run_from_eq row5148Orientation.signs 8 26 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387b063a0628062a632a13260323261a03161302130ba738263b362603232612130 box5148_5_gram11_run0_eq (run_from_eq row5148Orientation.signs 8 18 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387b063a0628062a632a13260323261a031 box5148_5_gram11_run8_eq (run_from_eq row5148Orientation.signs 8 10 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387 box5148_5_gram11_run16_eq (run_from_eq row5148Orientation.signs 8 2 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70 box5148_5_gram11_run24_eq (box5148_5_gram11_run32_eq))))

private def box5148_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram11_run32 0 0 3 10 (-110195464315936) false).map Grid.toRows)
private def box5148_5_gram11_left : Option (Grid 12) := box5148_5_gram11_leftRows.map Grid.ofRows
private theorem box5148_5_gram11_left_eq : splitChild? row5148Orientation.signs box5148_5_gram11_run32 0 0 3 10 (-110195464315936) false = box5148_5_gram11_left := by decide +kernel

private def box5148_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram11_run32 0 0 3 10 (-110195464315936) true).map Grid.toRows)
private def box5148_5_gram11_right : Option (Grid 12) := box5148_5_gram11_rightRows.map Grid.ofRows
private theorem box5148_5_gram11_right_eq : splitChild? row5148Orientation.signs box5148_5_gram11_run32 0 0 3 10 (-110195464315936) true = box5148_5_gram11_right := by decide +kernel

private def box5148_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram11_left.bind (run row5148Orientation.signs 8 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2b3a25062ba32a132a231a031ba70b3a783a7a38787a365a2b3a2a062a632a132))).map Grid.toRows)
private def box5148_5_gram12_run0 : Option (Grid 12) := box5148_5_gram12_run0Rows.map Grid.ofRows
private theorem box5148_5_gram12_run0_eq : (box5148_5_gram11_left.bind (run row5148Orientation.signs 8 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2b3a25062ba32a132a231a031ba70b3a783a7a38787a365a2b3a2a062a632a132)) = box5148_5_gram12_run0 := by decide +kernel

private def box5148_5_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram12_run0.bind (run row5148Orientation.signs 8 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2b3a25062ba32a132a231a031ba70b3a7))).map Grid.toRows)
private def box5148_5_gram12_run8 : Option (Grid 12) := box5148_5_gram12_run8Rows.map Grid.ofRows
private theorem box5148_5_gram12_run8_eq : (box5148_5_gram12_run0.bind (run row5148Orientation.signs 8 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2b3a25062ba32a132a231a031ba70b3a7)) = box5148_5_gram12_run8 := by decide +kernel

private def box5148_5_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram12_run8.bind (run row5148Orientation.signs 8 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2))).map Grid.toRows)
private def box5148_5_gram12_run16 : Option (Grid 12) := box5148_5_gram12_run16Rows.map Grid.ofRows
private theorem box5148_5_gram12_run16_eq : (box5148_5_gram12_run8.bind (run row5148Orientation.signs 8 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2)) = box5148_5_gram12_run16 := by decide +kernel

private def box5148_5_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram12_run16.bind (run row5148Orientation.signs 8 0xb573b5a253a2b362a2312130532075ba53ba32ba))).map Grid.toRows)
private def box5148_5_gram12_run24 : Option (Grid 12) := box5148_5_gram12_run24Rows.map Grid.ofRows
private theorem box5148_5_gram12_run24_eq : (box5148_5_gram12_run16.bind (run row5148Orientation.signs 8 0xb573b5a253a2b362a2312130532075ba53ba32ba)) = box5148_5_gram12_run24 := by decide +kernel

private def box5148_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram12_run24.bind (run row5148Orientation.signs 2 0xb573b5a2))).map Grid.toRows)
private def box5148_5_gram12_run32 : Option (Grid 12) := box5148_5_gram12_run32Rows.map Grid.ofRows
private theorem box5148_5_gram12_run32_eq : (box5148_5_gram12_run24.bind (run row5148Orientation.signs 2 0xb573b5a2)) = box5148_5_gram12_run32 := by decide +kernel

private theorem box5148_5_gram12_run : box5148_5_gram11_left.bind (run row5148Orientation.signs 34 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2b3a25062ba32a132a231a031ba70b3a783a7a38787a365a2b3a2a062a632a132) = box5148_5_gram12_run32 :=
  run_from_eq row5148Orientation.signs 8 26 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2b3a25062ba32a132a231a031ba70b3a783a7a38787a365a2b3a2a062a632a132 box5148_5_gram12_run0_eq (run_from_eq row5148Orientation.signs 8 18 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2b3a25062ba32a132a231a031ba70b3a7 box5148_5_gram12_run8_eq (run_from_eq row5148Orientation.signs 8 10 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2 box5148_5_gram12_run16_eq (run_from_eq row5148Orientation.signs 8 2 0xb573b5a253a2b362a2312130532075ba53ba32ba box5148_5_gram12_run24_eq (box5148_5_gram12_run32_eq))))

def box5148_5_gram12 : Tree 12 := .close 34 0xb573b5a253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3a0b2b5a2b3a25062ba32a132a231a031ba70b3a783a7a38787a365a2b3a2a062a632a132
private theorem box5148_5_gram12_checked : box5148_5_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram12_run (by decide +kernel)

private def box5148_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram11_right.bind (run row5148Orientation.signs 2 0xba32ba70))).map Grid.toRows)
private def box5148_5_gram13_run0 : Option (Grid 12) := box5148_5_gram13_run0Rows.map Grid.ofRows
private theorem box5148_5_gram13_run0_eq : (box5148_5_gram11_right.bind (run row5148Orientation.signs 2 0xba32ba70)) = box5148_5_gram13_run0 := by decide +kernel

private theorem box5148_5_gram13_run : box5148_5_gram11_right.bind (run row5148Orientation.signs 2 0xba32ba70) = box5148_5_gram13_run0 :=
  box5148_5_gram13_run0_eq

def box5148_5_gram13 : Tree 12 := .close 2 0xba32ba70
private theorem box5148_5_gram13_checked : box5148_5_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box5148_5_gram13_run (by decide +kernel)

def box5148_5_gram11 : Tree 12 := .split 34 0xb063b3a2a031ba70a387b063b3a2a03187a0ba70b063b3a2a1323261a031ba702130a387b063a0628062a632a13260323261a03161302130ba738263b362603232612130 3 10 (-110195464315936) box5148_5_gram12 box5148_5_gram13
private theorem box5148_5_gram11_checked : box5148_5_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_5_gram11_run box5148_5_gram11_left_eq box5148_5_gram11_right_eq box5148_5_gram12_checked box5148_5_gram13_checked

private def box5148_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram10_right.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a8826340314321423021304210321042a882634031432121304210321042a882632130))).map Grid.toRows)
private def box5148_5_gram14_run0 : Option (Grid 12) := box5148_5_gram14_run0Rows.map Grid.ofRows
private theorem box5148_5_gram14_run0_eq : (box5148_5_gram10_right.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a8826340314321423021304210321042a882634031432121304210321042a882632130)) = box5148_5_gram14_run0 := by decide +kernel

private def box5148_5_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram14_run0.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a8826340314321423021304210321042a88263))).map Grid.toRows)
private def box5148_5_gram14_run8 : Option (Grid 12) := box5148_5_gram14_run8Rows.map Grid.ofRows
private theorem box5148_5_gram14_run8_eq : (box5148_5_gram14_run0.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a8826340314321423021304210321042a88263)) = box5148_5_gram14_run8 := by decide +kernel

private def box5148_5_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram14_run8.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a88263))).map Grid.toRows)
private def box5148_5_gram14_run16 : Option (Grid 12) := box5148_5_gram14_run16Rows.map Grid.ofRows
private theorem box5148_5_gram14_run16_eq : (box5148_5_gram14_run8.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a88263)) = box5148_5_gram14_run16 := by decide +kernel

private def box5148_5_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram14_run16.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a8))).map Grid.toRows)
private def box5148_5_gram14_run24 : Option (Grid 12) := box5148_5_gram14_run24Rows.map Grid.ofRows
private theorem box5148_5_gram14_run24_eq : (box5148_5_gram14_run16.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a8)) = box5148_5_gram14_run24 := by decide +kernel

private def box5148_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram14_run24.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263))).map Grid.toRows)
private def box5148_5_gram14_run32 : Option (Grid 12) := box5148_5_gram14_run32Rows.map Grid.ofRows
private theorem box5148_5_gram14_run32_eq : (box5148_5_gram14_run24.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263)) = box5148_5_gram14_run32 := by decide +kernel

private def box5148_5_gram14_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram14_run32.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243))).map Grid.toRows)
private def box5148_5_gram14_run40 : Option (Grid 12) := box5148_5_gram14_run40Rows.map Grid.ofRows
private theorem box5148_5_gram14_run40_eq : (box5148_5_gram14_run32.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243)) = box5148_5_gram14_run40 := by decide +kernel

private def box5148_5_gram14_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram14_run40.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a43260328241403143214230))).map Grid.toRows)
private def box5148_5_gram14_run48 : Option (Grid 12) := box5148_5_gram14_run48Rows.map Grid.ofRows
private theorem box5148_5_gram14_run48_eq : (box5148_5_gram14_run40.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a8408382438143804381628062a43260328241403143214230)) = box5148_5_gram14_run48 := by decide +kernel

private def box5148_5_gram14_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram14_run48.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a84083824381438043))).map Grid.toRows)
private def box5148_5_gram14_run56 : Option (Grid 12) := box5148_5_gram14_run56Rows.map Grid.ofRows
private theorem box5148_5_gram14_run56_eq : (box5148_5_gram14_run48.bind (run row5148Orientation.signs 8 0x43828342824143218340423042a84083824381438043)) = box5148_5_gram14_run56 := by decide +kernel

private def box5148_5_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram14_run56.bind (run row5148Orientation.signs 3 0x438283428241))).map Grid.toRows)
private def box5148_5_gram14_run64 : Option (Grid 12) := box5148_5_gram14_run64Rows.map Grid.ofRows
private theorem box5148_5_gram14_run64_eq : (box5148_5_gram14_run56.bind (run row5148Orientation.signs 3 0x438283428241)) = box5148_5_gram14_run64 := by decide +kernel

private theorem box5148_5_gram14_run : box5148_5_gram10_right.bind (run row5148Orientation.signs 67 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a8826340314321423021304210321042a882634031432121304210321042a882632130) = box5148_5_gram14_run64 :=
  run_from_eq row5148Orientation.signs 8 59 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a8826340314321423021304210321042a882634031432121304210321042a882632130 box5148_5_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 51 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a8826340314321423021304210321042a88263 box5148_5_gram14_run8_eq (run_from_eq row5148Orientation.signs 8 43 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a88263 box5148_5_gram14_run16_eq (run_from_eq row5148Orientation.signs 8 35 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a8 box5148_5_gram14_run24_eq (run_from_eq row5148Orientation.signs 8 27 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263 box5148_5_gram14_run32_eq (run_from_eq row5148Orientation.signs 8 19 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243 box5148_5_gram14_run40_eq (run_from_eq row5148Orientation.signs 8 11 0x43828342824143218340423042a8408382438143804381628062a43260328241403143214230 box5148_5_gram14_run48_eq (run_from_eq row5148Orientation.signs 8 3 0x43828342824143218340423042a84083824381438043 box5148_5_gram14_run56_eq (box5148_5_gram14_run64_eq))))))))

def box5148_5_gram14 : Tree 12 := .close 67 0x43828342824143218340423042a8408382438143804381628062a432603282414031432142304283814381624031432142a8a3878243432142a8824382414321423042a88263814381624031432142302130321042a882634031432142302130321042a8826340314321423021304210321042a882634031432121304210321042a882632130
private theorem box5148_5_gram14_checked : box5148_5_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box5148_5_gram14_run (by decide +kernel)

def box5148_5_gram10 : Tree 12 := .split 1 0xa162 2 3 (80429427556316) box5148_5_gram11 box5148_5_gram14
private theorem box5148_5_gram10_checked : box5148_5_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_5_gram10_run box5148_5_gram10_left_eq box5148_5_gram10_right_eq box5148_5_gram11_checked box5148_5_gram14_checked

private def box5148_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram9_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_5_gram15_run0 : Option (Grid 12) := box5148_5_gram15_run0Rows.map Grid.ofRows
private theorem box5148_5_gram15_run0_eq : (box5148_5_gram9_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_5_gram15_run0 := by decide +kernel

private theorem box5148_5_gram15_run : box5148_5_gram9_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_5_gram15_run0 :=
  box5148_5_gram15_run0_eq

private def box5148_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram15_run0 0 0 2 3 (80429427556316) false).map Grid.toRows)
private def box5148_5_gram15_left : Option (Grid 12) := box5148_5_gram15_leftRows.map Grid.ofRows
private theorem box5148_5_gram15_left_eq : splitChild? row5148Orientation.signs box5148_5_gram15_run0 0 0 2 3 (80429427556316) false = box5148_5_gram15_left := by decide +kernel

private def box5148_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram15_run0 0 0 2 3 (80429427556316) true).map Grid.toRows)
private def box5148_5_gram15_right : Option (Grid 12) := box5148_5_gram15_rightRows.map Grid.ofRows
private theorem box5148_5_gram15_right_eq : splitChild? row5148Orientation.signs box5148_5_gram15_run0 0 0 2 3 (80429427556316) true = box5148_5_gram15_right := by decide +kernel

private def box5148_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram15_left.bind (run row5148Orientation.signs 8 0x4210213032616130213085a2806260328263))).map Grid.toRows)
private def box5148_5_gram16_run0 : Option (Grid 12) := box5148_5_gram16_run0Rows.map Grid.ofRows
private theorem box5148_5_gram16_run0_eq : (box5148_5_gram15_left.bind (run row5148Orientation.signs 8 0x4210213032616130213085a2806260328263)) = box5148_5_gram16_run0 := by decide +kernel

private def box5148_5_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram16_run0.bind (run row5148Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5148_5_gram16_run8 : Option (Grid 12) := box5148_5_gram16_run8Rows.map Grid.ofRows
private theorem box5148_5_gram16_run8_eq : (box5148_5_gram16_run0.bind (run row5148Orientation.signs 1 0x4210)) = box5148_5_gram16_run8 := by decide +kernel

private theorem box5148_5_gram16_run : box5148_5_gram15_left.bind (run row5148Orientation.signs 9 0x4210213032616130213085a2806260328263) = box5148_5_gram16_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x4210213032616130213085a2806260328263 box5148_5_gram16_run0_eq (box5148_5_gram16_run8_eq)

private def box5148_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram16_run8 0 0 3 10 (-110639392171849) false).map Grid.toRows)
private def box5148_5_gram16_left : Option (Grid 12) := box5148_5_gram16_leftRows.map Grid.ofRows
private theorem box5148_5_gram16_left_eq : splitChild? row5148Orientation.signs box5148_5_gram16_run8 0 0 3 10 (-110639392171849) false = box5148_5_gram16_left := by decide +kernel

private def box5148_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram16_run8 0 0 3 10 (-110639392171849) true).map Grid.toRows)
private def box5148_5_gram16_right : Option (Grid 12) := box5148_5_gram16_rightRows.map Grid.ofRows
private theorem box5148_5_gram16_right_eq : splitChild? row5148Orientation.signs box5148_5_gram16_run8 0 0 3 10 (-110639392171849) true = box5148_5_gram16_right := by decide +kernel

private def box5148_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram16_left.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3a683b873826380635062b8324031432142a8b3a783a7a38787a3a48365a2a632))).map Grid.toRows)
private def box5148_5_gram17_run0 : Option (Grid 12) := box5148_5_gram17_run0Rows.map Grid.ofRows
private theorem box5148_5_gram17_run0_eq : (box5148_5_gram16_left.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3a683b873826380635062b8324031432142a8b3a783a7a38787a3a48365a2a632)) = box5148_5_gram17_run0 := by decide +kernel

private def box5148_5_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram17_run0.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3a683b873826380635062b83240314321))).map Grid.toRows)
private def box5148_5_gram17_run8 : Option (Grid 12) := box5148_5_gram17_run8Rows.map Grid.ofRows
private theorem box5148_5_gram17_run8_eq : (box5148_5_gram17_run0.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3a683b873826380635062b83240314321)) = box5148_5_gram17_run8 := by decide +kernel

private def box5148_5_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram17_run8.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3))).map Grid.toRows)
private def box5148_5_gram17_run16 : Option (Grid 12) := box5148_5_gram17_run16Rows.map Grid.ofRows
private theorem box5148_5_gram17_run16_eq : (box5148_5_gram17_run8.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3)) = box5148_5_gram17_run16 := by decide +kernel

private def box5148_5_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram17_run16.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362))).map Grid.toRows)
private def box5148_5_gram17_run24 : Option (Grid 12) := box5148_5_gram17_run24Rows.map Grid.ofRows
private theorem box5148_5_gram17_run24_eq : (box5148_5_gram17_run16.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362)) = box5148_5_gram17_run24 := by decide +kernel

private def box5148_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram17_run24.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580))).map Grid.toRows)
private def box5148_5_gram17_run32 : Option (Grid 12) := box5148_5_gram17_run32Rows.map Grid.ofRows
private theorem box5148_5_gram17_run32_eq : (box5148_5_gram17_run24.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580)) = box5148_5_gram17_run32 := by decide +kernel

private def box5148_5_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram17_run32.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b432432142304210))).map Grid.toRows)
private def box5148_5_gram17_run40 : Option (Grid 12) := box5148_5_gram17_run40Rows.map Grid.ofRows
private theorem box5148_5_gram17_run40_eq : (box5148_5_gram17_run32.bind (run row5148Orientation.signs 8 0x54b9b495b59454a35483b5328532b432432142304210)) = box5148_5_gram17_run40 := by decide +kernel

private def box5148_5_gram17_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram17_run40.bind (run row5148Orientation.signs 3 0x54b9b495b594))).map Grid.toRows)
private def box5148_5_gram17_run48 : Option (Grid 12) := box5148_5_gram17_run48Rows.map Grid.ofRows
private theorem box5148_5_gram17_run48_eq : (box5148_5_gram17_run40.bind (run row5148Orientation.signs 3 0x54b9b495b594)) = box5148_5_gram17_run48 := by decide +kernel

private theorem box5148_5_gram17_run : box5148_5_gram16_left.bind (run row5148Orientation.signs 51 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3a683b873826380635062b8324031432142a8b3a783a7a38787a3a48365a2a632) = box5148_5_gram17_run48 :=
  run_from_eq row5148Orientation.signs 8 43 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3a683b873826380635062b8324031432142a8b3a783a7a38787a3a48365a2a632 box5148_5_gram17_run0_eq (run_from_eq row5148Orientation.signs 8 35 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3a683b873826380635062b83240314321 box5148_5_gram17_run8_eq (run_from_eq row5148Orientation.signs 8 27 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3 box5148_5_gram17_run16_eq (run_from_eq row5148Orientation.signs 8 19 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362 box5148_5_gram17_run24_eq (run_from_eq row5148Orientation.signs 8 11 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580 box5148_5_gram17_run32_eq (run_from_eq row5148Orientation.signs 8 3 0x54b9b495b59454a35483b5328532b432432142304210 box5148_5_gram17_run40_eq (box5148_5_gram17_run48_eq))))))

def box5148_5_gram17 : Tree 12 := .close 51 0x54b9b495b59454a35483b5328532b43243214230421053a77583428340835362403143217580421053a7a38787a3428385a265a2b362403143217580421042a8a387b28687a3a683b873826380635062b8324031432142a8b3a783a7a38787a3a48365a2a632
private theorem box5148_5_gram17_checked : box5148_5_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram17_run (by decide +kernel)

private def box5148_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram16_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683))).map Grid.toRows)
private def box5148_5_gram18_run0 : Option (Grid 12) := box5148_5_gram18_run0Rows.map Grid.ofRows
private theorem box5148_5_gram18_run0_eq : (box5148_5_gram16_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683)) = box5148_5_gram18_run0 := by decide +kernel

private theorem box5148_5_gram18_run : box5148_5_gram16_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683) = box5148_5_gram18_run0 :=
  box5148_5_gram18_run0_eq

private def box5148_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram18_run0 0 0 2 10 (182626880537307) false).map Grid.toRows)
private def box5148_5_gram18_left : Option (Grid 12) := box5148_5_gram18_leftRows.map Grid.ofRows
private theorem box5148_5_gram18_left_eq : splitChild? row5148Orientation.signs box5148_5_gram18_run0 0 0 2 10 (182626880537307) false = box5148_5_gram18_left := by decide +kernel

private def box5148_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram18_run0 0 0 2 10 (182626880537307) true).map Grid.toRows)
private def box5148_5_gram18_right : Option (Grid 12) := box5148_5_gram18_rightRows.map Grid.ofRows
private theorem box5148_5_gram18_right_eq : splitChild? row5148Orientation.signs box5148_5_gram18_run0 0 0 2 10 (182626880537307) true = box5148_5_gram18_right := by decide +kernel

private def box5148_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram18_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2))).map Grid.toRows)
private def box5148_5_gram19_run0 : Option (Grid 12) := box5148_5_gram19_run0Rows.map Grid.ofRows
private theorem box5148_5_gram19_run0_eq : (box5148_5_gram18_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2)) = box5148_5_gram19_run0 := by decide +kernel

private theorem box5148_5_gram19_run : box5148_5_gram18_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2) = box5148_5_gram19_run0 :=
  box5148_5_gram19_run0_eq

def box5148_5_gram19 : Tree 12 := .close 7 0xa53253a753a25362758085a265a2
private theorem box5148_5_gram19_checked : box5148_5_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram19_run (by decide +kernel)

private def box5148_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram18_right.bind (run row5148Orientation.signs 8 0x6052653053a775835063653253a753625062758085a265a2a652a632))).map Grid.toRows)
private def box5148_5_gram20_run0 : Option (Grid 12) := box5148_5_gram20_run0Rows.map Grid.ofRows
private theorem box5148_5_gram20_run0_eq : (box5148_5_gram18_right.bind (run row5148Orientation.signs 8 0x6052653053a775835063653253a753625062758085a265a2a652a632)) = box5148_5_gram20_run0 := by decide +kernel

private def box5148_5_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram20_run0.bind (run row5148Orientation.signs 6 0x6052653053a7758350636532))).map Grid.toRows)
private def box5148_5_gram20_run8 : Option (Grid 12) := box5148_5_gram20_run8Rows.map Grid.ofRows
private theorem box5148_5_gram20_run8_eq : (box5148_5_gram20_run0.bind (run row5148Orientation.signs 6 0x6052653053a7758350636532)) = box5148_5_gram20_run8 := by decide +kernel

private theorem box5148_5_gram20_run : box5148_5_gram18_right.bind (run row5148Orientation.signs 14 0x6052653053a775835063653253a753625062758085a265a2a652a632) = box5148_5_gram20_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x6052653053a775835063653253a753625062758085a265a2a652a632 box5148_5_gram20_run0_eq (box5148_5_gram20_run8_eq)

def box5148_5_gram20 : Tree 12 := .close 14 0x6052653053a775835063653253a753625062758085a265a2a652a632
private theorem box5148_5_gram20_checked : box5148_5_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box5148_5_gram20_run (by decide +kernel)

def box5148_5_gram18 : Tree 12 := .split 4 0x506265a287a3a683 2 10 (182626880537307) box5148_5_gram19 box5148_5_gram20
private theorem box5148_5_gram18_checked : box5148_5_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box5148_5_gram18_run box5148_5_gram18_left_eq box5148_5_gram18_right_eq box5148_5_gram19_checked box5148_5_gram20_checked

def box5148_5_gram16 : Tree 12 := .split 9 0x4210213032616130213085a2806260328263 3 10 (-110639392171849) box5148_5_gram17 box5148_5_gram18
private theorem box5148_5_gram16_checked : box5148_5_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box5148_5_gram16_run box5148_5_gram16_left_eq box5148_5_gram16_right_eq box5148_5_gram17_checked box5148_5_gram18_checked

private def box5148_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram15_right.bind (run row5148Orientation.signs 8 0x4031438182638162603221303210826321303210213032102130))).map Grid.toRows)
private def box5148_5_gram21_run0 : Option (Grid 12) := box5148_5_gram21_run0Rows.map Grid.ofRows
private theorem box5148_5_gram21_run0_eq : (box5148_5_gram15_right.bind (run row5148Orientation.signs 8 0x4031438182638162603221303210826321303210213032102130)) = box5148_5_gram21_run0 := by decide +kernel

private def box5148_5_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram21_run0.bind (run row5148Orientation.signs 5 0x40314381826381626032))).map Grid.toRows)
private def box5148_5_gram21_run8 : Option (Grid 12) := box5148_5_gram21_run8Rows.map Grid.ofRows
private theorem box5148_5_gram21_run8_eq : (box5148_5_gram21_run0.bind (run row5148Orientation.signs 5 0x40314381826381626032)) = box5148_5_gram21_run8 := by decide +kernel

private theorem box5148_5_gram21_run : box5148_5_gram15_right.bind (run row5148Orientation.signs 13 0x4031438182638162603221303210826321303210213032102130) = box5148_5_gram21_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x4031438182638162603221303210826321303210213032102130 box5148_5_gram21_run0_eq (box5148_5_gram21_run8_eq)

private def box5148_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram21_run8 0 0 3 10 (-110639392171849) false).map Grid.toRows)
private def box5148_5_gram21_left : Option (Grid 12) := box5148_5_gram21_leftRows.map Grid.ofRows
private theorem box5148_5_gram21_left_eq : splitChild? row5148Orientation.signs box5148_5_gram21_run8 0 0 3 10 (-110639392171849) false = box5148_5_gram21_left := by decide +kernel

private def box5148_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram21_run8 0 0 3 10 (-110639392171849) true).map Grid.toRows)
private def box5148_5_gram21_right : Option (Grid 12) := box5148_5_gram21_rightRows.map Grid.ofRows
private theorem box5148_5_gram21_right_eq : splitChild? row5148Orientation.signs box5148_5_gram21_run8 0 0 3 10 (-110639392171849) true = box5148_5_gram21_right := by decide +kernel

private def box5148_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram21_left.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a28162403143214230512042a8a38787a3a683a483826350624031432142a883a7a38787a382a3a4834210))).map Grid.toRows)
private def box5148_5_gram22_run0 : Option (Grid 12) := box5148_5_gram22_run0Rows.map Grid.ofRows
private theorem box5148_5_gram22_run0_eq : (box5148_5_gram21_left.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a28162403143214230512042a8a38787a3a683a483826350624031432142a883a7a38787a382a3a4834210)) = box5148_5_gram22_run0 := by decide +kernel

private def box5148_5_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram22_run0.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a28162403143214230512042a8a38787a3a683a483826350624031))).map Grid.toRows)
private def box5148_5_gram22_run8 : Option (Grid 12) := box5148_5_gram22_run8Rows.map Grid.ofRows
private theorem box5148_5_gram22_run8_eq : (box5148_5_gram22_run0.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a28162403143214230512042a8a38787a3a683a483826350624031)) = box5148_5_gram22_run8 := by decide +kernel

private def box5148_5_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram22_run8.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a281624031432142305120))).map Grid.toRows)
private def box5148_5_gram22_run16 : Option (Grid 12) := box5148_5_gram22_run16Rows.map Grid.ofRows
private theorem box5148_5_gram22_run16_eq : (box5148_5_gram22_run8.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a281624031432142305120)) = box5148_5_gram22_run16 := by decide +kernel

private def box5148_5_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram22_run16.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a387))).map Grid.toRows)
private def box5148_5_gram22_run24 : Option (Grid 12) := box5148_5_gram22_run24Rows.map Grid.ofRows
private theorem box5148_5_gram22_run24_eq : (box5148_5_gram22_run16.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a387)) = box5148_5_gram22_run24 := by decide +kernel

private def box5148_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram22_run24.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a2806250625142))).map Grid.toRows)
private def box5148_5_gram22_run32 : Option (Grid 12) := box5148_5_gram22_run32Rows.map Grid.ofRows
private theorem box5148_5_gram22_run32_eq : (box5148_5_gram22_run24.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a2806250625142)) = box5148_5_gram22_run32 := by decide +kernel

private def box5148_5_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram22_run32.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283))).map Grid.toRows)
private def box5148_5_gram22_run40 : Option (Grid 12) := box5148_5_gram22_run40Rows.map Grid.ofRows
private theorem box5148_5_gram22_run40_eq : (box5148_5_gram22_run32.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283)) = box5148_5_gram22_run40 := by decide +kernel

private def box5148_5_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram22_run40.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a0438043806250626032))).map Grid.toRows)
private def box5148_5_gram22_run48 : Option (Grid 12) := box5148_5_gram22_run48Rows.map Grid.ofRows
private theorem box5148_5_gram22_run48_eq : (box5148_5_gram22_run40.bind (run row5148Orientation.signs 8 0x532053a750a7a0837083a0438043806250626032)) = box5148_5_gram22_run48 := by decide +kernel

private def box5148_5_gram22_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram22_run48.bind (run row5148Orientation.signs 2 0x532053a7))).map Grid.toRows)
private def box5148_5_gram22_run56 : Option (Grid 12) := box5148_5_gram22_run56Rows.map Grid.ofRows
private theorem box5148_5_gram22_run56_eq : (box5148_5_gram22_run48.bind (run row5148Orientation.signs 2 0x532053a7)) = box5148_5_gram22_run56 := by decide +kernel

private theorem box5148_5_gram22_run : box5148_5_gram21_left.bind (run row5148Orientation.signs 58 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a28162403143214230512042a8a38787a3a683a483826350624031432142a883a7a38787a382a3a4834210) = box5148_5_gram22_run56 :=
  run_from_eq row5148Orientation.signs 8 50 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a28162403143214230512042a8a38787a3a683a483826350624031432142a883a7a38787a382a3a4834210 box5148_5_gram22_run0_eq (run_from_eq row5148Orientation.signs 8 42 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a28162403143214230512042a8a38787a3a683a483826350624031 box5148_5_gram22_run8_eq (run_from_eq row5148Orientation.signs 8 34 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a281624031432142305120 box5148_5_gram22_run16_eq (run_from_eq row5148Orientation.signs 8 26 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a387 box5148_5_gram22_run24_eq (run_from_eq row5148Orientation.signs 8 18 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a2806250625142 box5148_5_gram22_run32_eq (run_from_eq row5148Orientation.signs 8 10 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283 box5148_5_gram22_run40_eq (run_from_eq row5148Orientation.signs 8 2 0x532053a750a7a0837083a0438043806250626032 box5148_5_gram22_run48_eq (box5148_5_gram22_run56_eq)))))))

def box5148_5_gram22 : Tree 12 := .close 58 0x532053a750a7a0837083a043804380625062603282413241403165214321758042304283708382438143804385a280625062514240328241a03140314321423042a8a38787a3a48365a28162403143214230512042a8a38787a3a683a483826350624031432142a883a7a38787a382a3a4834210
private theorem box5148_5_gram22_checked : box5148_5_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram22_run (by decide +kernel)

private def box5148_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram21_right.bind (run row5148Orientation.signs 2 0x87a34210))).map Grid.toRows)
private def box5148_5_gram23_run0 : Option (Grid 12) := box5148_5_gram23_run0Rows.map Grid.ofRows
private theorem box5148_5_gram23_run0_eq : (box5148_5_gram21_right.bind (run row5148Orientation.signs 2 0x87a34210)) = box5148_5_gram23_run0 := by decide +kernel

private theorem box5148_5_gram23_run : box5148_5_gram21_right.bind (run row5148Orientation.signs 2 0x87a34210) = box5148_5_gram23_run0 :=
  box5148_5_gram23_run0_eq

private def box5148_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram23_run0 0 0 2 10 (182626880537307) false).map Grid.toRows)
private def box5148_5_gram23_left : Option (Grid 12) := box5148_5_gram23_leftRows.map Grid.ofRows
private theorem box5148_5_gram23_left_eq : splitChild? row5148Orientation.signs box5148_5_gram23_run0 0 0 2 10 (182626880537307) false = box5148_5_gram23_left := by decide +kernel

private def box5148_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram23_run0 0 0 2 10 (182626880537307) true).map Grid.toRows)
private def box5148_5_gram23_right : Option (Grid 12) := box5148_5_gram23_rightRows.map Grid.ofRows
private theorem box5148_5_gram23_right_eq : splitChild? row5148Orientation.signs box5148_5_gram23_run0 0 0 2 10 (182626880537307) true = box5148_5_gram23_right := by decide +kernel

private def box5148_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram23_left.bind (run row5148Orientation.signs 8 0x43a243828362834282413241423042a8a483824381438162a432824140314321423042a8a48382438143a43140314321423042a8a483a1324031432142a8a162))).map Grid.toRows)
private def box5148_5_gram24_run0 : Option (Grid 12) := box5148_5_gram24_run0Rows.map Grid.ofRows
private theorem box5148_5_gram24_run0_eq : (box5148_5_gram23_left.bind (run row5148Orientation.signs 8 0x43a243828362834282413241423042a8a483824381438162a432824140314321423042a8a48382438143a43140314321423042a8a483a1324031432142a8a162)) = box5148_5_gram24_run0 := by decide +kernel

private def box5148_5_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram24_run0.bind (run row5148Orientation.signs 8 0x43a243828362834282413241423042a8a483824381438162a432824140314321423042a8a48382438143a43140314321))).map Grid.toRows)
private def box5148_5_gram24_run8 : Option (Grid 12) := box5148_5_gram24_run8Rows.map Grid.ofRows
private theorem box5148_5_gram24_run8_eq : (box5148_5_gram24_run0.bind (run row5148Orientation.signs 8 0x43a243828362834282413241423042a8a483824381438162a432824140314321423042a8a48382438143a43140314321)) = box5148_5_gram24_run8 := by decide +kernel

private def box5148_5_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram24_run8.bind (run row5148Orientation.signs 8 0x43a243828362834282413241423042a8a483824381438162a432824140314321))).map Grid.toRows)
private def box5148_5_gram24_run16 : Option (Grid 12) := box5148_5_gram24_run16Rows.map Grid.ofRows
private theorem box5148_5_gram24_run16_eq : (box5148_5_gram24_run8.bind (run row5148Orientation.signs 8 0x43a243828362834282413241423042a8a483824381438162a432824140314321)) = box5148_5_gram24_run16 := by decide +kernel

private def box5148_5_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram24_run16.bind (run row5148Orientation.signs 8 0x43a243828362834282413241423042a8))).map Grid.toRows)
private def box5148_5_gram24_run24 : Option (Grid 12) := box5148_5_gram24_run24Rows.map Grid.ofRows
private theorem box5148_5_gram24_run24_eq : (box5148_5_gram24_run16.bind (run row5148Orientation.signs 8 0x43a243828362834282413241423042a8)) = box5148_5_gram24_run24 := by decide +kernel

private theorem box5148_5_gram24_run : box5148_5_gram23_left.bind (run row5148Orientation.signs 32 0x43a243828362834282413241423042a8a483824381438162a432824140314321423042a8a48382438143a43140314321423042a8a483a1324031432142a8a162) = box5148_5_gram24_run24 :=
  run_from_eq row5148Orientation.signs 8 24 0x43a243828362834282413241423042a8a483824381438162a432824140314321423042a8a48382438143a43140314321423042a8a483a1324031432142a8a162 box5148_5_gram24_run0_eq (run_from_eq row5148Orientation.signs 8 16 0x43a243828362834282413241423042a8a483824381438162a432824140314321423042a8a48382438143a43140314321 box5148_5_gram24_run8_eq (run_from_eq row5148Orientation.signs 8 8 0x43a243828362834282413241423042a8a483824381438162a432824140314321 box5148_5_gram24_run16_eq (box5148_5_gram24_run24_eq)))

def box5148_5_gram24 : Tree 12 := .close 32 0x43a243828362834282413241423042a8a483824381438162a432824140314321423042a8a48382438143a43140314321423042a8a483a1324031432142a8a162
private theorem box5148_5_gram24_checked : box5148_5_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram24_run (by decide +kernel)

private def box5148_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram23_right.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321758042305120421085a253628162806250624031432142a882a365a2a652a632))).map Grid.toRows)
private def box5148_5_gram25_run0 : Option (Grid 12) := box5148_5_gram25_run0Rows.map Grid.ofRows
private theorem box5148_5_gram25_run0_eq : (box5148_5_gram23_right.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321758042305120421085a253628162806250624031432142a882a365a2a652a632)) = box5148_5_gram25_run0 := by decide +kernel

private def box5148_5_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram25_run0.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321758042305120421085a2536281628062))).map Grid.toRows)
private def box5148_5_gram25_run8 : Option (Grid 12) := box5148_5_gram25_run8Rows.map Grid.ofRows
private theorem box5148_5_gram25_run8_eq : (box5148_5_gram25_run0.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321758042305120421085a2536281628062)) = box5148_5_gram25_run8 := by decide +kernel

private def box5148_5_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram25_run8.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321))).map Grid.toRows)
private def box5148_5_gram25_run16 : Option (Grid 12) := box5148_5_gram25_run16Rows.map Grid.ofRows
private theorem box5148_5_gram25_run16_eq : (box5148_5_gram25_run8.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321)) = box5148_5_gram25_run16 := by decide +kernel

private def box5148_5_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram25_run16.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321))).map Grid.toRows)
private def box5148_5_gram25_run24 : Option (Grid 12) := box5148_5_gram25_run24Rows.map Grid.ofRows
private theorem box5148_5_gram25_run24_eq : (box5148_5_gram25_run16.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321)) = box5148_5_gram25_run24 := by decide +kernel

private def box5148_5_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram25_run24.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483))).map Grid.toRows)
private def box5148_5_gram25_run32 : Option (Grid 12) := box5148_5_gram25_run32Rows.map Grid.ofRows
private theorem box5148_5_gram25_run32_eq : (box5148_5_gram25_run24.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483)) = box5148_5_gram25_run32 := by decide +kernel

private def box5148_5_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram25_run32.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a483))).map Grid.toRows)
private def box5148_5_gram25_run40 : Option (Grid 12) := box5148_5_gram25_run40Rows.map Grid.ofRows
private theorem box5148_5_gram25_run40_eq : (box5148_5_gram25_run32.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a483)) = box5148_5_gram25_run40 := by decide +kernel

private def box5148_5_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram25_run40.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a7758342838143))).map Grid.toRows)
private def box5148_5_gram25_run48 : Option (Grid 12) := box5148_5_gram25_run48Rows.map Grid.ofRows
private theorem box5148_5_gram25_run48_eq : (box5148_5_gram25_run40.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a7758342838143)) = box5148_5_gram25_run48 := by decide +kernel

private def box5148_5_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram25_run48.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032))).map Grid.toRows)
private def box5148_5_gram25_run56 : Option (Grid 12) := box5148_5_gram25_run56Rows.map Grid.ofRows
private theorem box5148_5_gram25_run56_eq : (box5148_5_gram25_run48.bind (run row5148Orientation.signs 8 0x532053a77583508380538043504385625362806250628532653254324032)) = box5148_5_gram25_run56 := by decide +kernel

private def box5148_5_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram25_run56.bind (run row5148Orientation.signs 7 0x532053a775835083805380435043))).map Grid.toRows)
private def box5148_5_gram25_run64 : Option (Grid 12) := box5148_5_gram25_run64Rows.map Grid.ofRows
private theorem box5148_5_gram25_run64_eq : (box5148_5_gram25_run56.bind (run row5148Orientation.signs 7 0x532053a775835083805380435043)) = box5148_5_gram25_run64 := by decide +kernel

private theorem box5148_5_gram25_run : box5148_5_gram23_right.bind (run row5148Orientation.signs 71 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321758042305120421085a253628162806250624031432142a882a365a2a652a632) = box5148_5_gram25_run64 :=
  run_from_eq row5148Orientation.signs 8 63 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321758042305120421085a253628162806250624031432142a882a365a2a652a632 box5148_5_gram25_run0_eq (run_from_eq row5148Orientation.signs 8 55 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321758042305120421085a2536281628062 box5148_5_gram25_run8_eq (run_from_eq row5148Orientation.signs 8 47 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321 box5148_5_gram25_run16_eq (run_from_eq row5148Orientation.signs 8 39 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321 box5148_5_gram25_run24_eq (run_from_eq row5148Orientation.signs 8 31 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483 box5148_5_gram25_run32_eq (run_from_eq row5148Orientation.signs 8 23 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a483 box5148_5_gram25_run40_eq (run_from_eq row5148Orientation.signs 8 15 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a7758342838143 box5148_5_gram25_run48_eq (run_from_eq row5148Orientation.signs 8 7 0x532053a77583508380538043504385625362806250628532653254324032 box5148_5_gram25_run56_eq (box5148_5_gram25_run64_eq))))))))

def box5148_5_gram25 : Tree 12 := .close 71 0x532053a77583508380538043504385625362806250628532653254324032824154214321423053a775834283814385a28162403143217580423042a8a48382438062824140314321423042a8a483814340314321423042a8a48340314321423042a8a4834321423053a740314321758042305120421085a253628162806250624031432142a882a365a2a652a632
private theorem box5148_5_gram25_checked : box5148_5_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram23_right = true :=
  Tree.checkToFrom_close_eq box5148_5_gram25_run (by decide +kernel)

def box5148_5_gram23 : Tree 12 := .split 2 0x87a34210 2 10 (182626880537307) box5148_5_gram24 box5148_5_gram25
private theorem box5148_5_gram23_checked : box5148_5_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box5148_5_gram23_run box5148_5_gram23_left_eq box5148_5_gram23_right_eq box5148_5_gram24_checked box5148_5_gram25_checked

def box5148_5_gram21 : Tree 12 := .split 13 0x4031438182638162603221303210826321303210213032102130 3 10 (-110639392171849) box5148_5_gram22 box5148_5_gram23
private theorem box5148_5_gram21_checked : box5148_5_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box5148_5_gram21_run box5148_5_gram21_left_eq box5148_5_gram21_right_eq box5148_5_gram22_checked box5148_5_gram23_checked

def box5148_5_gram15 : Tree 12 := .split 1 0xa652 2 3 (80429427556316) box5148_5_gram16 box5148_5_gram21
private theorem box5148_5_gram15_checked : box5148_5_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_5_gram15_run box5148_5_gram15_left_eq box5148_5_gram15_right_eq box5148_5_gram16_checked box5148_5_gram21_checked

def box5148_5_gram9 : Tree 12 := .split 5 0x87a3a683a387a483a163 2 10 (159249262494504) box5148_5_gram10 box5148_5_gram15
private theorem box5148_5_gram9_checked : box5148_5_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_5_gram9_run box5148_5_gram9_left_eq box5148_5_gram9_right_eq box5148_5_gram10_checked box5148_5_gram15_checked

private def box5148_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_5_gram26_run0 : Option (Grid 12) := box5148_5_gram26_run0Rows.map Grid.ofRows
private theorem box5148_5_gram26_run0_eq : (box5148_5_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_5_gram26_run0 := by decide +kernel

private theorem box5148_5_gram26_run : box5148_5_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_5_gram26_run0 :=
  box5148_5_gram26_run0_eq

private def box5148_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram26_run0 0 0 2 10 (159249262494504) false).map Grid.toRows)
private def box5148_5_gram26_left : Option (Grid 12) := box5148_5_gram26_leftRows.map Grid.ofRows
private theorem box5148_5_gram26_left_eq : splitChild? row5148Orientation.signs box5148_5_gram26_run0 0 0 2 10 (159249262494504) false = box5148_5_gram26_left := by decide +kernel

private def box5148_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram26_run0 0 0 2 10 (159249262494504) true).map Grid.toRows)
private def box5148_5_gram26_right : Option (Grid 12) := box5148_5_gram26_rightRows.map Grid.ofRows
private theorem box5148_5_gram26_right_eq : splitChild? row5148Orientation.signs box5148_5_gram26_run0 0 0 2 10 (159249262494504) true = box5148_5_gram26_right := by decide +kernel

private def box5148_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram26_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32))).map Grid.toRows)
private def box5148_5_gram27_run0 : Option (Grid 12) := box5148_5_gram27_run0Rows.map Grid.ofRows
private theorem box5148_5_gram27_run0_eq : (box5148_5_gram26_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32)) = box5148_5_gram27_run0 := by decide +kernel

private theorem box5148_5_gram27_run : box5148_5_gram26_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32) = box5148_5_gram27_run0 :=
  box5148_5_gram27_run0_eq

private def box5148_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram27_run0 0 0 2 3 (80429427556316) false).map Grid.toRows)
private def box5148_5_gram27_left : Option (Grid 12) := box5148_5_gram27_leftRows.map Grid.ofRows
private theorem box5148_5_gram27_left_eq : splitChild? row5148Orientation.signs box5148_5_gram27_run0 0 0 2 3 (80429427556316) false = box5148_5_gram27_left := by decide +kernel

private def box5148_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram27_run0 0 0 2 3 (80429427556316) true).map Grid.toRows)
private def box5148_5_gram27_right : Option (Grid 12) := box5148_5_gram27_rightRows.map Grid.ofRows
private theorem box5148_5_gram27_right_eq : splitChild? row5148Orientation.signs box5148_5_gram27_run0 0 0 2 3 (80429427556316) true = box5148_5_gram27_right := by decide +kernel

private def box5148_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram27_left.bind (run row5148Orientation.signs 3 0x32a882a38263))).map Grid.toRows)
private def box5148_5_gram28_run0 : Option (Grid 12) := box5148_5_gram28_run0Rows.map Grid.ofRows
private theorem box5148_5_gram28_run0_eq : (box5148_5_gram27_left.bind (run row5148Orientation.signs 3 0x32a882a38263)) = box5148_5_gram28_run0 := by decide +kernel

private theorem box5148_5_gram28_run : box5148_5_gram27_left.bind (run row5148Orientation.signs 3 0x32a882a38263) = box5148_5_gram28_run0 :=
  box5148_5_gram28_run0_eq

def box5148_5_gram28 : Tree 12 := .close 3 0x32a882a38263
private theorem box5148_5_gram28_checked : box5148_5_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram28_run (by decide +kernel)

private def box5148_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram27_right.bind (run row5148Orientation.signs 8 0xba60a630a0b7b0a7b063b362ba32a03260323210b3622130))).map Grid.toRows)
private def box5148_5_gram29_run0 : Option (Grid 12) := box5148_5_gram29_run0Rows.map Grid.ofRows
private theorem box5148_5_gram29_run0_eq : (box5148_5_gram27_right.bind (run row5148Orientation.signs 8 0xba60a630a0b7b0a7b063b362ba32a03260323210b3622130)) = box5148_5_gram29_run0 := by decide +kernel

private def box5148_5_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram29_run0.bind (run row5148Orientation.signs 4 0xba60a630a0b7b0a7))).map Grid.toRows)
private def box5148_5_gram29_run8 : Option (Grid 12) := box5148_5_gram29_run8Rows.map Grid.ofRows
private theorem box5148_5_gram29_run8_eq : (box5148_5_gram29_run0.bind (run row5148Orientation.signs 4 0xba60a630a0b7b0a7)) = box5148_5_gram29_run8 := by decide +kernel

private theorem box5148_5_gram29_run : box5148_5_gram27_right.bind (run row5148Orientation.signs 12 0xba60a630a0b7b0a7b063b362ba32a03260323210b3622130) = box5148_5_gram29_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0xba60a630a0b7b0a7b063b362ba32a03260323210b3622130 box5148_5_gram29_run0_eq (box5148_5_gram29_run8_eq)

def box5148_5_gram29 : Tree 12 := .close 12 0xba60a630a0b7b0a7b063b362ba32a03260323210b3622130
private theorem box5148_5_gram29_checked : box5148_5_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box5148_5_gram29_run (by decide +kernel)

def box5148_5_gram27 : Tree 12 := .split 3 0xa062a6b2ba32 2 3 (80429427556316) box5148_5_gram28 box5148_5_gram29
private theorem box5148_5_gram27_checked : box5148_5_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box5148_5_gram27_run box5148_5_gram27_left_eq box5148_5_gram27_right_eq box5148_5_gram28_checked box5148_5_gram29_checked

private def box5148_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram26_right.bind (run row5148Orientation.signs 2 0x65a2a652))).map Grid.toRows)
private def box5148_5_gram30_run0 : Option (Grid 12) := box5148_5_gram30_run0Rows.map Grid.ofRows
private theorem box5148_5_gram30_run0_eq : (box5148_5_gram26_right.bind (run row5148Orientation.signs 2 0x65a2a652)) = box5148_5_gram30_run0 := by decide +kernel

private theorem box5148_5_gram30_run : box5148_5_gram26_right.bind (run row5148Orientation.signs 2 0x65a2a652) = box5148_5_gram30_run0 :=
  box5148_5_gram30_run0_eq

private def box5148_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram30_run0 0 0 2 3 (80429427556316) false).map Grid.toRows)
private def box5148_5_gram30_left : Option (Grid 12) := box5148_5_gram30_leftRows.map Grid.ofRows
private theorem box5148_5_gram30_left_eq : splitChild? row5148Orientation.signs box5148_5_gram30_run0 0 0 2 3 (80429427556316) false = box5148_5_gram30_left := by decide +kernel

private def box5148_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram30_run0 0 0 2 3 (80429427556316) true).map Grid.toRows)
private def box5148_5_gram30_right : Option (Grid 12) := box5148_5_gram30_rightRows.map Grid.ofRows
private theorem box5148_5_gram30_right_eq : splitChild? row5148Orientation.signs box5148_5_gram30_run0 0 0 2 3 (80429427556316) true = box5148_5_gram30_right := by decide +kernel

private def box5148_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram30_left.bind (run row5148Orientation.signs 8 0x32616130213085a2b362326153208263216350626132603232612130))).map Grid.toRows)
private def box5148_5_gram31_run0 : Option (Grid 12) := box5148_5_gram31_run0Rows.map Grid.ofRows
private theorem box5148_5_gram31_run0_eq : (box5148_5_gram30_left.bind (run row5148Orientation.signs 8 0x32616130213085a2b362326153208263216350626132603232612130)) = box5148_5_gram31_run0 := by decide +kernel

private def box5148_5_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram31_run0.bind (run row5148Orientation.signs 6 0x32616130213085a2b3623261))).map Grid.toRows)
private def box5148_5_gram31_run8 : Option (Grid 12) := box5148_5_gram31_run8Rows.map Grid.ofRows
private theorem box5148_5_gram31_run8_eq : (box5148_5_gram31_run0.bind (run row5148Orientation.signs 6 0x32616130213085a2b3623261)) = box5148_5_gram31_run8 := by decide +kernel

private theorem box5148_5_gram31_run : box5148_5_gram30_left.bind (run row5148Orientation.signs 14 0x32616130213085a2b362326153208263216350626132603232612130) = box5148_5_gram31_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x32616130213085a2b362326153208263216350626132603232612130 box5148_5_gram31_run0_eq (box5148_5_gram31_run8_eq)

private def box5148_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram31_run8 0 0 3 10 (-50321834966579) false).map Grid.toRows)
private def box5148_5_gram31_left : Option (Grid 12) := box5148_5_gram31_leftRows.map Grid.ofRows
private theorem box5148_5_gram31_left_eq : splitChild? row5148Orientation.signs box5148_5_gram31_run8 0 0 3 10 (-50321834966579) false = box5148_5_gram31_left := by decide +kernel

private def box5148_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram31_run8 0 0 3 10 (-50321834966579) true).map Grid.toRows)
private def box5148_5_gram31_right : Option (Grid 12) := box5148_5_gram31_rightRows.map Grid.ofRows
private theorem box5148_5_gram31_right_eq : splitChild? row5148Orientation.signs box5148_5_gram31_run8 0 0 3 10 (-50321834966579) true = box5148_5_gram31_right := by decide +kernel

private def box5148_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram31_left.bind (run row5148Orientation.signs 8 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3b362ba32b832b3a783b6b286b8a38263ba32b832b3a783b6ba32b832b3a7ba32))).map Grid.toRows)
private def box5148_5_gram32_run0 : Option (Grid 12) := box5148_5_gram32_run0Rows.map Grid.ofRows
private theorem box5148_5_gram32_run0_eq : (box5148_5_gram31_left.bind (run row5148Orientation.signs 8 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3b362ba32b832b3a783b6b286b8a38263ba32b832b3a783b6ba32b832b3a7ba32)) = box5148_5_gram32_run0 := by decide +kernel

private def box5148_5_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram32_run0.bind (run row5148Orientation.signs 8 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3b362ba32b832b3a783b6b286b8a38263))).map Grid.toRows)
private def box5148_5_gram32_run8 : Option (Grid 12) := box5148_5_gram32_run8Rows.map Grid.ofRows
private theorem box5148_5_gram32_run8_eq : (box5148_5_gram32_run0.bind (run row5148Orientation.signs 8 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3b362ba32b832b3a783b6b286b8a38263)) = box5148_5_gram32_run8 := by decide +kernel

private def box5148_5_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram32_run8.bind (run row5148Orientation.signs 8 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3))).map Grid.toRows)
private def box5148_5_gram32_run16 : Option (Grid 12) := box5148_5_gram32_run16Rows.map Grid.ofRows
private theorem box5148_5_gram32_run16_eq : (box5148_5_gram32_run8.bind (run row5148Orientation.signs 8 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3)) = box5148_5_gram32_run16 := by decide +kernel

private def box5148_5_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram32_run16.bind (run row5148Orientation.signs 5 0xb286b8a3b2a3ba83b362))).map Grid.toRows)
private def box5148_5_gram32_run24 : Option (Grid 12) := box5148_5_gram32_run24Rows.map Grid.ofRows
private theorem box5148_5_gram32_run24_eq : (box5148_5_gram32_run16.bind (run row5148Orientation.signs 5 0xb286b8a3b2a3ba83b362)) = box5148_5_gram32_run24 := by decide +kernel

private theorem box5148_5_gram32_run : box5148_5_gram31_left.bind (run row5148Orientation.signs 29 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3b362ba32b832b3a783b6b286b8a38263ba32b832b3a783b6ba32b832b3a7ba32) = box5148_5_gram32_run24 :=
  run_from_eq row5148Orientation.signs 8 21 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3b362ba32b832b3a783b6b286b8a38263ba32b832b3a783b6ba32b832b3a7ba32 box5148_5_gram32_run0_eq (run_from_eq row5148Orientation.signs 8 13 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3b362ba32b832b3a783b6b286b8a38263 box5148_5_gram32_run8_eq (run_from_eq row5148Orientation.signs 8 5 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3 box5148_5_gram32_run16_eq (box5148_5_gram32_run24_eq)))

def box5148_5_gram32 : Tree 12 := .close 29 0xb286b8a3b2a3ba83b362ba32b83282bab3a783b632b6b286b8a3b362ba32b832b3a783b6b286b8a38263ba32b832b3a783b6ba32b832b3a7ba32
private theorem box5148_5_gram32_checked : box5148_5_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram32_run (by decide +kernel)

private def box5148_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram31_right.bind (run row5148Orientation.signs 5 0x853253a7328685a382a3))).map Grid.toRows)
private def box5148_5_gram33_run0 : Option (Grid 12) := box5148_5_gram33_run0Rows.map Grid.ofRows
private theorem box5148_5_gram33_run0_eq : (box5148_5_gram31_right.bind (run row5148Orientation.signs 5 0x853253a7328685a382a3)) = box5148_5_gram33_run0 := by decide +kernel

private theorem box5148_5_gram33_run : box5148_5_gram31_right.bind (run row5148Orientation.signs 5 0x853253a7328685a382a3) = box5148_5_gram33_run0 :=
  box5148_5_gram33_run0_eq

def box5148_5_gram33 : Tree 12 := .close 5 0x853253a7328685a382a3
private theorem box5148_5_gram33_checked : box5148_5_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box5148_5_gram33_run (by decide +kernel)

def box5148_5_gram31 : Tree 12 := .split 14 0x32616130213085a2b362326153208263216350626132603232612130 3 10 (-50321834966579) box5148_5_gram32 box5148_5_gram33
private theorem box5148_5_gram31_checked : box5148_5_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box5148_5_gram31_run box5148_5_gram31_left_eq box5148_5_gram31_right_eq box5148_5_gram32_checked box5148_5_gram33_checked

private def box5148_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram30_right.bind (run row5148Orientation.signs 8 0xb362806260323210a183826321303210213032102130))).map Grid.toRows)
private def box5148_5_gram34_run0 : Option (Grid 12) := box5148_5_gram34_run0Rows.map Grid.ofRows
private theorem box5148_5_gram34_run0_eq : (box5148_5_gram30_right.bind (run row5148Orientation.signs 8 0xb362806260323210a183826321303210213032102130)) = box5148_5_gram34_run0 := by decide +kernel

private def box5148_5_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram34_run0.bind (run row5148Orientation.signs 3 0xb36280626032))).map Grid.toRows)
private def box5148_5_gram34_run8 : Option (Grid 12) := box5148_5_gram34_run8Rows.map Grid.ofRows
private theorem box5148_5_gram34_run8_eq : (box5148_5_gram34_run0.bind (run row5148Orientation.signs 3 0xb36280626032)) = box5148_5_gram34_run8 := by decide +kernel

private theorem box5148_5_gram34_run : box5148_5_gram30_right.bind (run row5148Orientation.signs 11 0xb362806260323210a183826321303210213032102130) = box5148_5_gram34_run8 :=
  run_from_eq row5148Orientation.signs 8 3 0xb362806260323210a183826321303210213032102130 box5148_5_gram34_run0_eq (box5148_5_gram34_run8_eq)

private def box5148_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram34_run8 0 0 3 10 (-50321834966579) false).map Grid.toRows)
private def box5148_5_gram34_left : Option (Grid 12) := box5148_5_gram34_leftRows.map Grid.ofRows
private theorem box5148_5_gram34_left_eq : splitChild? row5148Orientation.signs box5148_5_gram34_run8 0 0 3 10 (-50321834966579) false = box5148_5_gram34_left := by decide +kernel

private def box5148_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram34_run8 0 0 3 10 (-50321834966579) true).map Grid.toRows)
private def box5148_5_gram34_right : Option (Grid 12) := box5148_5_gram34_rightRows.map Grid.ofRows
private theorem box5148_5_gram34_right_eq : splitChild? row5148Orientation.signs box5148_5_gram34_run8 0 0 3 10 (-50321834966579) true = box5148_5_gram34_right := by decide +kernel

private def box5148_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram34_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_5_gram35_run0 : Option (Grid 12) := box5148_5_gram35_run0Rows.map Grid.ofRows
private theorem box5148_5_gram35_run0_eq : (box5148_5_gram34_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_5_gram35_run0 := by decide +kernel

private theorem box5148_5_gram35_run : box5148_5_gram34_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_5_gram35_run0 :=
  box5148_5_gram35_run0_eq

private def box5148_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram35_run0 0 0 2 10 (182626880537307) false).map Grid.toRows)
private def box5148_5_gram35_left : Option (Grid 12) := box5148_5_gram35_leftRows.map Grid.ofRows
private theorem box5148_5_gram35_left_eq : splitChild? row5148Orientation.signs box5148_5_gram35_run0 0 0 2 10 (182626880537307) false = box5148_5_gram35_left := by decide +kernel

private def box5148_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram35_run0 0 0 2 10 (182626880537307) true).map Grid.toRows)
private def box5148_5_gram35_right : Option (Grid 12) := box5148_5_gram35_rightRows.map Grid.ofRows
private theorem box5148_5_gram35_right_eq : splitChild? row5148Orientation.signs box5148_5_gram35_run0 0 0 2 10 (182626880537307) true = box5148_5_gram35_right := by decide +kernel

private def box5148_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram35_left.bind (run row5148Orientation.signs 8 0xa320a0b7b063ba32a032b3a7a062ba32))).map Grid.toRows)
private def box5148_5_gram36_run0 : Option (Grid 12) := box5148_5_gram36_run0Rows.map Grid.ofRows
private theorem box5148_5_gram36_run0_eq : (box5148_5_gram35_left.bind (run row5148Orientation.signs 8 0xa320a0b7b063ba32a032b3a7a062ba32)) = box5148_5_gram36_run0 := by decide +kernel

private theorem box5148_5_gram36_run : box5148_5_gram35_left.bind (run row5148Orientation.signs 8 0xa320a0b7b063ba32a032b3a7a062ba32) = box5148_5_gram36_run0 :=
  box5148_5_gram36_run0_eq

def box5148_5_gram36 : Tree 12 := .close 8 0xa320a0b7b063ba32a032b3a7a062ba32
private theorem box5148_5_gram36_checked : box5148_5_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram36_run (by decide +kernel)

private def box5148_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram35_right.bind (run row5148Orientation.signs 8 0xa53253a7758085a353a25362506285a265a2a652))).map Grid.toRows)
private def box5148_5_gram37_run0 : Option (Grid 12) := box5148_5_gram37_run0Rows.map Grid.ofRows
private theorem box5148_5_gram37_run0_eq : (box5148_5_gram35_right.bind (run row5148Orientation.signs 8 0xa53253a7758085a353a25362506285a265a2a652)) = box5148_5_gram37_run0 := by decide +kernel

private def box5148_5_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram37_run0.bind (run row5148Orientation.signs 2 0xa53253a7))).map Grid.toRows)
private def box5148_5_gram37_run8 : Option (Grid 12) := box5148_5_gram37_run8Rows.map Grid.ofRows
private theorem box5148_5_gram37_run8_eq : (box5148_5_gram37_run0.bind (run row5148Orientation.signs 2 0xa53253a7)) = box5148_5_gram37_run8 := by decide +kernel

private theorem box5148_5_gram37_run : box5148_5_gram35_right.bind (run row5148Orientation.signs 10 0xa53253a7758085a353a25362506285a265a2a652) = box5148_5_gram37_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xa53253a7758085a353a25362506285a265a2a652 box5148_5_gram37_run0_eq (box5148_5_gram37_run8_eq)

def box5148_5_gram37 : Tree 12 := .close 10 0xa53253a7758085a353a25362506285a265a2a652
private theorem box5148_5_gram37_checked : box5148_5_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box5148_5_gram37_run (by decide +kernel)

def box5148_5_gram35 : Tree 12 := .split 1 0x87a3 2 10 (182626880537307) box5148_5_gram36 box5148_5_gram37
private theorem box5148_5_gram35_checked : box5148_5_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box5148_5_gram35_run box5148_5_gram35_left_eq box5148_5_gram35_right_eq box5148_5_gram36_checked box5148_5_gram37_checked

private def box5148_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram34_right.bind (run row5148Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5148_5_gram38_run0 : Option (Grid 12) := box5148_5_gram38_run0Rows.map Grid.ofRows
private theorem box5148_5_gram38_run0_eq : (box5148_5_gram34_right.bind (run row5148Orientation.signs 1 0x4210)) = box5148_5_gram38_run0 := by decide +kernel

private theorem box5148_5_gram38_run : box5148_5_gram34_right.bind (run row5148Orientation.signs 1 0x4210) = box5148_5_gram38_run0 :=
  box5148_5_gram38_run0_eq

private def box5148_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram38_run0 0 0 2 10 (182626880537307) false).map Grid.toRows)
private def box5148_5_gram38_left : Option (Grid 12) := box5148_5_gram38_leftRows.map Grid.ofRows
private theorem box5148_5_gram38_left_eq : splitChild? row5148Orientation.signs box5148_5_gram38_run0 0 0 2 10 (182626880537307) false = box5148_5_gram38_left := by decide +kernel

private def box5148_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_5_gram38_run0 0 0 2 10 (182626880537307) true).map Grid.toRows)
private def box5148_5_gram38_right : Option (Grid 12) := box5148_5_gram38_rightRows.map Grid.ofRows
private theorem box5148_5_gram38_right_eq : splitChild? row5148Orientation.signs box5148_5_gram38_run0 0 0 2 10 (182626880537307) true = box5148_5_gram38_right := by decide +kernel

private def box5148_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram38_left.bind (run row5148Orientation.signs 3 0x3120328682a3))).map Grid.toRows)
private def box5148_5_gram39_run0 : Option (Grid 12) := box5148_5_gram39_run0Rows.map Grid.ofRows
private theorem box5148_5_gram39_run0_eq : (box5148_5_gram38_left.bind (run row5148Orientation.signs 3 0x3120328682a3)) = box5148_5_gram39_run0 := by decide +kernel

private theorem box5148_5_gram39_run : box5148_5_gram38_left.bind (run row5148Orientation.signs 3 0x3120328682a3) = box5148_5_gram39_run0 :=
  box5148_5_gram39_run0_eq

def box5148_5_gram39 : Tree 12 := .close 3 0x3120328682a3
private theorem box5148_5_gram39_checked : box5148_5_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box5148_5_gram39_run (by decide +kernel)

private def box5148_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram38_right.bind (run row5148Orientation.signs 8 0x324142a8a483a4314321428682a3a162a652))).map Grid.toRows)
private def box5148_5_gram40_run0 : Option (Grid 12) := box5148_5_gram40_run0Rows.map Grid.ofRows
private theorem box5148_5_gram40_run0_eq : (box5148_5_gram38_right.bind (run row5148Orientation.signs 8 0x324142a8a483a4314321428682a3a162a652)) = box5148_5_gram40_run0 := by decide +kernel

private def box5148_5_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_5_gram40_run0.bind (run row5148Orientation.signs 1 0x3241))).map Grid.toRows)
private def box5148_5_gram40_run8 : Option (Grid 12) := box5148_5_gram40_run8Rows.map Grid.ofRows
private theorem box5148_5_gram40_run8_eq : (box5148_5_gram40_run0.bind (run row5148Orientation.signs 1 0x3241)) = box5148_5_gram40_run8 := by decide +kernel

private theorem box5148_5_gram40_run : box5148_5_gram38_right.bind (run row5148Orientation.signs 9 0x324142a8a483a4314321428682a3a162a652) = box5148_5_gram40_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x324142a8a483a4314321428682a3a162a652 box5148_5_gram40_run0_eq (box5148_5_gram40_run8_eq)

def box5148_5_gram40 : Tree 12 := .close 9 0x324142a8a483a4314321428682a3a162a652
private theorem box5148_5_gram40_checked : box5148_5_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box5148_5_gram40_run (by decide +kernel)

def box5148_5_gram38 : Tree 12 := .split 1 0x4210 2 10 (182626880537307) box5148_5_gram39 box5148_5_gram40
private theorem box5148_5_gram38_checked : box5148_5_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box5148_5_gram38_run box5148_5_gram38_left_eq box5148_5_gram38_right_eq box5148_5_gram39_checked box5148_5_gram40_checked

def box5148_5_gram34 : Tree 12 := .split 11 0xb362806260323210a183826321303210213032102130 3 10 (-50321834966579) box5148_5_gram35 box5148_5_gram38
private theorem box5148_5_gram34_checked : box5148_5_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box5148_5_gram34_run box5148_5_gram34_left_eq box5148_5_gram34_right_eq box5148_5_gram35_checked box5148_5_gram38_checked

def box5148_5_gram30 : Tree 12 := .split 2 0x65a2a652 2 3 (80429427556316) box5148_5_gram31 box5148_5_gram34
private theorem box5148_5_gram30_checked : box5148_5_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box5148_5_gram30_run box5148_5_gram30_left_eq box5148_5_gram30_right_eq box5148_5_gram31_checked box5148_5_gram34_checked

def box5148_5_gram26 : Tree 12 := .split 2 0x53a7a073 2 10 (159249262494504) box5148_5_gram27 box5148_5_gram30
private theorem box5148_5_gram26_checked : box5148_5_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_5_gram26_run box5148_5_gram26_left_eq box5148_5_gram26_right_eq box5148_5_gram27_checked box5148_5_gram30_checked

def box5148_5_gram8 : Tree 12 := .split 13 0x3210213032106032326121303210326121303210326121303210 3 10 (-81660115695471) box5148_5_gram9 box5148_5_gram26
private theorem box5148_5_gram8_checked : box5148_5_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_5_gram8_run box5148_5_gram8_left_eq box5148_5_gram8_right_eq box5148_5_gram9_checked box5148_5_gram26_checked

def box5148_5_gram0 : Tree 12 := .split 2 0x40314381 2 10 (112494026408898) box5148_5_gram1 box5148_5_gram8
private theorem box5148_5_gram0_checked : box5148_5_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_5_start = true :=
  Tree.checkToFrom_split_eq box5148_5_gram0_run box5148_5_gram0_left_eq box5148_5_gram0_right_eq box5148_5_gram1_checked box5148_5_gram8_checked

def box5148_5 : CoherenceTree 12 := .box box5148_5_gram0

theorem box5148_5_checked : box5148_5.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box5148_5_gram0)
    box5148_5_start_eq box5148_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
