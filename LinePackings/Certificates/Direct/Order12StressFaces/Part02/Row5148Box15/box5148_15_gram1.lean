module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Box15.Bounds

/-! # Gram checks for row 5148 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5148_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram0_left.bind (run row5148Orientation.signs 8 0xb362321021303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5148_15_gram1_run0 : Option (Grid 12) := box5148_15_gram1_run0Rows.map Grid.ofRows
private theorem box5148_15_gram1_run0_eq : (box5148_15_gram0_left.bind (run row5148Orientation.signs 8 0xb362321021303210326121303210326121303210326121303210326121303210326121303210)) = box5148_15_gram1_run0 := by decide +kernel

private def box5148_15_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram1_run0.bind (run row5148Orientation.signs 8 0xb3623210213032103261213032103261213032103261))).map Grid.toRows)
private def box5148_15_gram1_run8 : Option (Grid 12) := box5148_15_gram1_run8Rows.map Grid.ofRows
private theorem box5148_15_gram1_run8_eq : (box5148_15_gram1_run0.bind (run row5148Orientation.signs 8 0xb3623210213032103261213032103261213032103261)) = box5148_15_gram1_run8 := by decide +kernel

private def box5148_15_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram1_run8.bind (run row5148Orientation.signs 3 0xb36232102130))).map Grid.toRows)
private def box5148_15_gram1_run16 : Option (Grid 12) := box5148_15_gram1_run16Rows.map Grid.ofRows
private theorem box5148_15_gram1_run16_eq : (box5148_15_gram1_run8.bind (run row5148Orientation.signs 3 0xb36232102130)) = box5148_15_gram1_run16 := by decide +kernel

private theorem box5148_15_gram1_run : box5148_15_gram0_left.bind (run row5148Orientation.signs 19 0xb362321021303210326121303210326121303210326121303210326121303210326121303210) = box5148_15_gram1_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0xb362321021303210326121303210326121303210326121303210326121303210326121303210 box5148_15_gram1_run0_eq (run_from_eq row5148Orientation.signs 8 3 0xb3623210213032103261213032103261213032103261 box5148_15_gram1_run8_eq (box5148_15_gram1_run16_eq))

private def box5148_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram1_run16 0 0 3 10 (-87716135059858) false).map Grid.toRows)
private def box5148_15_gram1_left : Option (Grid 12) := box5148_15_gram1_leftRows.map Grid.ofRows
private theorem box5148_15_gram1_left_eq : splitChild? row5148Orientation.signs box5148_15_gram1_run16 0 0 3 10 (-87716135059858) false = box5148_15_gram1_left := by decide +kernel

private def box5148_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram1_run16 0 0 3 10 (-87716135059858) true).map Grid.toRows)
private def box5148_15_gram1_right : Option (Grid 12) := box5148_15_gram1_rightRows.map Grid.ofRows
private theorem box5148_15_gram1_right_eq : splitChild? row5148Orientation.signs box5148_15_gram1_run16 0 0 3 10 (-87716135059858) true = box5148_15_gram1_right := by decide +kernel

private def box5148_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram1_left.bind (run row5148Orientation.signs 8 0xa162a38787a3a683a38787a3a38787a3a387))).map Grid.toRows)
private def box5148_15_gram2_run0 : Option (Grid 12) := box5148_15_gram2_run0Rows.map Grid.ofRows
private theorem box5148_15_gram2_run0_eq : (box5148_15_gram1_left.bind (run row5148Orientation.signs 8 0xa162a38787a3a683a38787a3a38787a3a387)) = box5148_15_gram2_run0 := by decide +kernel

private def box5148_15_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram2_run0.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_15_gram2_run8 : Option (Grid 12) := box5148_15_gram2_run8Rows.map Grid.ofRows
private theorem box5148_15_gram2_run8_eq : (box5148_15_gram2_run0.bind (run row5148Orientation.signs 1 0xa162)) = box5148_15_gram2_run8 := by decide +kernel

private theorem box5148_15_gram2_run : box5148_15_gram1_left.bind (run row5148Orientation.signs 9 0xa162a38787a3a683a38787a3a38787a3a387) = box5148_15_gram2_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa162a38787a3a683a38787a3a38787a3a387 box5148_15_gram2_run0_eq (box5148_15_gram2_run8_eq)

private def box5148_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram2_run8 0 0 2 10 (74831993377561) false).map Grid.toRows)
private def box5148_15_gram2_left : Option (Grid 12) := box5148_15_gram2_leftRows.map Grid.ofRows
private theorem box5148_15_gram2_left_eq : splitChild? row5148Orientation.signs box5148_15_gram2_run8 0 0 2 10 (74831993377561) false = box5148_15_gram2_left := by decide +kernel

private def box5148_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram2_run8 0 0 2 10 (74831993377561) true).map Grid.toRows)
private def box5148_15_gram2_right : Option (Grid 12) := box5148_15_gram2_rightRows.map Grid.ofRows
private theorem box5148_15_gram2_right_eq : splitChild? row5148Orientation.signs box5148_15_gram2_run8 0 0 2 10 (74831993377561) true = box5148_15_gram2_right := by decide +kernel

private def box5148_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram2_left.bind (run row5148Orientation.signs 8 0xba73b3a2ba3232a1a231b3a2ba62a132a621))).map Grid.toRows)
private def box5148_15_gram3_run0 : Option (Grid 12) := box5148_15_gram3_run0Rows.map Grid.ofRows
private theorem box5148_15_gram3_run0_eq : (box5148_15_gram2_left.bind (run row5148Orientation.signs 8 0xba73b3a2ba3232a1a231b3a2ba62a132a621)) = box5148_15_gram3_run0 := by decide +kernel

private def box5148_15_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram3_run0.bind (run row5148Orientation.signs 1 0xba73))).map Grid.toRows)
private def box5148_15_gram3_run8 : Option (Grid 12) := box5148_15_gram3_run8Rows.map Grid.ofRows
private theorem box5148_15_gram3_run8_eq : (box5148_15_gram3_run0.bind (run row5148Orientation.signs 1 0xba73)) = box5148_15_gram3_run8 := by decide +kernel

private theorem box5148_15_gram3_run : box5148_15_gram2_left.bind (run row5148Orientation.signs 9 0xba73b3a2ba3232a1a231b3a2ba62a132a621) = box5148_15_gram3_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xba73b3a2ba3232a1a231b3a2ba62a132a621 box5148_15_gram3_run0_eq (box5148_15_gram3_run8_eq)

def box5148_15_gram3 : Tree 12 := .close 9 0xba73b3a2ba3232a1a231b3a2ba62a132a621
private theorem box5148_15_gram3_checked : box5148_15_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram3_run (by decide +kernel)

private def box5148_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram2_right.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_15_gram4_run0 : Option (Grid 12) := box5148_15_gram4_run0Rows.map Grid.ofRows
private theorem box5148_15_gram4_run0_eq : (box5148_15_gram2_right.bind (run row5148Orientation.signs 1 0xa162)) = box5148_15_gram4_run0 := by decide +kernel

private theorem box5148_15_gram4_run : box5148_15_gram2_right.bind (run row5148Orientation.signs 1 0xa162) = box5148_15_gram4_run0 :=
  box5148_15_gram4_run0_eq

private def box5148_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram4_run0 0 0 2 3 (88202709884782) false).map Grid.toRows)
private def box5148_15_gram4_left : Option (Grid 12) := box5148_15_gram4_leftRows.map Grid.ofRows
private theorem box5148_15_gram4_left_eq : splitChild? row5148Orientation.signs box5148_15_gram4_run0 0 0 2 3 (88202709884782) false = box5148_15_gram4_left := by decide +kernel

private def box5148_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram4_run0 0 0 2 3 (88202709884782) true).map Grid.toRows)
private def box5148_15_gram4_right : Option (Grid 12) := box5148_15_gram4_rightRows.map Grid.ofRows
private theorem box5148_15_gram4_right_eq : splitChild? row5148Orientation.signs box5148_15_gram4_run0 0 0 2 3 (88202709884782) true = box5148_15_gram4_right := by decide +kernel

private def box5148_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram4_left.bind (run row5148Orientation.signs 8 0xa310a0b7b063b362a062ba32a632a1326032))).map Grid.toRows)
private def box5148_15_gram5_run0 : Option (Grid 12) := box5148_15_gram5_run0Rows.map Grid.ofRows
private theorem box5148_15_gram5_run0_eq : (box5148_15_gram4_left.bind (run row5148Orientation.signs 8 0xa310a0b7b063b362a062ba32a632a1326032)) = box5148_15_gram5_run0 := by decide +kernel

private def box5148_15_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram5_run0.bind (run row5148Orientation.signs 1 0xa310))).map Grid.toRows)
private def box5148_15_gram5_run8 : Option (Grid 12) := box5148_15_gram5_run8Rows.map Grid.ofRows
private theorem box5148_15_gram5_run8_eq : (box5148_15_gram5_run0.bind (run row5148Orientation.signs 1 0xa310)) = box5148_15_gram5_run8 := by decide +kernel

private theorem box5148_15_gram5_run : box5148_15_gram4_left.bind (run row5148Orientation.signs 9 0xa310a0b7b063b362a062ba32a632a1326032) = box5148_15_gram5_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa310a0b7b063b362a062ba32a632a1326032 box5148_15_gram5_run0_eq (box5148_15_gram5_run8_eq)

def box5148_15_gram5 : Tree 12 := .close 9 0xa310a0b7b063b362a062ba32a632a1326032
private theorem box5148_15_gram5_checked : box5148_15_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram5_run (by decide +kernel)

private def box5148_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram4_right.bind (run row5148Orientation.signs 7 0x321021a3a32121303210a1322130))).map Grid.toRows)
private def box5148_15_gram6_run0 : Option (Grid 12) := box5148_15_gram6_run0Rows.map Grid.ofRows
private theorem box5148_15_gram6_run0_eq : (box5148_15_gram4_right.bind (run row5148Orientation.signs 7 0x321021a3a32121303210a1322130)) = box5148_15_gram6_run0 := by decide +kernel

private theorem box5148_15_gram6_run : box5148_15_gram4_right.bind (run row5148Orientation.signs 7 0x321021a3a32121303210a1322130) = box5148_15_gram6_run0 :=
  box5148_15_gram6_run0_eq

def box5148_15_gram6 : Tree 12 := .close 7 0x321021a3a32121303210a1322130
private theorem box5148_15_gram6_checked : box5148_15_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram6_run (by decide +kernel)

def box5148_15_gram4 : Tree 12 := .split 1 0xa162 2 3 (88202709884782) box5148_15_gram5 box5148_15_gram6
private theorem box5148_15_gram4_checked : box5148_15_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram4_run box5148_15_gram4_left_eq box5148_15_gram4_right_eq box5148_15_gram5_checked box5148_15_gram6_checked

def box5148_15_gram2 : Tree 12 := .split 9 0xa162a38787a3a683a38787a3a38787a3a387 2 10 (74831993377561) box5148_15_gram3 box5148_15_gram4
private theorem box5148_15_gram2_checked : box5148_15_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram2_run box5148_15_gram2_left_eq box5148_15_gram2_right_eq box5148_15_gram3_checked box5148_15_gram4_checked

private def box5148_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram1_right.bind (run row5148Orientation.signs 5 0xa0626032a073a6b2ba32))).map Grid.toRows)
private def box5148_15_gram7_run0 : Option (Grid 12) := box5148_15_gram7_run0Rows.map Grid.ofRows
private theorem box5148_15_gram7_run0_eq : (box5148_15_gram1_right.bind (run row5148Orientation.signs 5 0xa0626032a073a6b2ba32)) = box5148_15_gram7_run0 := by decide +kernel

private theorem box5148_15_gram7_run : box5148_15_gram1_right.bind (run row5148Orientation.signs 5 0xa0626032a073a6b2ba32) = box5148_15_gram7_run0 :=
  box5148_15_gram7_run0_eq

private def box5148_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram7_run0 0 0 2 10 (74831993377561) false).map Grid.toRows)
private def box5148_15_gram7_left : Option (Grid 12) := box5148_15_gram7_leftRows.map Grid.ofRows
private theorem box5148_15_gram7_left_eq : splitChild? row5148Orientation.signs box5148_15_gram7_run0 0 0 2 10 (74831993377561) false = box5148_15_gram7_left := by decide +kernel

private def box5148_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_15_gram7_run0 0 0 2 10 (74831993377561) true).map Grid.toRows)
private def box5148_15_gram7_right : Option (Grid 12) := box5148_15_gram7_rightRows.map Grid.ofRows
private theorem box5148_15_gram7_right_eq : splitChild? row5148Orientation.signs box5148_15_gram7_run0 0 0 2 10 (74831993377561) true = box5148_15_gram7_right := by decide +kernel

private def box5148_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram7_left.bind (run row5148Orientation.signs 4 0xba62ba3232a0a620))).map Grid.toRows)
private def box5148_15_gram8_run0 : Option (Grid 12) := box5148_15_gram8_run0Rows.map Grid.ofRows
private theorem box5148_15_gram8_run0_eq : (box5148_15_gram7_left.bind (run row5148Orientation.signs 4 0xba62ba3232a0a620)) = box5148_15_gram8_run0 := by decide +kernel

private theorem box5148_15_gram8_run : box5148_15_gram7_left.bind (run row5148Orientation.signs 4 0xba62ba3232a0a620) = box5148_15_gram8_run0 :=
  box5148_15_gram8_run0_eq

def box5148_15_gram8 : Tree 12 := .close 4 0xba62ba3232a0a620
private theorem box5148_15_gram8_checked : box5148_15_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box5148_15_gram8_run (by decide +kernel)

private def box5148_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram7_right.bind (run row5148Orientation.signs 8 0xa0b7b0a7b0a6b063a6b260a2b362a062ba32603232a0a370a6b2b362a062ba3232a0a6b2a062ba3232a0))).map Grid.toRows)
private def box5148_15_gram9_run0 : Option (Grid 12) := box5148_15_gram9_run0Rows.map Grid.ofRows
private theorem box5148_15_gram9_run0_eq : (box5148_15_gram7_right.bind (run row5148Orientation.signs 8 0xa0b7b0a7b0a6b063a6b260a2b362a062ba32603232a0a370a6b2b362a062ba3232a0a6b2a062ba3232a0)) = box5148_15_gram9_run0 := by decide +kernel

private def box5148_15_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram9_run0.bind (run row5148Orientation.signs 8 0xa0b7b0a7b0a6b063a6b260a2b362a062ba32603232a0a370a6b2))).map Grid.toRows)
private def box5148_15_gram9_run8 : Option (Grid 12) := box5148_15_gram9_run8Rows.map Grid.ofRows
private theorem box5148_15_gram9_run8_eq : (box5148_15_gram9_run0.bind (run row5148Orientation.signs 8 0xa0b7b0a7b0a6b063a6b260a2b362a062ba32603232a0a370a6b2)) = box5148_15_gram9_run8 := by decide +kernel

private def box5148_15_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_15_gram9_run8.bind (run row5148Orientation.signs 5 0xa0b7b0a7b0a6b063a6b2))).map Grid.toRows)
private def box5148_15_gram9_run16 : Option (Grid 12) := box5148_15_gram9_run16Rows.map Grid.ofRows
private theorem box5148_15_gram9_run16_eq : (box5148_15_gram9_run8.bind (run row5148Orientation.signs 5 0xa0b7b0a7b0a6b063a6b2)) = box5148_15_gram9_run16 := by decide +kernel

private theorem box5148_15_gram9_run : box5148_15_gram7_right.bind (run row5148Orientation.signs 21 0xa0b7b0a7b0a6b063a6b260a2b362a062ba32603232a0a370a6b2b362a062ba3232a0a6b2a062ba3232a0) = box5148_15_gram9_run16 :=
  run_from_eq row5148Orientation.signs 8 13 0xa0b7b0a7b0a6b063a6b260a2b362a062ba32603232a0a370a6b2b362a062ba3232a0a6b2a062ba3232a0 box5148_15_gram9_run0_eq (run_from_eq row5148Orientation.signs 8 5 0xa0b7b0a7b0a6b063a6b260a2b362a062ba32603232a0a370a6b2 box5148_15_gram9_run8_eq (box5148_15_gram9_run16_eq))

def box5148_15_gram9 : Tree 12 := .close 21 0xa0b7b0a7b0a6b063a6b260a2b362a062ba32603232a0a370a6b2b362a062ba3232a0a6b2a062ba3232a0
private theorem box5148_15_gram9_checked : box5148_15_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box5148_15_gram9_run (by decide +kernel)

def box5148_15_gram7 : Tree 12 := .split 5 0xa0626032a073a6b2ba32 2 10 (74831993377561) box5148_15_gram8 box5148_15_gram9
private theorem box5148_15_gram7_checked : box5148_15_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box5148_15_gram7_run box5148_15_gram7_left_eq box5148_15_gram7_right_eq box5148_15_gram8_checked box5148_15_gram9_checked

def box5148_15_gram1 : Tree 12 := .split 19 0xb362321021303210326121303210326121303210326121303210326121303210326121303210 3 10 (-87716135059858) box5148_15_gram2 box5148_15_gram7
theorem box5148_15_gram1_checked : box5148_15_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_15_gram1_run box5148_15_gram1_left_eq box5148_15_gram1_right_eq box5148_15_gram2_checked box5148_15_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
