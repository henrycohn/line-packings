module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5148_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box5148_11_start : Option (Grid 12) := box5148_11_startRows.map Grid.ofRows
private theorem box5148_11_start_eq : (some (angleStart row5148Pattern row5148Cuts (207851678114774, 208221114021707))) = box5148_11_start := by decide +kernel

private def box5148_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_start.bind (run row5148Orientation.signs 4 0x4031a483a1634381))).map Grid.toRows)
private def box5148_11_gram0_run0 : Option (Grid 12) := box5148_11_gram0_run0Rows.map Grid.ofRows
private theorem box5148_11_gram0_run0_eq : (box5148_11_start.bind (run row5148Orientation.signs 4 0x4031a483a1634381)) = box5148_11_gram0_run0 := by decide +kernel

private theorem box5148_11_gram0_run : box5148_11_start.bind (run row5148Orientation.signs 4 0x4031a483a1634381) = box5148_11_gram0_run0 :=
  box5148_11_gram0_run0_eq

private def box5148_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram0_run0 0 0 2 10 (116858542213402) false).map Grid.toRows)
private def box5148_11_gram0_left : Option (Grid 12) := box5148_11_gram0_leftRows.map Grid.ofRows
private theorem box5148_11_gram0_left_eq : splitChild? row5148Orientation.signs box5148_11_gram0_run0 0 0 2 10 (116858542213402) false = box5148_11_gram0_left := by decide +kernel

private def box5148_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram0_run0 0 0 2 10 (116858542213402) true).map Grid.toRows)
private def box5148_11_gram0_right : Option (Grid 12) := box5148_11_gram0_rightRows.map Grid.ofRows
private theorem box5148_11_gram0_right_eq : splitChild? row5148Orientation.signs box5148_11_gram0_run0 0 0 2 10 (116858542213402) true = box5148_11_gram0_right := by decide +kernel

private def box5148_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram0_left.bind (run row5148Orientation.signs 8 0xb3626032321021303261213032102130321032612130321032612130326121303210326121303210))).map Grid.toRows)
private def box5148_11_gram1_run0 : Option (Grid 12) := box5148_11_gram1_run0Rows.map Grid.ofRows
private theorem box5148_11_gram1_run0_eq : (box5148_11_gram0_left.bind (run row5148Orientation.signs 8 0xb3626032321021303261213032102130321032612130321032612130326121303210326121303210)) = box5148_11_gram1_run0 := by decide +kernel

private def box5148_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram1_run0.bind (run row5148Orientation.signs 8 0xb36260323210213032612130321021303210326121303210))).map Grid.toRows)
private def box5148_11_gram1_run8 : Option (Grid 12) := box5148_11_gram1_run8Rows.map Grid.ofRows
private theorem box5148_11_gram1_run8_eq : (box5148_11_gram1_run0.bind (run row5148Orientation.signs 8 0xb36260323210213032612130321021303210326121303210)) = box5148_11_gram1_run8 := by decide +kernel

private def box5148_11_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram1_run8.bind (run row5148Orientation.signs 4 0xb362603232102130))).map Grid.toRows)
private def box5148_11_gram1_run16 : Option (Grid 12) := box5148_11_gram1_run16Rows.map Grid.ofRows
private theorem box5148_11_gram1_run16_eq : (box5148_11_gram1_run8.bind (run row5148Orientation.signs 4 0xb362603232102130)) = box5148_11_gram1_run16 := by decide +kernel

private theorem box5148_11_gram1_run : box5148_11_gram0_left.bind (run row5148Orientation.signs 20 0xb3626032321021303261213032102130321032612130321032612130326121303210326121303210) = box5148_11_gram1_run16 :=
  run_from_eq row5148Orientation.signs 8 12 0xb3626032321021303261213032102130321032612130321032612130326121303210326121303210 box5148_11_gram1_run0_eq (run_from_eq row5148Orientation.signs 8 4 0xb36260323210213032612130321021303210326121303210 box5148_11_gram1_run8_eq (box5148_11_gram1_run16_eq))

private def box5148_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram1_run16 0 0 3 10 (-85394599893381) false).map Grid.toRows)
private def box5148_11_gram1_left : Option (Grid 12) := box5148_11_gram1_leftRows.map Grid.ofRows
private theorem box5148_11_gram1_left_eq : splitChild? row5148Orientation.signs box5148_11_gram1_run16 0 0 3 10 (-85394599893381) false = box5148_11_gram1_left := by decide +kernel

private def box5148_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram1_run16 0 0 3 10 (-85394599893381) true).map Grid.toRows)
private def box5148_11_gram1_right : Option (Grid 12) := box5148_11_gram1_rightRows.map Grid.ofRows
private theorem box5148_11_gram1_right_eq : splitChild? row5148Orientation.signs box5148_11_gram1_run16 0 0 3 10 (-85394599893381) true = box5148_11_gram1_right := by decide +kernel

private def box5148_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram1_left.bind (run row5148Orientation.signs 8 0xa38787a3a162a38787a3a683a38787a3a387))).map Grid.toRows)
private def box5148_11_gram2_run0 : Option (Grid 12) := box5148_11_gram2_run0Rows.map Grid.ofRows
private theorem box5148_11_gram2_run0_eq : (box5148_11_gram1_left.bind (run row5148Orientation.signs 8 0xa38787a3a162a38787a3a683a38787a3a387)) = box5148_11_gram2_run0 := by decide +kernel

private def box5148_11_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram2_run0.bind (run row5148Orientation.signs 1 0xa387))).map Grid.toRows)
private def box5148_11_gram2_run8 : Option (Grid 12) := box5148_11_gram2_run8Rows.map Grid.ofRows
private theorem box5148_11_gram2_run8_eq : (box5148_11_gram2_run0.bind (run row5148Orientation.signs 1 0xa387)) = box5148_11_gram2_run8 := by decide +kernel

private theorem box5148_11_gram2_run : box5148_11_gram1_left.bind (run row5148Orientation.signs 9 0xa38787a3a162a38787a3a683a38787a3a387) = box5148_11_gram2_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xa38787a3a162a38787a3a683a38787a3a387 box5148_11_gram2_run0_eq (box5148_11_gram2_run8_eq)

private def box5148_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram2_run8 0 0 2 10 (71177256309250) false).map Grid.toRows)
private def box5148_11_gram2_left : Option (Grid 12) := box5148_11_gram2_leftRows.map Grid.ofRows
private theorem box5148_11_gram2_left_eq : splitChild? row5148Orientation.signs box5148_11_gram2_run8 0 0 2 10 (71177256309250) false = box5148_11_gram2_left := by decide +kernel

private def box5148_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram2_run8 0 0 2 10 (71177256309250) true).map Grid.toRows)
private def box5148_11_gram2_right : Option (Grid 12) := box5148_11_gram2_rightRows.map Grid.ofRows
private theorem box5148_11_gram2_right_eq : splitChild? row5148Orientation.signs box5148_11_gram2_run8 0 0 2 10 (71177256309250) true = box5148_11_gram2_right := by decide +kernel

private def box5148_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram2_left.bind (run row5148Orientation.signs 6 0xba73a3b2b3a2ba62ba32a621))).map Grid.toRows)
private def box5148_11_gram3_run0 : Option (Grid 12) := box5148_11_gram3_run0Rows.map Grid.ofRows
private theorem box5148_11_gram3_run0_eq : (box5148_11_gram2_left.bind (run row5148Orientation.signs 6 0xba73a3b2b3a2ba62ba32a621)) = box5148_11_gram3_run0 := by decide +kernel

private theorem box5148_11_gram3_run : box5148_11_gram2_left.bind (run row5148Orientation.signs 6 0xba73a3b2b3a2ba62ba32a621) = box5148_11_gram3_run0 :=
  box5148_11_gram3_run0_eq

def box5148_11_gram3 : Tree 12 := .close 6 0xba73a3b2b3a2ba62ba32a621
private theorem box5148_11_gram3_checked : box5148_11_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram3_run (by decide +kernel)

private def box5148_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram2_right.bind (run row5148Orientation.signs 2 0xa031a162))).map Grid.toRows)
private def box5148_11_gram4_run0 : Option (Grid 12) := box5148_11_gram4_run0Rows.map Grid.ofRows
private theorem box5148_11_gram4_run0_eq : (box5148_11_gram2_right.bind (run row5148Orientation.signs 2 0xa031a162)) = box5148_11_gram4_run0 := by decide +kernel

private theorem box5148_11_gram4_run : box5148_11_gram2_right.bind (run row5148Orientation.signs 2 0xa031a162) = box5148_11_gram4_run0 :=
  box5148_11_gram4_run0_eq

private def box5148_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram4_run0 0 0 2 3 (85062988425743) false).map Grid.toRows)
private def box5148_11_gram4_left : Option (Grid 12) := box5148_11_gram4_leftRows.map Grid.ofRows
private theorem box5148_11_gram4_left_eq : splitChild? row5148Orientation.signs box5148_11_gram4_run0 0 0 2 3 (85062988425743) false = box5148_11_gram4_left := by decide +kernel

private def box5148_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram4_run0 0 0 2 3 (85062988425743) true).map Grid.toRows)
private def box5148_11_gram4_right : Option (Grid 12) := box5148_11_gram4_rightRows.map Grid.ofRows
private theorem box5148_11_gram4_right_eq : splitChild? row5148Orientation.signs box5148_11_gram4_run0 0 0 2 3 (85062988425743) true = box5148_11_gram4_right := by decide +kernel

private def box5148_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram4_left.bind (run row5148Orientation.signs 8 0xb0a7b063b362a062ba32a632603232612130))).map Grid.toRows)
private def box5148_11_gram5_run0 : Option (Grid 12) := box5148_11_gram5_run0Rows.map Grid.ofRows
private theorem box5148_11_gram5_run0_eq : (box5148_11_gram4_left.bind (run row5148Orientation.signs 8 0xb0a7b063b362a062ba32a632603232612130)) = box5148_11_gram5_run0 := by decide +kernel

private def box5148_11_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram5_run0.bind (run row5148Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box5148_11_gram5_run8 : Option (Grid 12) := box5148_11_gram5_run8Rows.map Grid.ofRows
private theorem box5148_11_gram5_run8_eq : (box5148_11_gram5_run0.bind (run row5148Orientation.signs 1 0xb0a7)) = box5148_11_gram5_run8 := by decide +kernel

private theorem box5148_11_gram5_run : box5148_11_gram4_left.bind (run row5148Orientation.signs 9 0xb0a7b063b362a062ba32a632603232612130) = box5148_11_gram5_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xb0a7b063b362a062ba32a632603232612130 box5148_11_gram5_run0_eq (box5148_11_gram5_run8_eq)

def box5148_11_gram5 : Tree 12 := .close 9 0xb0a7b063b362a062ba32a632603232612130
private theorem box5148_11_gram5_checked : box5148_11_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram5_run (by decide +kernel)

private def box5148_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram4_right.bind (run row5148Orientation.signs 8 0xa062a632a231a031a621a32121303210a1322130))).map Grid.toRows)
private def box5148_11_gram6_run0 : Option (Grid 12) := box5148_11_gram6_run0Rows.map Grid.ofRows
private theorem box5148_11_gram6_run0_eq : (box5148_11_gram4_right.bind (run row5148Orientation.signs 8 0xa062a632a231a031a621a32121303210a1322130)) = box5148_11_gram6_run0 := by decide +kernel

private def box5148_11_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram6_run0.bind (run row5148Orientation.signs 2 0xa062a632))).map Grid.toRows)
private def box5148_11_gram6_run8 : Option (Grid 12) := box5148_11_gram6_run8Rows.map Grid.ofRows
private theorem box5148_11_gram6_run8_eq : (box5148_11_gram6_run0.bind (run row5148Orientation.signs 2 0xa062a632)) = box5148_11_gram6_run8 := by decide +kernel

private theorem box5148_11_gram6_run : box5148_11_gram4_right.bind (run row5148Orientation.signs 10 0xa062a632a231a031a621a32121303210a1322130) = box5148_11_gram6_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xa062a632a231a031a621a32121303210a1322130 box5148_11_gram6_run0_eq (box5148_11_gram6_run8_eq)

def box5148_11_gram6 : Tree 12 := .close 10 0xa062a632a231a031a621a32121303210a1322130
private theorem box5148_11_gram6_checked : box5148_11_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram6_run (by decide +kernel)

def box5148_11_gram4 : Tree 12 := .split 2 0xa031a162 2 3 (85062988425743) box5148_11_gram5 box5148_11_gram6
private theorem box5148_11_gram4_checked : box5148_11_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram4_run box5148_11_gram4_left_eq box5148_11_gram4_right_eq box5148_11_gram5_checked box5148_11_gram6_checked

def box5148_11_gram2 : Tree 12 := .split 9 0xa38787a3a162a38787a3a683a38787a3a387 2 10 (71177256309250) box5148_11_gram3 box5148_11_gram4
private theorem box5148_11_gram2_checked : box5148_11_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_11_gram2_run box5148_11_gram2_left_eq box5148_11_gram2_right_eq box5148_11_gram3_checked box5148_11_gram4_checked

private def box5148_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram1_right.bind (run row5148Orientation.signs 8 0xa062a230a620a0b7b0a6b063a6b2a062ba32a6b2b362ba32603232a0a230a062a073a6b2ba32))).map Grid.toRows)
private def box5148_11_gram7_run0 : Option (Grid 12) := box5148_11_gram7_run0Rows.map Grid.ofRows
private theorem box5148_11_gram7_run0_eq : (box5148_11_gram1_right.bind (run row5148Orientation.signs 8 0xa062a230a620a0b7b0a6b063a6b2a062ba32a6b2b362ba32603232a0a230a062a073a6b2ba32)) = box5148_11_gram7_run0 := by decide +kernel

private def box5148_11_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram7_run0.bind (run row5148Orientation.signs 8 0xa062a230a620a0b7b0a6b063a6b2a062ba32a6b2b362))).map Grid.toRows)
private def box5148_11_gram7_run8 : Option (Grid 12) := box5148_11_gram7_run8Rows.map Grid.ofRows
private theorem box5148_11_gram7_run8_eq : (box5148_11_gram7_run0.bind (run row5148Orientation.signs 8 0xa062a230a620a0b7b0a6b063a6b2a062ba32a6b2b362)) = box5148_11_gram7_run8 := by decide +kernel

private def box5148_11_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram7_run8.bind (run row5148Orientation.signs 3 0xa062a230a620))).map Grid.toRows)
private def box5148_11_gram7_run16 : Option (Grid 12) := box5148_11_gram7_run16Rows.map Grid.ofRows
private theorem box5148_11_gram7_run16_eq : (box5148_11_gram7_run8.bind (run row5148Orientation.signs 3 0xa062a230a620)) = box5148_11_gram7_run16 := by decide +kernel

private theorem box5148_11_gram7_run : box5148_11_gram1_right.bind (run row5148Orientation.signs 19 0xa062a230a620a0b7b0a6b063a6b2a062ba32a6b2b362ba32603232a0a230a062a073a6b2ba32) = box5148_11_gram7_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0xa062a230a620a0b7b0a6b063a6b2a062ba32a6b2b362ba32603232a0a230a062a073a6b2ba32 box5148_11_gram7_run0_eq (run_from_eq row5148Orientation.signs 8 3 0xa062a230a620a0b7b0a6b063a6b2a062ba32a6b2b362 box5148_11_gram7_run8_eq (box5148_11_gram7_run16_eq))

def box5148_11_gram7 : Tree 12 := .close 19 0xa062a230a620a0b7b0a6b063a6b2a062ba32a6b2b362ba32603232a0a230a062a073a6b2ba32
private theorem box5148_11_gram7_checked : box5148_11_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram7_run (by decide +kernel)

def box5148_11_gram1 : Tree 12 := .split 20 0xb3626032321021303261213032102130321032612130321032612130326121303210326121303210 3 10 (-85394599893381) box5148_11_gram2 box5148_11_gram7
private theorem box5148_11_gram1_checked : box5148_11_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_11_gram1_run box5148_11_gram1_left_eq box5148_11_gram1_right_eq box5148_11_gram2_checked box5148_11_gram7_checked

private def box5148_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram0_right.bind (run row5148Orientation.signs 8 0x213032102130321032612130321032612130321032612130326121303210))).map Grid.toRows)
private def box5148_11_gram8_run0 : Option (Grid 12) := box5148_11_gram8_run0Rows.map Grid.ofRows
private theorem box5148_11_gram8_run0_eq : (box5148_11_gram0_right.bind (run row5148Orientation.signs 8 0x213032102130321032612130321032612130321032612130326121303210)) = box5148_11_gram8_run0 := by decide +kernel

private def box5148_11_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram8_run0.bind (run row5148Orientation.signs 7 0x2130321021303210326121303210))).map Grid.toRows)
private def box5148_11_gram8_run8 : Option (Grid 12) := box5148_11_gram8_run8Rows.map Grid.ofRows
private theorem box5148_11_gram8_run8_eq : (box5148_11_gram8_run0.bind (run row5148Orientation.signs 7 0x2130321021303210326121303210)) = box5148_11_gram8_run8 := by decide +kernel

private theorem box5148_11_gram8_run : box5148_11_gram0_right.bind (run row5148Orientation.signs 15 0x213032102130321032612130321032612130321032612130326121303210) = box5148_11_gram8_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x213032102130321032612130321032612130321032612130326121303210 box5148_11_gram8_run0_eq (box5148_11_gram8_run8_eq)

private def box5148_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram8_run8 0 0 3 10 (-85394599893381) false).map Grid.toRows)
private def box5148_11_gram8_left : Option (Grid 12) := box5148_11_gram8_leftRows.map Grid.ofRows
private theorem box5148_11_gram8_left_eq : splitChild? row5148Orientation.signs box5148_11_gram8_run8 0 0 3 10 (-85394599893381) false = box5148_11_gram8_left := by decide +kernel

private def box5148_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram8_run8 0 0 3 10 (-85394599893381) true).map Grid.toRows)
private def box5148_11_gram8_right : Option (Grid 12) := box5148_11_gram8_rightRows.map Grid.ofRows
private theorem box5148_11_gram8_right_eq : splitChild? row5148Orientation.signs box5148_11_gram8_run8 0 0 3 10 (-85394599893381) true = box5148_11_gram8_right := by decide +kernel

private def box5148_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram8_left.bind (run row5148Orientation.signs 5 0xa683a38787a3a387a483))).map Grid.toRows)
private def box5148_11_gram9_run0 : Option (Grid 12) := box5148_11_gram9_run0Rows.map Grid.ofRows
private theorem box5148_11_gram9_run0_eq : (box5148_11_gram8_left.bind (run row5148Orientation.signs 5 0xa683a38787a3a387a483)) = box5148_11_gram9_run0 := by decide +kernel

private theorem box5148_11_gram9_run : box5148_11_gram8_left.bind (run row5148Orientation.signs 5 0xa683a38787a3a387a483) = box5148_11_gram9_run0 :=
  box5148_11_gram9_run0_eq

private def box5148_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram9_run0 0 0 2 10 (162539828117554) false).map Grid.toRows)
private def box5148_11_gram9_left : Option (Grid 12) := box5148_11_gram9_leftRows.map Grid.ofRows
private theorem box5148_11_gram9_left_eq : splitChild? row5148Orientation.signs box5148_11_gram9_run0 0 0 2 10 (162539828117554) false = box5148_11_gram9_left := by decide +kernel

private def box5148_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram9_run0 0 0 2 10 (162539828117554) true).map Grid.toRows)
private def box5148_11_gram9_right : Option (Grid 12) := box5148_11_gram9_rightRows.map Grid.ofRows
private theorem box5148_11_gram9_right_eq : splitChild? row5148Orientation.signs box5148_11_gram9_run0 0 0 2 10 (162539828117554) true = box5148_11_gram9_right := by decide +kernel

private def box5148_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram9_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_11_gram10_run0 : Option (Grid 12) := box5148_11_gram10_run0Rows.map Grid.ofRows
private theorem box5148_11_gram10_run0_eq : (box5148_11_gram9_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_11_gram10_run0 := by decide +kernel

private theorem box5148_11_gram10_run : box5148_11_gram9_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_11_gram10_run0 :=
  box5148_11_gram10_run0_eq

private def box5148_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram10_run0 0 0 2 3 (85062988425743) false).map Grid.toRows)
private def box5148_11_gram10_left : Option (Grid 12) := box5148_11_gram10_leftRows.map Grid.ofRows
private theorem box5148_11_gram10_left_eq : splitChild? row5148Orientation.signs box5148_11_gram10_run0 0 0 2 3 (85062988425743) false = box5148_11_gram10_left := by decide +kernel

private def box5148_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram10_run0 0 0 2 3 (85062988425743) true).map Grid.toRows)
private def box5148_11_gram10_right : Option (Grid 12) := box5148_11_gram10_rightRows.map Grid.ofRows
private theorem box5148_11_gram10_right_eq : splitChild? row5148Orientation.signs box5148_11_gram10_run0 0 0 2 3 (85062988425743) true = box5148_11_gram10_right := by decide +kernel

private def box5148_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram10_left.bind (run row5148Orientation.signs 8 0x3261ba706130b063b362a062a63260323261a031ba732163b362a1326132))).map Grid.toRows)
private def box5148_11_gram11_run0 : Option (Grid 12) := box5148_11_gram11_run0Rows.map Grid.ofRows
private theorem box5148_11_gram11_run0_eq : (box5148_11_gram10_left.bind (run row5148Orientation.signs 8 0x3261ba706130b063b362a062a63260323261a031ba732163b362a1326132)) = box5148_11_gram11_run0 := by decide +kernel

private def box5148_11_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram11_run0.bind (run row5148Orientation.signs 7 0x3261ba706130b063b362a062a632))).map Grid.toRows)
private def box5148_11_gram11_run8 : Option (Grid 12) := box5148_11_gram11_run8Rows.map Grid.ofRows
private theorem box5148_11_gram11_run8_eq : (box5148_11_gram11_run0.bind (run row5148Orientation.signs 7 0x3261ba706130b063b362a062a632)) = box5148_11_gram11_run8 := by decide +kernel

private theorem box5148_11_gram11_run : box5148_11_gram10_left.bind (run row5148Orientation.signs 15 0x3261ba706130b063b362a062a63260323261a031ba732163b362a1326132) = box5148_11_gram11_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x3261ba706130b063b362a062a63260323261a031ba732163b362a1326132 box5148_11_gram11_run0_eq (box5148_11_gram11_run8_eq)

private def box5148_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram11_run8 0 0 3 10 (-111845513304618) false).map Grid.toRows)
private def box5148_11_gram11_left : Option (Grid 12) := box5148_11_gram11_leftRows.map Grid.ofRows
private theorem box5148_11_gram11_left_eq : splitChild? row5148Orientation.signs box5148_11_gram11_run8 0 0 3 10 (-111845513304618) false = box5148_11_gram11_left := by decide +kernel

private def box5148_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram11_run8 0 0 3 10 (-111845513304618) true).map Grid.toRows)
private def box5148_11_gram11_right : Option (Grid 12) := box5148_11_gram11_rightRows.map Grid.ofRows
private theorem box5148_11_gram11_right_eq : splitChild? row5148Orientation.signs box5148_11_gram11_run8 0 0 3 10 (-111845513304618) true = box5148_11_gram11_right := by decide +kernel

private def box5148_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram11_left.bind (run row5148Orientation.signs 8 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132))).map Grid.toRows)
private def box5148_11_gram12_run0 : Option (Grid 12) := box5148_11_gram12_run0Rows.map Grid.ofRows
private theorem box5148_11_gram12_run0_eq : (box5148_11_gram11_left.bind (run row5148Orientation.signs 8 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132)) = box5148_11_gram12_run0 := by decide +kernel

private def box5148_11_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram12_run0.bind (run row5148Orientation.signs 8 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031))).map Grid.toRows)
private def box5148_11_gram12_run8 : Option (Grid 12) := box5148_11_gram12_run8Rows.map Grid.ofRows
private theorem box5148_11_gram12_run8_eq : (box5148_11_gram12_run0.bind (run row5148Orientation.signs 8 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031)) = box5148_11_gram12_run8 := by decide +kernel

private def box5148_11_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram12_run8.bind (run row5148Orientation.signs 6 0x32b6b2a3ba73b3a2ba70a387))).map Grid.toRows)
private def box5148_11_gram12_run16 : Option (Grid 12) := box5148_11_gram12_run16Rows.map Grid.ofRows
private theorem box5148_11_gram12_run16_eq : (box5148_11_gram12_run8.bind (run row5148Orientation.signs 6 0x32b6b2a3ba73b3a2ba70a387)) = box5148_11_gram12_run16 := by decide +kernel

private theorem box5148_11_gram12_run : box5148_11_gram11_left.bind (run row5148Orientation.signs 22 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132) = box5148_11_gram12_run16 :=
  run_from_eq row5148Orientation.signs 8 14 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132 box5148_11_gram12_run0_eq (run_from_eq row5148Orientation.signs 8 6 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031 box5148_11_gram12_run8_eq (box5148_11_gram12_run16_eq))

def box5148_11_gram12 : Tree 12 := .close 22 0x32b6b2a3ba73b3a2ba70a387b28687a3b8738263b063b3a2b832a031ba70b3a783a7a38787a3a062a632a132
private theorem box5148_11_gram12_checked : box5148_11_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram12_run (by decide +kernel)

private def box5148_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram11_right.bind (run row5148Orientation.signs 4 0xb2a3ba73b3a2ba32))).map Grid.toRows)
private def box5148_11_gram13_run0 : Option (Grid 12) := box5148_11_gram13_run0Rows.map Grid.ofRows
private theorem box5148_11_gram13_run0_eq : (box5148_11_gram11_right.bind (run row5148Orientation.signs 4 0xb2a3ba73b3a2ba32)) = box5148_11_gram13_run0 := by decide +kernel

private theorem box5148_11_gram13_run : box5148_11_gram11_right.bind (run row5148Orientation.signs 4 0xb2a3ba73b3a2ba32) = box5148_11_gram13_run0 :=
  box5148_11_gram13_run0_eq

def box5148_11_gram13 : Tree 12 := .close 4 0xb2a3ba73b3a2ba32
private theorem box5148_11_gram13_checked : box5148_11_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram13_run (by decide +kernel)

def box5148_11_gram11 : Tree 12 := .split 15 0x3261ba706130b063b362a062a63260323261a031ba732163b362a1326132 3 10 (-111845513304618) box5148_11_gram12 box5148_11_gram13
private theorem box5148_11_gram11_checked : box5148_11_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_11_gram11_run box5148_11_gram11_left_eq box5148_11_gram11_right_eq box5148_11_gram12_checked box5148_11_gram13_checked

private def box5148_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram10_right.bind (run row5148Orientation.signs 8 0x403143214230321042a8826321304210321065a260324031432172302130421032102130321042a882632130))).map Grid.toRows)
private def box5148_11_gram14_run0 : Option (Grid 12) := box5148_11_gram14_run0Rows.map Grid.ofRows
private theorem box5148_11_gram14_run0_eq : (box5148_11_gram10_right.bind (run row5148Orientation.signs 8 0x403143214230321042a8826321304210321065a260324031432172302130421032102130321042a882632130)) = box5148_11_gram14_run0 := by decide +kernel

private def box5148_11_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram14_run0.bind (run row5148Orientation.signs 8 0x403143214230321042a8826321304210321065a26032403143217230))).map Grid.toRows)
private def box5148_11_gram14_run8 : Option (Grid 12) := box5148_11_gram14_run8Rows.map Grid.ofRows
private theorem box5148_11_gram14_run8_eq : (box5148_11_gram14_run0.bind (run row5148Orientation.signs 8 0x403143214230321042a8826321304210321065a26032403143217230)) = box5148_11_gram14_run8 := by decide +kernel

private def box5148_11_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram14_run8.bind (run row5148Orientation.signs 6 0x403143214230321042a88263))).map Grid.toRows)
private def box5148_11_gram14_run16 : Option (Grid 12) := box5148_11_gram14_run16Rows.map Grid.ofRows
private theorem box5148_11_gram14_run16_eq : (box5148_11_gram14_run8.bind (run row5148Orientation.signs 6 0x403143214230321042a88263)) = box5148_11_gram14_run16 := by decide +kernel

private theorem box5148_11_gram14_run : box5148_11_gram10_right.bind (run row5148Orientation.signs 22 0x403143214230321042a8826321304210321065a260324031432172302130421032102130321042a882632130) = box5148_11_gram14_run16 :=
  run_from_eq row5148Orientation.signs 8 14 0x403143214230321042a8826321304210321065a260324031432172302130421032102130321042a882632130 box5148_11_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 6 0x403143214230321042a8826321304210321065a26032403143217230 box5148_11_gram14_run8_eq (box5148_11_gram14_run16_eq))

private def box5148_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram14_run16 0 0 3 10 (-111845513304618) false).map Grid.toRows)
private def box5148_11_gram14_left : Option (Grid 12) := box5148_11_gram14_leftRows.map Grid.ofRows
private theorem box5148_11_gram14_left_eq : splitChild? row5148Orientation.signs box5148_11_gram14_run16 0 0 3 10 (-111845513304618) false = box5148_11_gram14_left := by decide +kernel

private def box5148_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram14_run16 0 0 3 10 (-111845513304618) true).map Grid.toRows)
private def box5148_11_gram14_right : Option (Grid 12) := box5148_11_gram14_rightRows.map Grid.ofRows
private theorem box5148_11_gram14_right_eq : splitChild? row5148Orientation.signs box5148_11_gram14_run16 0 0 3 10 (-111845513304618) true = box5148_11_gram14_right := by decide +kernel

private def box5148_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram14_left.bind (run row5148Orientation.signs 8 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a37483428382634031652143214230512042a883a7a38787a3a48350625142403143214230))).map Grid.toRows)
private def box5148_11_gram15_run0 : Option (Grid 12) := box5148_11_gram15_run0Rows.map Grid.ofRows
private theorem box5148_11_gram15_run0_eq : (box5148_11_gram14_left.bind (run row5148Orientation.signs 8 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a37483428382634031652143214230512042a883a7a38787a3a48350625142403143214230)) = box5148_11_gram15_run0 := by decide +kernel

private def box5148_11_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram15_run0.bind (run row5148Orientation.signs 8 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a37483428382634031652143214230512042a883a7))).map Grid.toRows)
private def box5148_11_gram15_run8 : Option (Grid 12) := box5148_11_gram15_run8Rows.map Grid.ofRows
private theorem box5148_11_gram15_run8_eq : (box5148_11_gram15_run0.bind (run row5148Orientation.signs 8 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a37483428382634031652143214230512042a883a7)) = box5148_11_gram15_run8 := by decide +kernel

private def box5148_11_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram15_run8.bind (run row5148Orientation.signs 8 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a374834283))).map Grid.toRows)
private def box5148_11_gram15_run16 : Option (Grid 12) := box5148_11_gram15_run16Rows.map Grid.ofRows
private theorem box5148_11_gram15_run16_eq : (box5148_11_gram15_run8.bind (run row5148Orientation.signs 8 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a374834283)) = box5148_11_gram15_run16 := by decide +kernel

private def box5148_11_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram15_run16.bind (run row5148Orientation.signs 8 0x3241213032a7a38772a575a487a374a354a372a342a3a483a283824372435362))).map Grid.toRows)
private def box5148_11_gram15_run24 : Option (Grid 12) := box5148_11_gram15_run24Rows.map Grid.ofRows
private theorem box5148_11_gram15_run24_eq : (box5148_11_gram15_run16.bind (run row5148Orientation.signs 8 0x3241213032a7a38772a575a487a374a354a372a342a3a483a283824372435362)) = box5148_11_gram15_run24 := by decide +kernel

private def box5148_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram15_run24.bind (run row5148Orientation.signs 8 0x3241213032a7a38772a575a487a374a3))).map Grid.toRows)
private def box5148_11_gram15_run32 : Option (Grid 12) := box5148_11_gram15_run32Rows.map Grid.ofRows
private theorem box5148_11_gram15_run32_eq : (box5148_11_gram15_run24.bind (run row5148Orientation.signs 8 0x3241213032a7a38772a575a487a374a3)) = box5148_11_gram15_run32 := by decide +kernel

private theorem box5148_11_gram15_run : box5148_11_gram14_left.bind (run row5148Orientation.signs 40 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a37483428382634031652143214230512042a883a7a38787a3a48350625142403143214230) = box5148_11_gram15_run32 :=
  run_from_eq row5148Orientation.signs 8 32 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a37483428382634031652143214230512042a883a7a38787a3a48350625142403143214230 box5148_11_gram15_run0_eq (run_from_eq row5148Orientation.signs 8 24 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a37483428382634031652143214230512042a883a7 box5148_11_gram15_run8_eq (run_from_eq row5148Orientation.signs 8 16 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a374834283 box5148_11_gram15_run16_eq (run_from_eq row5148Orientation.signs 8 8 0x3241213032a7a38772a575a487a374a354a372a342a3a483a283824372435362 box5148_11_gram15_run24_eq (box5148_11_gram15_run32_eq))))

def box5148_11_gram15 : Tree 12 := .close 40 0x3241213032a7a38772a575a487a374a354a372a342a3a483a2838243724353625342a43243214230a38787a37483428382634031652143214230512042a883a7a38787a3a48350625142403143214230
private theorem box5148_11_gram15_checked : box5148_11_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram15_run (by decide +kernel)

private def box5148_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram14_right.bind (run row5148Orientation.signs 8 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a483748382435142403143214230512042a840a35062a032a43187a3a062a632a132a031))).map Grid.toRows)
private def box5148_11_gram16_run0 : Option (Grid 12) := box5148_11_gram16_run0Rows.map Grid.ofRows
private theorem box5148_11_gram16_run0_eq : (box5148_11_gram14_right.bind (run row5148Orientation.signs 8 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a483748382435142403143214230512042a840a35062a032a43187a3a062a632a132a031)) = box5148_11_gram16_run0 := by decide +kernel

private def box5148_11_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram16_run0.bind (run row5148Orientation.signs 8 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a483748382435142403143214230512042a840a3))).map Grid.toRows)
private def box5148_11_gram16_run8 : Option (Grid 12) := box5148_11_gram16_run8Rows.map Grid.ofRows
private theorem box5148_11_gram16_run8_eq : (box5148_11_gram16_run0.bind (run row5148Orientation.signs 8 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a483748382435142403143214230512042a840a3)) = box5148_11_gram16_run8 := by decide +kernel

private def box5148_11_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram16_run8.bind (run row5148Orientation.signs 8 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a4837483))).map Grid.toRows)
private def box5148_11_gram16_run16 : Option (Grid 12) := box5148_11_gram16_run16Rows.map Grid.ofRows
private theorem box5148_11_gram16_run16_eq : (box5148_11_gram16_run8.bind (run row5148Orientation.signs 8 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a4837483)) = box5148_11_gram16_run16 := by decide +kernel

private def box5148_11_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram16_run16.bind (run row5148Orientation.signs 8 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342))).map Grid.toRows)
private def box5148_11_gram16_run24 : Option (Grid 12) := box5148_11_gram16_run24Rows.map Grid.ofRows
private theorem box5148_11_gram16_run24_eq : (box5148_11_gram16_run16.bind (run row5148Orientation.signs 8 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342)) = box5148_11_gram16_run24 := by decide +kernel

private def box5148_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram16_run24.bind (run row5148Orientation.signs 8 0x72a57543a243724354a25342a432432174a05340))).map Grid.toRows)
private def box5148_11_gram16_run32 : Option (Grid 12) := box5148_11_gram16_run32Rows.map Grid.ofRows
private theorem box5148_11_gram16_run32_eq : (box5148_11_gram16_run24.bind (run row5148Orientation.signs 8 0x72a57543a243724354a25342a432432174a05340)) = box5148_11_gram16_run32 := by decide +kernel

private def box5148_11_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram16_run32.bind (run row5148Orientation.signs 2 0x72a57543))).map Grid.toRows)
private def box5148_11_gram16_run40 : Option (Grid 12) := box5148_11_gram16_run40Rows.map Grid.ofRows
private theorem box5148_11_gram16_run40_eq : (box5148_11_gram16_run32.bind (run row5148Orientation.signs 2 0x72a57543)) = box5148_11_gram16_run40 := by decide +kernel

private theorem box5148_11_gram16_run : box5148_11_gram14_right.bind (run row5148Orientation.signs 42 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a483748382435142403143214230512042a840a35062a032a43187a3a062a632a132a031) = box5148_11_gram16_run40 :=
  run_from_eq row5148Orientation.signs 8 34 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a483748382435142403143214230512042a840a35062a032a43187a3a062a632a132a031 box5148_11_gram16_run0_eq (run_from_eq row5148Orientation.signs 8 26 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a483748382435142403143214230512042a840a3 box5148_11_gram16_run8_eq (run_from_eq row5148Orientation.signs 8 18 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a4837483 box5148_11_gram16_run16_eq (run_from_eq row5148Orientation.signs 8 10 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342 box5148_11_gram16_run24_eq (run_from_eq row5148Orientation.signs 8 2 0x72a57543a243724354a25342a432432174a05340 box5148_11_gram16_run32_eq (box5148_11_gram16_run40_eq)))))

def box5148_11_gram16 : Tree 12 := .close 42 0x72a57543a243724354a25342a432432174a05340423074a854a342a340a3a48353625342a432403165214321423042a8a483748382435142403143214230512042a840a35062a032a43187a3a062a632a132a031
private theorem box5148_11_gram16_checked : box5148_11_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram16_run (by decide +kernel)

def box5148_11_gram14 : Tree 12 := .split 22 0x403143214230321042a8826321304210321065a260324031432172302130421032102130321042a882632130 3 10 (-111845513304618) box5148_11_gram15 box5148_11_gram16
private theorem box5148_11_gram14_checked : box5148_11_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram14_run box5148_11_gram14_left_eq box5148_11_gram14_right_eq box5148_11_gram15_checked box5148_11_gram16_checked

def box5148_11_gram10 : Tree 12 := .split 1 0xa162 2 3 (85062988425743) box5148_11_gram11 box5148_11_gram14
private theorem box5148_11_gram10_checked : box5148_11_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_11_gram10_run box5148_11_gram10_left_eq box5148_11_gram10_right_eq box5148_11_gram11_checked box5148_11_gram14_checked

private def box5148_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram9_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_11_gram17_run0 : Option (Grid 12) := box5148_11_gram17_run0Rows.map Grid.ofRows
private theorem box5148_11_gram17_run0_eq : (box5148_11_gram9_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_11_gram17_run0 := by decide +kernel

private theorem box5148_11_gram17_run : box5148_11_gram9_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_11_gram17_run0 :=
  box5148_11_gram17_run0_eq

private def box5148_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram17_run0 0 0 2 3 (85062988425743) false).map Grid.toRows)
private def box5148_11_gram17_left : Option (Grid 12) := box5148_11_gram17_leftRows.map Grid.ofRows
private theorem box5148_11_gram17_left_eq : splitChild? row5148Orientation.signs box5148_11_gram17_run0 0 0 2 3 (85062988425743) false = box5148_11_gram17_left := by decide +kernel

private def box5148_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram17_run0 0 0 2 3 (85062988425743) true).map Grid.toRows)
private def box5148_11_gram17_right : Option (Grid 12) := box5148_11_gram17_rightRows.map Grid.ofRows
private theorem box5148_11_gram17_right_eq : splitChild? row5148Orientation.signs box5148_11_gram17_run0 0 0 2 3 (85062988425743) true = box5148_11_gram17_right := by decide +kernel

private def box5148_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram17_left.bind (run row5148Orientation.signs 8 0x80626032326161302130826360323261213032616130213060323261))).map Grid.toRows)
private def box5148_11_gram18_run0 : Option (Grid 12) := box5148_11_gram18_run0Rows.map Grid.ofRows
private theorem box5148_11_gram18_run0_eq : (box5148_11_gram17_left.bind (run row5148Orientation.signs 8 0x80626032326161302130826360323261213032616130213060323261)) = box5148_11_gram18_run0 := by decide +kernel

private def box5148_11_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram18_run0.bind (run row5148Orientation.signs 6 0x806260323261613021308263))).map Grid.toRows)
private def box5148_11_gram18_run8 : Option (Grid 12) := box5148_11_gram18_run8Rows.map Grid.ofRows
private theorem box5148_11_gram18_run8_eq : (box5148_11_gram18_run0.bind (run row5148Orientation.signs 6 0x806260323261613021308263)) = box5148_11_gram18_run8 := by decide +kernel

private theorem box5148_11_gram18_run : box5148_11_gram17_left.bind (run row5148Orientation.signs 14 0x80626032326161302130826360323261213032616130213060323261) = box5148_11_gram18_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x80626032326161302130826360323261213032616130213060323261 box5148_11_gram18_run0_eq (box5148_11_gram18_run8_eq)

private def box5148_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram18_run8 0 0 3 10 (-111845513304618) false).map Grid.toRows)
private def box5148_11_gram18_left : Option (Grid 12) := box5148_11_gram18_leftRows.map Grid.ofRows
private theorem box5148_11_gram18_left_eq : splitChild? row5148Orientation.signs box5148_11_gram18_run8 0 0 3 10 (-111845513304618) false = box5148_11_gram18_left := by decide +kernel

private def box5148_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram18_run8 0 0 3 10 (-111845513304618) true).map Grid.toRows)
private def box5148_11_gram18_right : Option (Grid 12) := box5148_11_gram18_rightRows.map Grid.ofRows
private theorem box5148_11_gram18_right_eq : splitChild? row5148Orientation.signs box5148_11_gram18_run8 0 0 3 10 (-111845513304618) true = box5148_11_gram18_right := by decide +kernel

private def box5148_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram18_left.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a265a2536280625062432142a8a38787a3a683826383a7a38787a3a48365a2a632))).map Grid.toRows)
private def box5148_11_gram19_run0 : Option (Grid 12) := box5148_11_gram19_run0Rows.map Grid.ofRows
private theorem box5148_11_gram19_run0_eq : (box5148_11_gram18_left.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a265a2536280625062432142a8a38787a3a683826383a7a38787a3a48365a2a632)) = box5148_11_gram19_run0 := by decide +kernel

private def box5148_11_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram19_run0.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a265a2536280625062432142a8a38787a3))).map Grid.toRows)
private def box5148_11_gram19_run8 : Option (Grid 12) := box5148_11_gram19_run8Rows.map Grid.ofRows
private theorem box5148_11_gram19_run8_eq : (box5148_11_gram19_run0.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a265a2536280625062432142a8a38787a3)) = box5148_11_gram19_run8 := by decide +kernel

private def box5148_11_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram19_run8.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a2))).map Grid.toRows)
private def box5148_11_gram19_run16 : Option (Grid 12) := box5148_11_gram19_run16Rows.map Grid.ofRows
private theorem box5148_11_gram19_run16_eq : (box5148_11_gram19_run8.bind (run row5148Orientation.signs 8 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a2)) = box5148_11_gram19_run16 := by decide +kernel

private def box5148_11_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram19_run16.bind (run row5148Orientation.signs 8 0x853283503250853053a853a77583508380435062853240314321))).map Grid.toRows)
private def box5148_11_gram19_run24 : Option (Grid 12) := box5148_11_gram19_run24Rows.map Grid.ofRows
private theorem box5148_11_gram19_run24_eq : (box5148_11_gram19_run16.bind (run row5148Orientation.signs 8 0x853283503250853053a853a77583508380435062853240314321)) = box5148_11_gram19_run24 := by decide +kernel

private def box5148_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram19_run24.bind (run row5148Orientation.signs 5 0x853283503250853053a8))).map Grid.toRows)
private def box5148_11_gram19_run32 : Option (Grid 12) := box5148_11_gram19_run32Rows.map Grid.ofRows
private theorem box5148_11_gram19_run32_eq : (box5148_11_gram19_run24.bind (run row5148Orientation.signs 5 0x853283503250853053a8)) = box5148_11_gram19_run32 := by decide +kernel

private theorem box5148_11_gram19_run : box5148_11_gram18_left.bind (run row5148Orientation.signs 37 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a265a2536280625062432142a8a38787a3a683826383a7a38787a3a48365a2a632) = box5148_11_gram19_run32 :=
  run_from_eq row5148Orientation.signs 8 29 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a265a2536280625062432142a8a38787a3a683826383a7a38787a3a48365a2a632 box5148_11_gram19_run0_eq (run_from_eq row5148Orientation.signs 8 21 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a265a2536280625062432142a8a38787a3 box5148_11_gram19_run8_eq (run_from_eq row5148Orientation.signs 8 13 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a2 box5148_11_gram19_run16_eq (run_from_eq row5148Orientation.signs 8 5 0x853283503250853053a853a77583508380435062853240314321 box5148_11_gram19_run24_eq (box5148_11_gram19_run32_eq))))

def box5148_11_gram19 : Tree 12 := .close 37 0x853283503250853053a853a7758350838043506285324031432153a7a38787a3428343217580428385a265a2536280625062432142a8a38787a3a683826383a7a38787a3a48365a2a632
private theorem box5148_11_gram19_checked : box5148_11_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram19_run (by decide +kernel)

private def box5148_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram18_right.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_11_gram20_run0 : Option (Grid 12) := box5148_11_gram20_run0Rows.map Grid.ofRows
private theorem box5148_11_gram20_run0_eq : (box5148_11_gram18_right.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_11_gram20_run0 := by decide +kernel

private theorem box5148_11_gram20_run : box5148_11_gram18_right.bind (run row5148Orientation.signs 1 0x87a3) = box5148_11_gram20_run0 :=
  box5148_11_gram20_run0_eq

private def box5148_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram20_run0 0 0 2 10 (185380471069630) false).map Grid.toRows)
private def box5148_11_gram20_left : Option (Grid 12) := box5148_11_gram20_leftRows.map Grid.ofRows
private theorem box5148_11_gram20_left_eq : splitChild? row5148Orientation.signs box5148_11_gram20_run0 0 0 2 10 (185380471069630) false = box5148_11_gram20_left := by decide +kernel

private def box5148_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram20_run0 0 0 2 10 (185380471069630) true).map Grid.toRows)
private def box5148_11_gram20_right : Option (Grid 12) := box5148_11_gram20_rightRows.map Grid.ofRows
private theorem box5148_11_gram20_right_eq : splitChild? row5148Orientation.signs box5148_11_gram20_run0 0 0 2 10 (185380471069630) true = box5148_11_gram20_right := by decide +kernel

private def box5148_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram20_left.bind (run row5148Orientation.signs 8 0x32a553a253a775805362506285a265a2a632))).map Grid.toRows)
private def box5148_11_gram21_run0 : Option (Grid 12) := box5148_11_gram21_run0Rows.map Grid.ofRows
private theorem box5148_11_gram21_run0_eq : (box5148_11_gram20_left.bind (run row5148Orientation.signs 8 0x32a553a253a775805362506285a265a2a632)) = box5148_11_gram21_run0 := by decide +kernel

private def box5148_11_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram21_run0.bind (run row5148Orientation.signs 1 0x32a5))).map Grid.toRows)
private def box5148_11_gram21_run8 : Option (Grid 12) := box5148_11_gram21_run8Rows.map Grid.ofRows
private theorem box5148_11_gram21_run8_eq : (box5148_11_gram21_run0.bind (run row5148Orientation.signs 1 0x32a5)) = box5148_11_gram21_run8 := by decide +kernel

private theorem box5148_11_gram21_run : box5148_11_gram20_left.bind (run row5148Orientation.signs 9 0x32a553a253a775805362506285a265a2a632) = box5148_11_gram21_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x32a553a253a775805362506285a265a2a632 box5148_11_gram21_run0_eq (box5148_11_gram21_run8_eq)

def box5148_11_gram21 : Tree 12 := .close 9 0x32a553a253a775805362506285a265a2a632
private theorem box5148_11_gram21_checked : box5148_11_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram21_run (by decide +kernel)

private def box5148_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram20_right.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350835362806250628532653253a77583825385a2825353a775805362506285a265a2a652a632))).map Grid.toRows)
private def box5148_11_gram22_run0 : Option (Grid 12) := box5148_11_gram22_run0Rows.map Grid.ofRows
private theorem box5148_11_gram22_run0_eq : (box5148_11_gram20_right.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350835362806250628532653253a77583825385a2825353a775805362506285a265a2a652a632)) = box5148_11_gram22_run0 := by decide +kernel

private def box5148_11_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram22_run0.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350835362806250628532653253a77583825385a28253))).map Grid.toRows)
private def box5148_11_gram22_run8 : Option (Grid 12) := box5148_11_gram22_run8Rows.map Grid.ofRows
private theorem box5148_11_gram22_run8_eq : (box5148_11_gram22_run0.bind (run row5148Orientation.signs 8 0x6152513265305320512053a7758350835362806250628532653253a77583825385a28253)) = box5148_11_gram22_run8 := by decide +kernel

private def box5148_11_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram22_run8.bind (run row5148Orientation.signs 8 0x6152513265305320512053a77583508353628062))).map Grid.toRows)
private def box5148_11_gram22_run16 : Option (Grid 12) := box5148_11_gram22_run16Rows.map Grid.ofRows
private theorem box5148_11_gram22_run16_eq : (box5148_11_gram22_run8.bind (run row5148Orientation.signs 8 0x6152513265305320512053a77583508353628062)) = box5148_11_gram22_run16 := by decide +kernel

private def box5148_11_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram22_run16.bind (run row5148Orientation.signs 2 0x61525132))).map Grid.toRows)
private def box5148_11_gram22_run24 : Option (Grid 12) := box5148_11_gram22_run24Rows.map Grid.ofRows
private theorem box5148_11_gram22_run24_eq : (box5148_11_gram22_run16.bind (run row5148Orientation.signs 2 0x61525132)) = box5148_11_gram22_run24 := by decide +kernel

private theorem box5148_11_gram22_run : box5148_11_gram20_right.bind (run row5148Orientation.signs 26 0x6152513265305320512053a7758350835362806250628532653253a77583825385a2825353a775805362506285a265a2a652a632) = box5148_11_gram22_run24 :=
  run_from_eq row5148Orientation.signs 8 18 0x6152513265305320512053a7758350835362806250628532653253a77583825385a2825353a775805362506285a265a2a652a632 box5148_11_gram22_run0_eq (run_from_eq row5148Orientation.signs 8 10 0x6152513265305320512053a7758350835362806250628532653253a77583825385a28253 box5148_11_gram22_run8_eq (run_from_eq row5148Orientation.signs 8 2 0x6152513265305320512053a77583508353628062 box5148_11_gram22_run16_eq (box5148_11_gram22_run24_eq)))

def box5148_11_gram22 : Tree 12 := .close 26 0x6152513265305320512053a7758350835362806250628532653253a77583825385a2825353a775805362506285a265a2a652a632
private theorem box5148_11_gram22_checked : box5148_11_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram22_run (by decide +kernel)

def box5148_11_gram20 : Tree 12 := .split 1 0x87a3 2 10 (185380471069630) box5148_11_gram21 box5148_11_gram22
private theorem box5148_11_gram20_checked : box5148_11_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram20_run box5148_11_gram20_left_eq box5148_11_gram20_right_eq box5148_11_gram21_checked box5148_11_gram22_checked

def box5148_11_gram18 : Tree 12 := .split 14 0x80626032326161302130826360323261213032616130213060323261 3 10 (-111845513304618) box5148_11_gram19 box5148_11_gram20
private theorem box5148_11_gram18_checked : box5148_11_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box5148_11_gram18_run box5148_11_gram18_left_eq box5148_11_gram18_right_eq box5148_11_gram19_checked box5148_11_gram20_checked

private def box5148_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram17_right.bind (run row5148Orientation.signs 8 0x43816032321082638162613221303210826321303210213032102130))).map Grid.toRows)
private def box5148_11_gram23_run0 : Option (Grid 12) := box5148_11_gram23_run0Rows.map Grid.ofRows
private theorem box5148_11_gram23_run0_eq : (box5148_11_gram17_right.bind (run row5148Orientation.signs 8 0x43816032321082638162613221303210826321303210213032102130)) = box5148_11_gram23_run0 := by decide +kernel

private def box5148_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram23_run0.bind (run row5148Orientation.signs 6 0x438160323210826381626132))).map Grid.toRows)
private def box5148_11_gram23_run8 : Option (Grid 12) := box5148_11_gram23_run8Rows.map Grid.ofRows
private theorem box5148_11_gram23_run8_eq : (box5148_11_gram23_run0.bind (run row5148Orientation.signs 6 0x438160323210826381626132)) = box5148_11_gram23_run8 := by decide +kernel

private theorem box5148_11_gram23_run : box5148_11_gram17_right.bind (run row5148Orientation.signs 14 0x43816032321082638162613221303210826321303210213032102130) = box5148_11_gram23_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x43816032321082638162613221303210826321303210213032102130 box5148_11_gram23_run0_eq (box5148_11_gram23_run8_eq)

private def box5148_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram23_run8 0 0 3 10 (-111845513304618) false).map Grid.toRows)
private def box5148_11_gram23_left : Option (Grid 12) := box5148_11_gram23_leftRows.map Grid.ofRows
private theorem box5148_11_gram23_left_eq : splitChild? row5148Orientation.signs box5148_11_gram23_run8 0 0 3 10 (-111845513304618) false = box5148_11_gram23_left := by decide +kernel

private def box5148_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram23_run8 0 0 3 10 (-111845513304618) true).map Grid.toRows)
private def box5148_11_gram23_right : Option (Grid 12) := box5148_11_gram23_rightRows.map Grid.ofRows
private theorem box5148_11_gram23_right_eq : splitChild? row5148Orientation.signs box5148_11_gram23_run8 0 0 3 10 (-111845513304618) true = box5148_11_gram23_right := by decide +kernel

private def box5148_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram23_left.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8a38787a382638062506240314321421042a883a7a38787a382a3a48365a2a632))).map Grid.toRows)
private def box5148_11_gram24_run0 : Option (Grid 12) := box5148_11_gram24_run0Rows.map Grid.ofRows
private theorem box5148_11_gram24_run0_eq : (box5148_11_gram23_left.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8a38787a382638062506240314321421042a883a7a38787a382a3a48365a2a632)) = box5148_11_gram24_run0 := by decide +kernel

private def box5148_11_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram24_run0.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8a38787a3826380625062403143214210))).map Grid.toRows)
private def box5148_11_gram24_run8 : Option (Grid 12) := box5148_11_gram24_run8Rows.map Grid.ofRows
private theorem box5148_11_gram24_run8_eq : (box5148_11_gram24_run0.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8a38787a3826380625062403143214210)) = box5148_11_gram24_run8 := by decide +kernel

private def box5148_11_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram24_run8.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8))).map Grid.toRows)
private def box5148_11_gram24_run16 : Option (Grid 12) := box5148_11_gram24_run16Rows.map Grid.ofRows
private theorem box5148_11_gram24_run16_eq : (box5148_11_gram24_run8.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8)) = box5148_11_gram24_run16 := by decide +kernel

private def box5148_11_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram24_run16.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a483))).map Grid.toRows)
private def box5148_11_gram24_run24 : Option (Grid 12) := box5148_11_gram24_run24Rows.map Grid.ofRows
private theorem box5148_11_gram24_run24_eq : (box5148_11_gram24_run16.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a483)) = box5148_11_gram24_run24 := by decide +kernel

private def box5148_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram24_run24.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031))).map Grid.toRows)
private def box5148_11_gram24_run32 : Option (Grid 12) := box5148_11_gram24_run32Rows.map Grid.ofRows
private theorem box5148_11_gram24_run32_eq : (box5148_11_gram24_run24.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031)) = box5148_11_gram24_run32 := by decide +kernel

private def box5148_11_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram24_run32.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a25362403165214321))).map Grid.toRows)
private def box5148_11_gram24_run40 : Option (Grid 12) := box5148_11_gram24_run40Rows.map Grid.ofRows
private theorem box5148_11_gram24_run40_eq : (box5148_11_gram24_run32.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a25362403165214321)) = box5148_11_gram24_run40 := by decide +kernel

private def box5148_11_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram24_run40.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a0837083))).map Grid.toRows)
private def box5148_11_gram24_run48 : Option (Grid 12) := box5148_11_gram24_run48Rows.map Grid.ofRows
private theorem box5148_11_gram24_run48_eq : (box5148_11_gram24_run40.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230532053a750a7a38775834283a0837083)) = box5148_11_gram24_run48 := by decide +kernel

private def box5148_11_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram24_run48.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230))).map Grid.toRows)
private def box5148_11_gram24_run56 : Option (Grid 12) := box5148_11_gram24_run56Rows.map Grid.ofRows
private theorem box5148_11_gram24_run56_eq : (box5148_11_gram24_run48.bind (run row5148Orientation.signs 8 0x80438062605250324031432182304230)) = box5148_11_gram24_run56 := by decide +kernel

private theorem box5148_11_gram24_run : box5148_11_gram23_left.bind (run row5148Orientation.signs 64 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8a38787a382638062506240314321421042a883a7a38787a382a3a48365a2a632) = box5148_11_gram24_run56 :=
  run_from_eq row5148Orientation.signs 8 56 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8a38787a382638062506240314321421042a883a7a38787a382a3a48365a2a632 box5148_11_gram24_run0_eq (run_from_eq row5148Orientation.signs 8 48 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8a38787a3826380625062403143214210 box5148_11_gram24_run8_eq (run_from_eq row5148Orientation.signs 8 40 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8 box5148_11_gram24_run16_eq (run_from_eq row5148Orientation.signs 8 32 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a483 box5148_11_gram24_run24_eq (run_from_eq row5148Orientation.signs 8 24 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031 box5148_11_gram24_run32_eq (run_from_eq row5148Orientation.signs 8 16 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a25362403165214321 box5148_11_gram24_run40_eq (run_from_eq row5148Orientation.signs 8 8 0x80438062605250324031432182304230532053a750a7a38775834283a0837083 box5148_11_gram24_run48_eq (box5148_11_gram24_run56_eq)))))))

def box5148_11_gram24 : Tree 12 := .close 64 0x80438062605250324031432182304230532053a750a7a38775834283a08370838243a043804385a2536240316521432182304230512053a7428380435142a031403143217580423042a8807487a3a4837483a18385a2803240314321423042a8a38787a382638062506240314321421042a883a7a38787a382a3a48365a2a632
private theorem box5148_11_gram24_checked : box5148_11_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram24_run (by decide +kernel)

private def box5148_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram23_right.bind (run row5148Orientation.signs 3 0x421087a34031))).map Grid.toRows)
private def box5148_11_gram25_run0 : Option (Grid 12) := box5148_11_gram25_run0Rows.map Grid.ofRows
private theorem box5148_11_gram25_run0_eq : (box5148_11_gram23_right.bind (run row5148Orientation.signs 3 0x421087a34031)) = box5148_11_gram25_run0 := by decide +kernel

private theorem box5148_11_gram25_run : box5148_11_gram23_right.bind (run row5148Orientation.signs 3 0x421087a34031) = box5148_11_gram25_run0 :=
  box5148_11_gram25_run0_eq

private def box5148_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram25_run0 0 0 2 10 (185380471069630) false).map Grid.toRows)
private def box5148_11_gram25_left : Option (Grid 12) := box5148_11_gram25_leftRows.map Grid.ofRows
private theorem box5148_11_gram25_left_eq : splitChild? row5148Orientation.signs box5148_11_gram25_run0 0 0 2 10 (185380471069630) false = box5148_11_gram25_left := by decide +kernel

private def box5148_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram25_run0 0 0 2 10 (185380471069630) true).map Grid.toRows)
private def box5148_11_gram25_right : Option (Grid 12) := box5148_11_gram25_rightRows.map Grid.ofRows
private theorem box5148_11_gram25_right_eq : splitChild? row5148Orientation.signs box5148_11_gram25_run0 0 0 2 10 (185380471069630) true = box5148_11_gram25_right := by decide +kernel

private def box5148_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram25_left.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a48382435062514240314321423042a8a48340314321423042a8a431403143214230a1324031432142a865a2a162))).map Grid.toRows)
private def box5148_11_gram26_run0 : Option (Grid 12) := box5148_11_gram26_run0Rows.map Grid.ofRows
private theorem box5148_11_gram26_run0_eq : (box5148_11_gram25_left.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a48382435062514240314321423042a8a48340314321423042a8a431403143214230a1324031432142a865a2a162)) = box5148_11_gram26_run0 := by decide +kernel

private def box5148_11_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram26_run0.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a48382435062514240314321423042a8a48340314321423042a8a4314031))).map Grid.toRows)
private def box5148_11_gram26_run8 : Option (Grid 12) := box5148_11_gram26_run8Rows.map Grid.ofRows
private theorem box5148_11_gram26_run8_eq : (box5148_11_gram26_run0.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a48382435062514240314321423042a8a48340314321423042a8a4314031)) = box5148_11_gram26_run8 := by decide +kernel

private def box5148_11_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram26_run8.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a483824350625142403143214230))).map Grid.toRows)
private def box5148_11_gram26_run16 : Option (Grid 12) := box5148_11_gram26_run16Rows.map Grid.ofRows
private theorem box5148_11_gram26_run16_eq : (box5148_11_gram26_run8.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a483824350625142403143214230)) = box5148_11_gram26_run16 := by decide +kernel

private def box5148_11_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram26_run16.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a281628062506240316521432142305120))).map Grid.toRows)
private def box5148_11_gram26_run24 : Option (Grid 12) := box5148_11_gram26_run24Rows.map Grid.ofRows
private theorem box5148_11_gram26_run24_eq : (box5148_11_gram26_run16.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a281628062506240316521432142305120)) = box5148_11_gram26_run24 := by decide +kernel

private def box5148_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram26_run24.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a2))).map Grid.toRows)
private def box5148_11_gram26_run32 : Option (Grid 12) := box5148_11_gram26_run32Rows.map Grid.ofRows
private theorem box5148_11_gram26_run32_eq : (box5148_11_gram26_run24.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a2)) = box5148_11_gram26_run32 := by decide +kernel

private def box5148_11_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram26_run32.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241))).map Grid.toRows)
private def box5148_11_gram26_run40 : Option (Grid 12) := box5148_11_gram26_run40Rows.map Grid.ofRows
private theorem box5148_11_gram26_run40_eq : (box5148_11_gram26_run32.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241)) = box5148_11_gram26_run40 := by decide +kernel

private def box5148_11_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram26_run40.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7))).map Grid.toRows)
private def box5148_11_gram26_run48 : Option (Grid 12) := box5148_11_gram26_run48Rows.map Grid.ofRows
private theorem box5148_11_gram26_run48_eq : (box5148_11_gram26_run40.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7)) = box5148_11_gram26_run48 := by decide +kernel

private def box5148_11_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram26_run48.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362))).map Grid.toRows)
private def box5148_11_gram26_run56 : Option (Grid 12) := box5148_11_gram26_run56Rows.map Grid.ofRows
private theorem box5148_11_gram26_run56_eq : (box5148_11_gram26_run48.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362)) = box5148_11_gram26_run56 := by decide +kernel

private def box5148_11_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram26_run56.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a5))).map Grid.toRows)
private def box5148_11_gram26_run64 : Option (Grid 12) := box5148_11_gram26_run64Rows.map Grid.ofRows
private theorem box5148_11_gram26_run64_eq : (box5148_11_gram26_run56.bind (run row5148Orientation.signs 8 0x72a575a372a3a2537243a3524321423074a842a853a772a5)) = box5148_11_gram26_run64 := by decide +kernel

private def box5148_11_gram26_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram26_run64.bind (run row5148Orientation.signs 4 0x72a575a372a3a253))).map Grid.toRows)
private def box5148_11_gram26_run72 : Option (Grid 12) := box5148_11_gram26_run72Rows.map Grid.ofRows
private theorem box5148_11_gram26_run72_eq : (box5148_11_gram26_run64.bind (run row5148Orientation.signs 4 0x72a575a372a3a253)) = box5148_11_gram26_run72 := by decide +kernel

private theorem box5148_11_gram26_run : box5148_11_gram25_left.bind (run row5148Orientation.signs 76 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a48382435062514240314321423042a8a48340314321423042a8a431403143214230a1324031432142a865a2a162) = box5148_11_gram26_run72 :=
  run_from_eq row5148Orientation.signs 8 68 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a48382435062514240314321423042a8a48340314321423042a8a431403143214230a1324031432142a865a2a162 box5148_11_gram26_run0_eq (run_from_eq row5148Orientation.signs 8 60 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a48382435062514240314321423042a8a48340314321423042a8a4314031 box5148_11_gram26_run8_eq (run_from_eq row5148Orientation.signs 8 52 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a483824350625142403143214230 box5148_11_gram26_run16_eq (run_from_eq row5148Orientation.signs 8 44 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a281628062506240316521432142305120 box5148_11_gram26_run24_eq (run_from_eq row5148Orientation.signs 8 36 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a2 box5148_11_gram26_run32_eq (run_from_eq row5148Orientation.signs 8 28 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241 box5148_11_gram26_run40_eq (run_from_eq row5148Orientation.signs 8 20 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7 box5148_11_gram26_run48_eq (run_from_eq row5148Orientation.signs 8 12 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362 box5148_11_gram26_run56_eq (run_from_eq row5148Orientation.signs 8 4 0x72a575a372a3a2537243a3524321423074a842a853a772a5 box5148_11_gram26_run64_eq (box5148_11_gram26_run72_eq)))))))))

def box5148_11_gram26 : Tree 12 := .close 76 0x72a575a372a3a2537243a3524321423074a842a853a772a57583a4837543824385a254a253a25362a4328241403165214321423042a853a7a48374838243814381625142a4328241403143217580423042838243814385a28162806250624031652143214230512042a8a48382435062514240314321423042a8a48340314321423042a8a431403143214230a1324031432142a865a2a162
private theorem box5148_11_gram26_checked : box5148_11_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram26_run (by decide +kernel)

private def box5148_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram25_right.bind (run row5148Orientation.signs 8 0x758085a28062506282a365a2a652a632))).map Grid.toRows)
private def box5148_11_gram27_run0 : Option (Grid 12) := box5148_11_gram27_run0Rows.map Grid.ofRows
private theorem box5148_11_gram27_run0_eq : (box5148_11_gram25_right.bind (run row5148Orientation.signs 8 0x758085a28062506282a365a2a652a632)) = box5148_11_gram27_run0 := by decide +kernel

private theorem box5148_11_gram27_run : box5148_11_gram25_right.bind (run row5148Orientation.signs 8 0x758085a28062506282a365a2a652a632) = box5148_11_gram27_run0 :=
  box5148_11_gram27_run0_eq

private def box5148_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram27_run0 0 0 3 10 (-98620056599000) false).map Grid.toRows)
private def box5148_11_gram27_left : Option (Grid 12) := box5148_11_gram27_leftRows.map Grid.ofRows
private theorem box5148_11_gram27_left_eq : splitChild? row5148Orientation.signs box5148_11_gram27_run0 0 0 3 10 (-98620056599000) false = box5148_11_gram27_left := by decide +kernel

private def box5148_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram27_run0 0 0 3 10 (-98620056599000) true).map Grid.toRows)
private def box5148_11_gram27_right : Option (Grid 12) := box5148_11_gram27_rightRows.map Grid.ofRows
private theorem box5148_11_gram27_right_eq : splitChild? row5148Orientation.signs box5148_11_gram27_run0 0 0 3 10 (-98620056599000) true = box5148_11_gram27_right := by decide +kernel

private def box5148_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram27_left.bind (run row5148Orientation.signs 8 0x532151305320512053a775a3506350626532532053a775835063536283a753a787a365a2a632))).map Grid.toRows)
private def box5148_11_gram28_run0 : Option (Grid 12) := box5148_11_gram28_run0Rows.map Grid.ofRows
private theorem box5148_11_gram28_run0_eq : (box5148_11_gram27_left.bind (run row5148Orientation.signs 8 0x532151305320512053a775a3506350626532532053a775835063536283a753a787a365a2a632)) = box5148_11_gram28_run0 := by decide +kernel

private def box5148_11_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram28_run0.bind (run row5148Orientation.signs 8 0x532151305320512053a775a3506350626532532053a7))).map Grid.toRows)
private def box5148_11_gram28_run8 : Option (Grid 12) := box5148_11_gram28_run8Rows.map Grid.ofRows
private theorem box5148_11_gram28_run8_eq : (box5148_11_gram28_run0.bind (run row5148Orientation.signs 8 0x532151305320512053a775a3506350626532532053a7)) = box5148_11_gram28_run8 := by decide +kernel

private def box5148_11_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram28_run8.bind (run row5148Orientation.signs 3 0x532151305320))).map Grid.toRows)
private def box5148_11_gram28_run16 : Option (Grid 12) := box5148_11_gram28_run16Rows.map Grid.ofRows
private theorem box5148_11_gram28_run16_eq : (box5148_11_gram28_run8.bind (run row5148Orientation.signs 3 0x532151305320)) = box5148_11_gram28_run16 := by decide +kernel

private theorem box5148_11_gram28_run : box5148_11_gram27_left.bind (run row5148Orientation.signs 19 0x532151305320512053a775a3506350626532532053a775835063536283a753a787a365a2a632) = box5148_11_gram28_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0x532151305320512053a775a3506350626532532053a775835063536283a753a787a365a2a632 box5148_11_gram28_run0_eq (run_from_eq row5148Orientation.signs 8 3 0x532151305320512053a775a3506350626532532053a7 box5148_11_gram28_run8_eq (box5148_11_gram28_run16_eq))

def box5148_11_gram28 : Tree 12 := .close 19 0x532151305320512053a775a3506350626532532053a775835063536283a753a787a365a2a632
private theorem box5148_11_gram28_checked : box5148_11_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram28_run (by decide +kernel)

private def box5148_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram27_right.bind (run row5148Orientation.signs 8 0x105350626532513250325320512053a775a37583506353625062653253a77583536253a787a3))).map Grid.toRows)
private def box5148_11_gram29_run0 : Option (Grid 12) := box5148_11_gram29_run0Rows.map Grid.ofRows
private theorem box5148_11_gram29_run0_eq : (box5148_11_gram27_right.bind (run row5148Orientation.signs 8 0x105350626532513250325320512053a775a37583506353625062653253a77583536253a787a3)) = box5148_11_gram29_run0 := by decide +kernel

private def box5148_11_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram29_run0.bind (run row5148Orientation.signs 8 0x105350626532513250325320512053a775a375835063))).map Grid.toRows)
private def box5148_11_gram29_run8 : Option (Grid 12) := box5148_11_gram29_run8Rows.map Grid.ofRows
private theorem box5148_11_gram29_run8_eq : (box5148_11_gram29_run0.bind (run row5148Orientation.signs 8 0x105350626532513250325320512053a775a375835063)) = box5148_11_gram29_run8 := by decide +kernel

private def box5148_11_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram29_run8.bind (run row5148Orientation.signs 3 0x105350626532))).map Grid.toRows)
private def box5148_11_gram29_run16 : Option (Grid 12) := box5148_11_gram29_run16Rows.map Grid.ofRows
private theorem box5148_11_gram29_run16_eq : (box5148_11_gram29_run8.bind (run row5148Orientation.signs 3 0x105350626532)) = box5148_11_gram29_run16 := by decide +kernel

private theorem box5148_11_gram29_run : box5148_11_gram27_right.bind (run row5148Orientation.signs 19 0x105350626532513250325320512053a775a37583506353625062653253a77583536253a787a3) = box5148_11_gram29_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0x105350626532513250325320512053a775a37583506353625062653253a77583536253a787a3 box5148_11_gram29_run0_eq (run_from_eq row5148Orientation.signs 8 3 0x105350626532513250325320512053a775a375835063 box5148_11_gram29_run8_eq (box5148_11_gram29_run16_eq))

def box5148_11_gram29 : Tree 12 := .close 19 0x105350626532513250325320512053a775a37583506353625062653253a77583536253a787a3
private theorem box5148_11_gram29_checked : box5148_11_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram29_run (by decide +kernel)

def box5148_11_gram27 : Tree 12 := .split 8 0x758085a28062506282a365a2a652a632 3 10 (-98620056599000) box5148_11_gram28 box5148_11_gram29
private theorem box5148_11_gram27_checked : box5148_11_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram27_run box5148_11_gram27_left_eq box5148_11_gram27_right_eq box5148_11_gram28_checked box5148_11_gram29_checked

def box5148_11_gram25 : Tree 12 := .split 3 0x421087a34031 2 10 (185380471069630) box5148_11_gram26 box5148_11_gram27
private theorem box5148_11_gram25_checked : box5148_11_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram25_run box5148_11_gram25_left_eq box5148_11_gram25_right_eq box5148_11_gram26_checked box5148_11_gram27_checked

def box5148_11_gram23 : Tree 12 := .split 14 0x43816032321082638162613221303210826321303210213032102130 3 10 (-111845513304618) box5148_11_gram24 box5148_11_gram25
private theorem box5148_11_gram23_checked : box5148_11_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram23_run box5148_11_gram23_left_eq box5148_11_gram23_right_eq box5148_11_gram24_checked box5148_11_gram25_checked

def box5148_11_gram17 : Tree 12 := .split 1 0xa652 2 3 (85062988425743) box5148_11_gram18 box5148_11_gram23
private theorem box5148_11_gram17_checked : box5148_11_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram17_run box5148_11_gram17_left_eq box5148_11_gram17_right_eq box5148_11_gram18_checked box5148_11_gram23_checked

def box5148_11_gram9 : Tree 12 := .split 5 0xa683a38787a3a387a483 2 10 (162539828117554) box5148_11_gram10 box5148_11_gram17
private theorem box5148_11_gram9_checked : box5148_11_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_11_gram9_run box5148_11_gram9_left_eq box5148_11_gram9_right_eq box5148_11_gram10_checked box5148_11_gram17_checked

private def box5148_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_11_gram30_run0 : Option (Grid 12) := box5148_11_gram30_run0Rows.map Grid.ofRows
private theorem box5148_11_gram30_run0_eq : (box5148_11_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_11_gram30_run0 := by decide +kernel

private theorem box5148_11_gram30_run : box5148_11_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_11_gram30_run0 :=
  box5148_11_gram30_run0_eq

private def box5148_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram30_run0 0 0 2 10 (162539828117554) false).map Grid.toRows)
private def box5148_11_gram30_left : Option (Grid 12) := box5148_11_gram30_leftRows.map Grid.ofRows
private theorem box5148_11_gram30_left_eq : splitChild? row5148Orientation.signs box5148_11_gram30_run0 0 0 2 10 (162539828117554) false = box5148_11_gram30_left := by decide +kernel

private def box5148_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram30_run0 0 0 2 10 (162539828117554) true).map Grid.toRows)
private def box5148_11_gram30_right : Option (Grid 12) := box5148_11_gram30_rightRows.map Grid.ofRows
private theorem box5148_11_gram30_right_eq : splitChild? row5148Orientation.signs box5148_11_gram30_run0 0 0 2 10 (162539828117554) true = box5148_11_gram30_right := by decide +kernel

private def box5148_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram30_left.bind (run row5148Orientation.signs 2 0x71a3a162))).map Grid.toRows)
private def box5148_11_gram31_run0 : Option (Grid 12) := box5148_11_gram31_run0Rows.map Grid.ofRows
private theorem box5148_11_gram31_run0_eq : (box5148_11_gram30_left.bind (run row5148Orientation.signs 2 0x71a3a162)) = box5148_11_gram31_run0 := by decide +kernel

private theorem box5148_11_gram31_run : box5148_11_gram30_left.bind (run row5148Orientation.signs 2 0x71a3a162) = box5148_11_gram31_run0 :=
  box5148_11_gram31_run0_eq

private def box5148_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram31_run0 0 0 2 3 (85062988425743) false).map Grid.toRows)
private def box5148_11_gram31_left : Option (Grid 12) := box5148_11_gram31_leftRows.map Grid.ofRows
private theorem box5148_11_gram31_left_eq : splitChild? row5148Orientation.signs box5148_11_gram31_run0 0 0 2 3 (85062988425743) false = box5148_11_gram31_left := by decide +kernel

private def box5148_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram31_run0 0 0 2 3 (85062988425743) true).map Grid.toRows)
private def box5148_11_gram31_right : Option (Grid 12) := box5148_11_gram31_rightRows.map Grid.ofRows
private theorem box5148_11_gram31_right_eq : splitChild? row5148Orientation.signs box5148_11_gram31_run0 0 0 2 3 (85062988425743) true = box5148_11_gram31_right := by decide +kernel

private def box5148_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram31_left.bind (run row5148Orientation.signs 8 0xba61a620a0b7b063a062ba32b132a13260323261b1732163a6b2b362ba32))).map Grid.toRows)
private def box5148_11_gram32_run0 : Option (Grid 12) := box5148_11_gram32_run0Rows.map Grid.ofRows
private theorem box5148_11_gram32_run0_eq : (box5148_11_gram31_left.bind (run row5148Orientation.signs 8 0xba61a620a0b7b063a062ba32b132a13260323261b1732163a6b2b362ba32)) = box5148_11_gram32_run0 := by decide +kernel

private def box5148_11_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram32_run0.bind (run row5148Orientation.signs 7 0xba61a620a0b7b063a062ba32b132))).map Grid.toRows)
private def box5148_11_gram32_run8 : Option (Grid 12) := box5148_11_gram32_run8Rows.map Grid.ofRows
private theorem box5148_11_gram32_run8_eq : (box5148_11_gram32_run0.bind (run row5148Orientation.signs 7 0xba61a620a0b7b063a062ba32b132)) = box5148_11_gram32_run8 := by decide +kernel

private theorem box5148_11_gram32_run : box5148_11_gram31_left.bind (run row5148Orientation.signs 15 0xba61a620a0b7b063a062ba32b132a13260323261b1732163a6b2b362ba32) = box5148_11_gram32_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0xba61a620a0b7b063a062ba32b132a13260323261b1732163a6b2b362ba32 box5148_11_gram32_run0_eq (box5148_11_gram32_run8_eq)

def box5148_11_gram32 : Tree 12 := .close 15 0xba61a620a0b7b063a062ba32b132a13260323261b1732163a6b2b362ba32
private theorem box5148_11_gram32_checked : box5148_11_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram32_run (by decide +kernel)

private def box5148_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram31_right.bind (run row5148Orientation.signs 8 0x43a2a342a4324230321042a8a483a43240314321423021304210321042a8a43140314321421042a88263a132a43121303210a1322130))).map Grid.toRows)
private def box5148_11_gram33_run0 : Option (Grid 12) := box5148_11_gram33_run0Rows.map Grid.ofRows
private theorem box5148_11_gram33_run0_eq : (box5148_11_gram31_right.bind (run row5148Orientation.signs 8 0x43a2a342a4324230321042a8a483a43240314321423021304210321042a8a43140314321421042a88263a132a43121303210a1322130)) = box5148_11_gram33_run0 := by decide +kernel

private def box5148_11_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram33_run0.bind (run row5148Orientation.signs 8 0x43a2a342a4324230321042a8a483a43240314321423021304210321042a8a431403143214210))).map Grid.toRows)
private def box5148_11_gram33_run8 : Option (Grid 12) := box5148_11_gram33_run8Rows.map Grid.ofRows
private theorem box5148_11_gram33_run8_eq : (box5148_11_gram33_run0.bind (run row5148Orientation.signs 8 0x43a2a342a4324230321042a8a483a43240314321423021304210321042a8a431403143214210)) = box5148_11_gram33_run8 := by decide +kernel

private def box5148_11_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram33_run8.bind (run row5148Orientation.signs 8 0x43a2a342a4324230321042a8a483a432403143214230))).map Grid.toRows)
private def box5148_11_gram33_run16 : Option (Grid 12) := box5148_11_gram33_run16Rows.map Grid.ofRows
private theorem box5148_11_gram33_run16_eq : (box5148_11_gram33_run8.bind (run row5148Orientation.signs 8 0x43a2a342a4324230321042a8a483a432403143214230)) = box5148_11_gram33_run16 := by decide +kernel

private def box5148_11_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram33_run16.bind (run row5148Orientation.signs 3 0x43a2a342a432))).map Grid.toRows)
private def box5148_11_gram33_run24 : Option (Grid 12) := box5148_11_gram33_run24Rows.map Grid.ofRows
private theorem box5148_11_gram33_run24_eq : (box5148_11_gram33_run16.bind (run row5148Orientation.signs 3 0x43a2a342a432)) = box5148_11_gram33_run24 := by decide +kernel

private theorem box5148_11_gram33_run : box5148_11_gram31_right.bind (run row5148Orientation.signs 27 0x43a2a342a4324230321042a8a483a43240314321423021304210321042a8a43140314321421042a88263a132a43121303210a1322130) = box5148_11_gram33_run24 :=
  run_from_eq row5148Orientation.signs 8 19 0x43a2a342a4324230321042a8a483a43240314321423021304210321042a8a43140314321421042a88263a132a43121303210a1322130 box5148_11_gram33_run0_eq (run_from_eq row5148Orientation.signs 8 11 0x43a2a342a4324230321042a8a483a43240314321423021304210321042a8a431403143214210 box5148_11_gram33_run8_eq (run_from_eq row5148Orientation.signs 8 3 0x43a2a342a4324230321042a8a483a432403143214230 box5148_11_gram33_run16_eq (box5148_11_gram33_run24_eq)))

def box5148_11_gram33 : Tree 12 := .close 27 0x43a2a342a4324230321042a8a483a43240314321423021304210321042a8a43140314321421042a88263a132a43121303210a1322130
private theorem box5148_11_gram33_checked : box5148_11_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram33_run (by decide +kernel)

def box5148_11_gram31 : Tree 12 := .split 2 0x71a3a162 2 3 (85062988425743) box5148_11_gram32 box5148_11_gram33
private theorem box5148_11_gram31_checked : box5148_11_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box5148_11_gram31_run box5148_11_gram31_left_eq box5148_11_gram31_right_eq box5148_11_gram32_checked box5148_11_gram33_checked

private theorem box5148_11_gram34_run : box5148_11_gram30_right.bind (run row5148Orientation.signs 0 0x0) = box5148_11_gram30_right :=
  run_from_zero row5148Orientation.signs 0 box5148_11_gram30_right

private def box5148_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram30_right 0 0 2 3 (85062988425743) false).map Grid.toRows)
private def box5148_11_gram34_left : Option (Grid 12) := box5148_11_gram34_leftRows.map Grid.ofRows
private theorem box5148_11_gram34_left_eq : splitChild? row5148Orientation.signs box5148_11_gram30_right 0 0 2 3 (85062988425743) false = box5148_11_gram34_left := by decide +kernel

private def box5148_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram30_right 0 0 2 3 (85062988425743) true).map Grid.toRows)
private def box5148_11_gram34_right : Option (Grid 12) := box5148_11_gram34_rightRows.map Grid.ofRows
private theorem box5148_11_gram34_right_eq : splitChild? row5148Orientation.signs box5148_11_gram30_right 0 0 2 3 (85062988425743) true = box5148_11_gram34_right := by decide +kernel

private def box5148_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram34_left.bind (run row5148Orientation.signs 5 0xb3628062603232618263))).map Grid.toRows)
private def box5148_11_gram35_run0 : Option (Grid 12) := box5148_11_gram35_run0Rows.map Grid.ofRows
private theorem box5148_11_gram35_run0_eq : (box5148_11_gram34_left.bind (run row5148Orientation.signs 5 0xb3628062603232618263)) = box5148_11_gram35_run0 := by decide +kernel

private theorem box5148_11_gram35_run : box5148_11_gram34_left.bind (run row5148Orientation.signs 5 0xb3628062603232618263) = box5148_11_gram35_run0 :=
  box5148_11_gram35_run0_eq

private def box5148_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram35_run0 0 0 3 10 (-55445285149240) false).map Grid.toRows)
private def box5148_11_gram35_left : Option (Grid 12) := box5148_11_gram35_leftRows.map Grid.ofRows
private theorem box5148_11_gram35_left_eq : splitChild? row5148Orientation.signs box5148_11_gram35_run0 0 0 3 10 (-55445285149240) false = box5148_11_gram35_left := by decide +kernel

private def box5148_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram35_run0 0 0 3 10 (-55445285149240) true).map Grid.toRows)
private def box5148_11_gram35_right : Option (Grid 12) := box5148_11_gram35_rightRows.map Grid.ofRows
private theorem box5148_11_gram35_right_eq : splitChild? row5148Orientation.signs box5148_11_gram35_run0 0 0 3 10 (-55445285149240) true = box5148_11_gram35_right := by decide +kernel

private def box5148_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram35_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_11_gram36_run0 : Option (Grid 12) := box5148_11_gram36_run0Rows.map Grid.ofRows
private theorem box5148_11_gram36_run0_eq : (box5148_11_gram35_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_11_gram36_run0 := by decide +kernel

private theorem box5148_11_gram36_run : box5148_11_gram35_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_11_gram36_run0 :=
  box5148_11_gram36_run0_eq

private def box5148_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram36_run0 0 0 2 10 (185380471069630) false).map Grid.toRows)
private def box5148_11_gram36_left : Option (Grid 12) := box5148_11_gram36_leftRows.map Grid.ofRows
private theorem box5148_11_gram36_left_eq : splitChild? row5148Orientation.signs box5148_11_gram36_run0 0 0 2 10 (185380471069630) false = box5148_11_gram36_left := by decide +kernel

private def box5148_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram36_run0 0 0 2 10 (185380471069630) true).map Grid.toRows)
private def box5148_11_gram36_right : Option (Grid 12) := box5148_11_gram36_rightRows.map Grid.ofRows
private theorem box5148_11_gram36_right_eq : splitChild? row5148Orientation.signs box5148_11_gram36_run0 0 0 2 10 (185380471069630) true = box5148_11_gram36_right := by decide +kernel

private def box5148_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram36_left.bind (run row5148Orientation.signs 5 0xb0a8ba32b832b3a7ba32))).map Grid.toRows)
private def box5148_11_gram37_run0 : Option (Grid 12) := box5148_11_gram37_run0Rows.map Grid.ofRows
private theorem box5148_11_gram37_run0_eq : (box5148_11_gram36_left.bind (run row5148Orientation.signs 5 0xb0a8ba32b832b3a7ba32)) = box5148_11_gram37_run0 := by decide +kernel

private theorem box5148_11_gram37_run : box5148_11_gram36_left.bind (run row5148Orientation.signs 5 0xb0a8ba32b832b3a7ba32) = box5148_11_gram37_run0 :=
  box5148_11_gram37_run0_eq

def box5148_11_gram37 : Tree 12 := .close 5 0xb0a8ba32b832b3a7ba32
private theorem box5148_11_gram37_checked : box5148_11_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram37_run (by decide +kernel)

private def box5148_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram36_right.bind (run row5148Orientation.signs 8 0xa53253a7758085a353a25362506285a265a2a652))).map Grid.toRows)
private def box5148_11_gram38_run0 : Option (Grid 12) := box5148_11_gram38_run0Rows.map Grid.ofRows
private theorem box5148_11_gram38_run0_eq : (box5148_11_gram36_right.bind (run row5148Orientation.signs 8 0xa53253a7758085a353a25362506285a265a2a652)) = box5148_11_gram38_run0 := by decide +kernel

private def box5148_11_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram38_run0.bind (run row5148Orientation.signs 2 0xa53253a7))).map Grid.toRows)
private def box5148_11_gram38_run8 : Option (Grid 12) := box5148_11_gram38_run8Rows.map Grid.ofRows
private theorem box5148_11_gram38_run8_eq : (box5148_11_gram38_run0.bind (run row5148Orientation.signs 2 0xa53253a7)) = box5148_11_gram38_run8 := by decide +kernel

private theorem box5148_11_gram38_run : box5148_11_gram36_right.bind (run row5148Orientation.signs 10 0xa53253a7758085a353a25362506285a265a2a652) = box5148_11_gram38_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xa53253a7758085a353a25362506285a265a2a652 box5148_11_gram38_run0_eq (box5148_11_gram38_run8_eq)

def box5148_11_gram38 : Tree 12 := .close 10 0xa53253a7758085a353a25362506285a265a2a652
private theorem box5148_11_gram38_checked : box5148_11_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram38_run (by decide +kernel)

def box5148_11_gram36 : Tree 12 := .split 1 0x87a3 2 10 (185380471069630) box5148_11_gram37 box5148_11_gram38
private theorem box5148_11_gram36_checked : box5148_11_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box5148_11_gram36_run box5148_11_gram36_left_eq box5148_11_gram36_right_eq box5148_11_gram37_checked box5148_11_gram38_checked

private theorem box5148_11_gram39_run : box5148_11_gram35_right.bind (run row5148Orientation.signs 0 0x0) = box5148_11_gram35_right :=
  run_from_zero row5148Orientation.signs 0 box5148_11_gram35_right

private def box5148_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram35_right 0 0 2 10 (185380471069630) false).map Grid.toRows)
private def box5148_11_gram39_left : Option (Grid 12) := box5148_11_gram39_leftRows.map Grid.ofRows
private theorem box5148_11_gram39_left_eq : splitChild? row5148Orientation.signs box5148_11_gram35_right 0 0 2 10 (185380471069630) false = box5148_11_gram39_left := by decide +kernel

private def box5148_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram35_right 0 0 2 10 (185380471069630) true).map Grid.toRows)
private def box5148_11_gram39_right : Option (Grid 12) := box5148_11_gram39_rightRows.map Grid.ofRows
private theorem box5148_11_gram39_right_eq : splitChild? row5148Orientation.signs box5148_11_gram35_right 0 0 2 10 (185380471069630) true = box5148_11_gram39_right := by decide +kernel

private def box5148_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram39_left.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_11_gram40_run0 : Option (Grid 12) := box5148_11_gram40_run0Rows.map Grid.ofRows
private theorem box5148_11_gram40_run0_eq : (box5148_11_gram39_left.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_11_gram40_run0 := by decide +kernel

private theorem box5148_11_gram40_run : box5148_11_gram39_left.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_11_gram40_run0 :=
  box5148_11_gram40_run0_eq

def box5148_11_gram40 : Tree 12 := .close 2 0x328682a3
private theorem box5148_11_gram40_checked : box5148_11_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram40_run (by decide +kernel)

private def box5148_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram39_right.bind (run row5148Orientation.signs 8 0x20b5b5a3b2a3a3b2b5a2ba82b382538283625362ba32b832328682a385a2))).map Grid.toRows)
private def box5148_11_gram41_run0 : Option (Grid 12) := box5148_11_gram41_run0Rows.map Grid.ofRows
private theorem box5148_11_gram41_run0_eq : (box5148_11_gram39_right.bind (run row5148Orientation.signs 8 0x20b5b5a3b2a3a3b2b5a2ba82b382538283625362ba32b832328682a385a2)) = box5148_11_gram41_run0 := by decide +kernel

private def box5148_11_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram41_run0.bind (run row5148Orientation.signs 7 0x20b5b5a3b2a3a3b2b5a2ba82b382))).map Grid.toRows)
private def box5148_11_gram41_run8 : Option (Grid 12) := box5148_11_gram41_run8Rows.map Grid.ofRows
private theorem box5148_11_gram41_run8_eq : (box5148_11_gram41_run0.bind (run row5148Orientation.signs 7 0x20b5b5a3b2a3a3b2b5a2ba82b382)) = box5148_11_gram41_run8 := by decide +kernel

private theorem box5148_11_gram41_run : box5148_11_gram39_right.bind (run row5148Orientation.signs 15 0x20b5b5a3b2a3a3b2b5a2ba82b382538283625362ba32b832328682a385a2) = box5148_11_gram41_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0x20b5b5a3b2a3a3b2b5a2ba82b382538283625362ba32b832328682a385a2 box5148_11_gram41_run0_eq (box5148_11_gram41_run8_eq)

def box5148_11_gram41 : Tree 12 := .close 15 0x20b5b5a3b2a3a3b2b5a2ba82b382538283625362ba32b832328682a385a2
private theorem box5148_11_gram41_checked : box5148_11_gram41.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram41_run (by decide +kernel)

def box5148_11_gram39 : Tree 12 := .split 0 0x0 2 10 (185380471069630) box5148_11_gram40 box5148_11_gram41
private theorem box5148_11_gram39_checked : box5148_11_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram39_run box5148_11_gram39_left_eq box5148_11_gram39_right_eq box5148_11_gram40_checked box5148_11_gram41_checked

def box5148_11_gram35 : Tree 12 := .split 5 0xb3628062603232618263 3 10 (-55445285149240) box5148_11_gram36 box5148_11_gram39
private theorem box5148_11_gram35_checked : box5148_11_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box5148_11_gram35_run box5148_11_gram35_left_eq box5148_11_gram35_right_eq box5148_11_gram36_checked box5148_11_gram39_checked

private def box5148_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram34_right.bind (run row5148Orientation.signs 8 0x806243818263b362816260323210826321303210213032102130))).map Grid.toRows)
private def box5148_11_gram42_run0 : Option (Grid 12) := box5148_11_gram42_run0Rows.map Grid.ofRows
private theorem box5148_11_gram42_run0_eq : (box5148_11_gram34_right.bind (run row5148Orientation.signs 8 0x806243818263b362816260323210826321303210213032102130)) = box5148_11_gram42_run0 := by decide +kernel

private def box5148_11_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram42_run0.bind (run row5148Orientation.signs 5 0x806243818263b3628162))).map Grid.toRows)
private def box5148_11_gram42_run8 : Option (Grid 12) := box5148_11_gram42_run8Rows.map Grid.ofRows
private theorem box5148_11_gram42_run8_eq : (box5148_11_gram42_run0.bind (run row5148Orientation.signs 5 0x806243818263b3628162)) = box5148_11_gram42_run8 := by decide +kernel

private theorem box5148_11_gram42_run : box5148_11_gram34_right.bind (run row5148Orientation.signs 13 0x806243818263b362816260323210826321303210213032102130) = box5148_11_gram42_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x806243818263b362816260323210826321303210213032102130 box5148_11_gram42_run0_eq (box5148_11_gram42_run8_eq)

private def box5148_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram42_run8 0 0 3 10 (-55445285149240) false).map Grid.toRows)
private def box5148_11_gram42_left : Option (Grid 12) := box5148_11_gram42_leftRows.map Grid.ofRows
private theorem box5148_11_gram42_left_eq : splitChild? row5148Orientation.signs box5148_11_gram42_run8 0 0 3 10 (-55445285149240) false = box5148_11_gram42_left := by decide +kernel

private def box5148_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram42_run8 0 0 3 10 (-55445285149240) true).map Grid.toRows)
private def box5148_11_gram42_right : Option (Grid 12) := box5148_11_gram42_rightRows.map Grid.ofRows
private theorem box5148_11_gram42_right_eq : splitChild? row5148Orientation.signs box5148_11_gram42_run8 0 0 3 10 (-55445285149240) true = box5148_11_gram42_right := by decide +kernel

private def box5148_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram42_left.bind (run row5148Orientation.signs 3 0x87a372a3a183))).map Grid.toRows)
private def box5148_11_gram43_run0 : Option (Grid 12) := box5148_11_gram43_run0Rows.map Grid.ofRows
private theorem box5148_11_gram43_run0_eq : (box5148_11_gram42_left.bind (run row5148Orientation.signs 3 0x87a372a3a183)) = box5148_11_gram43_run0 := by decide +kernel

private theorem box5148_11_gram43_run : box5148_11_gram42_left.bind (run row5148Orientation.signs 3 0x87a372a3a183) = box5148_11_gram43_run0 :=
  box5148_11_gram43_run0_eq

private def box5148_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram43_run0 0 0 2 10 (185380471069630) false).map Grid.toRows)
private def box5148_11_gram43_left : Option (Grid 12) := box5148_11_gram43_leftRows.map Grid.ofRows
private theorem box5148_11_gram43_left_eq : splitChild? row5148Orientation.signs box5148_11_gram43_run0 0 0 2 10 (185380471069630) false = box5148_11_gram43_left := by decide +kernel

private def box5148_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram43_run0 0 0 2 10 (185380471069630) true).map Grid.toRows)
private def box5148_11_gram43_right : Option (Grid 12) := box5148_11_gram43_rightRows.map Grid.ofRows
private theorem box5148_11_gram43_right_eq : splitChild? row5148Orientation.signs box5148_11_gram43_run0 0 0 2 10 (185380471069630) true = box5148_11_gram43_right := by decide +kernel

private def box5148_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram43_left.bind (run row5148Orientation.signs 8 0x72a575a372a3758353a2a35253a77231758085a371a353a253625062a13285a265a2a162a632))).map Grid.toRows)
private def box5148_11_gram44_run0 : Option (Grid 12) := box5148_11_gram44_run0Rows.map Grid.ofRows
private theorem box5148_11_gram44_run0_eq : (box5148_11_gram43_left.bind (run row5148Orientation.signs 8 0x72a575a372a3758353a2a35253a77231758085a371a353a253625062a13285a265a2a162a632)) = box5148_11_gram44_run0 := by decide +kernel

private def box5148_11_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram44_run0.bind (run row5148Orientation.signs 8 0x72a575a372a3758353a2a35253a77231758085a371a3))).map Grid.toRows)
private def box5148_11_gram44_run8 : Option (Grid 12) := box5148_11_gram44_run8Rows.map Grid.ofRows
private theorem box5148_11_gram44_run8_eq : (box5148_11_gram44_run0.bind (run row5148Orientation.signs 8 0x72a575a372a3758353a2a35253a77231758085a371a3)) = box5148_11_gram44_run8 := by decide +kernel

private def box5148_11_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram44_run8.bind (run row5148Orientation.signs 3 0x72a575a372a3))).map Grid.toRows)
private def box5148_11_gram44_run16 : Option (Grid 12) := box5148_11_gram44_run16Rows.map Grid.ofRows
private theorem box5148_11_gram44_run16_eq : (box5148_11_gram44_run8.bind (run row5148Orientation.signs 3 0x72a575a372a3)) = box5148_11_gram44_run16 := by decide +kernel

private theorem box5148_11_gram44_run : box5148_11_gram43_left.bind (run row5148Orientation.signs 19 0x72a575a372a3758353a2a35253a77231758085a371a353a253625062a13285a265a2a162a632) = box5148_11_gram44_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0x72a575a372a3758353a2a35253a77231758085a371a353a253625062a13285a265a2a162a632 box5148_11_gram44_run0_eq (run_from_eq row5148Orientation.signs 8 3 0x72a575a372a3758353a2a35253a77231758085a371a3 box5148_11_gram44_run8_eq (box5148_11_gram44_run16_eq))

def box5148_11_gram44 : Tree 12 := .close 19 0x72a575a372a3758353a2a35253a77231758085a371a353a253625062a13285a265a2a162a632
private theorem box5148_11_gram44_checked : box5148_11_gram44.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram44_run (by decide +kernel)

private def box5148_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram43_right.bind (run row5148Orientation.signs 4 0x536285a265a2a652))).map Grid.toRows)
private def box5148_11_gram45_run0 : Option (Grid 12) := box5148_11_gram45_run0Rows.map Grid.ofRows
private theorem box5148_11_gram45_run0_eq : (box5148_11_gram43_right.bind (run row5148Orientation.signs 4 0x536285a265a2a652)) = box5148_11_gram45_run0 := by decide +kernel

private theorem box5148_11_gram45_run : box5148_11_gram43_right.bind (run row5148Orientation.signs 4 0x536285a265a2a652) = box5148_11_gram45_run0 :=
  box5148_11_gram45_run0_eq

private def box5148_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram45_run0 0 0 3 10 (-70419942521311) false).map Grid.toRows)
private def box5148_11_gram45_left : Option (Grid 12) := box5148_11_gram45_leftRows.map Grid.ofRows
private theorem box5148_11_gram45_left_eq : splitChild? row5148Orientation.signs box5148_11_gram45_run0 0 0 3 10 (-70419942521311) false = box5148_11_gram45_left := by decide +kernel

private def box5148_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram45_run0 0 0 3 10 (-70419942521311) true).map Grid.toRows)
private def box5148_11_gram45_right : Option (Grid 12) := box5148_11_gram45_rightRows.map Grid.ofRows
private theorem box5148_11_gram45_right_eq : splitChild? row5148Orientation.signs box5148_11_gram45_run0 0 0 3 10 (-70419942521311) true = box5148_11_gram45_right := by decide +kernel

private def box5148_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram45_left.bind (run row5148Orientation.signs 8 0xa532532053a77583506353a25362653253a7758353a7758085a353628062506287a382a365a2a632))).map Grid.toRows)
private def box5148_11_gram46_run0 : Option (Grid 12) := box5148_11_gram46_run0Rows.map Grid.ofRows
private theorem box5148_11_gram46_run0_eq : (box5148_11_gram45_left.bind (run row5148Orientation.signs 8 0xa532532053a77583506353a25362653253a7758353a7758085a353628062506287a382a365a2a632)) = box5148_11_gram46_run0 := by decide +kernel

private def box5148_11_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram46_run0.bind (run row5148Orientation.signs 8 0xa532532053a77583506353a25362653253a7758353a77580))).map Grid.toRows)
private def box5148_11_gram46_run8 : Option (Grid 12) := box5148_11_gram46_run8Rows.map Grid.ofRows
private theorem box5148_11_gram46_run8_eq : (box5148_11_gram46_run0.bind (run row5148Orientation.signs 8 0xa532532053a77583506353a25362653253a7758353a77580)) = box5148_11_gram46_run8 := by decide +kernel

private def box5148_11_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram46_run8.bind (run row5148Orientation.signs 4 0xa532532053a77583))).map Grid.toRows)
private def box5148_11_gram46_run16 : Option (Grid 12) := box5148_11_gram46_run16Rows.map Grid.ofRows
private theorem box5148_11_gram46_run16_eq : (box5148_11_gram46_run8.bind (run row5148Orientation.signs 4 0xa532532053a77583)) = box5148_11_gram46_run16 := by decide +kernel

private theorem box5148_11_gram46_run : box5148_11_gram45_left.bind (run row5148Orientation.signs 20 0xa532532053a77583506353a25362653253a7758353a7758085a353628062506287a382a365a2a632) = box5148_11_gram46_run16 :=
  run_from_eq row5148Orientation.signs 8 12 0xa532532053a77583506353a25362653253a7758353a7758085a353628062506287a382a365a2a632 box5148_11_gram46_run0_eq (run_from_eq row5148Orientation.signs 8 4 0xa532532053a77583506353a25362653253a7758353a77580 box5148_11_gram46_run8_eq (box5148_11_gram46_run16_eq))

def box5148_11_gram46 : Tree 12 := .close 20 0xa532532053a77583506353a25362653253a7758353a7758085a353628062506287a382a365a2a632
private theorem box5148_11_gram46_checked : box5148_11_gram46.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram46_run (by decide +kernel)

private def box5148_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram45_right.bind (run row5148Orientation.signs 6 0xa53253a775a887a385a353a2))).map Grid.toRows)
private def box5148_11_gram47_run0 : Option (Grid 12) := box5148_11_gram47_run0Rows.map Grid.ofRows
private theorem box5148_11_gram47_run0_eq : (box5148_11_gram45_right.bind (run row5148Orientation.signs 6 0xa53253a775a887a385a353a2)) = box5148_11_gram47_run0 := by decide +kernel

private theorem box5148_11_gram47_run : box5148_11_gram45_right.bind (run row5148Orientation.signs 6 0xa53253a775a887a385a353a2) = box5148_11_gram47_run0 :=
  box5148_11_gram47_run0_eq

def box5148_11_gram47 : Tree 12 := .close 6 0xa53253a775a887a385a353a2
private theorem box5148_11_gram47_checked : box5148_11_gram47.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram47_run (by decide +kernel)

def box5148_11_gram45 : Tree 12 := .split 4 0x536285a265a2a652 3 10 (-70419942521311) box5148_11_gram46 box5148_11_gram47
private theorem box5148_11_gram45_checked : box5148_11_gram45.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram45_run box5148_11_gram45_left_eq box5148_11_gram45_right_eq box5148_11_gram46_checked box5148_11_gram47_checked

def box5148_11_gram43 : Tree 12 := .split 3 0x87a372a3a183 2 10 (185380471069630) box5148_11_gram44 box5148_11_gram45
private theorem box5148_11_gram43_checked : box5148_11_gram43.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box5148_11_gram43_run box5148_11_gram43_left_eq box5148_11_gram43_right_eq box5148_11_gram44_checked box5148_11_gram45_checked

private def box5148_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram42_right.bind (run row5148Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box5148_11_gram48_run0 : Option (Grid 12) := box5148_11_gram48_run0Rows.map Grid.ofRows
private theorem box5148_11_gram48_run0_eq : (box5148_11_gram42_right.bind (run row5148Orientation.signs 2 0x42104031)) = box5148_11_gram48_run0 := by decide +kernel

private theorem box5148_11_gram48_run : box5148_11_gram42_right.bind (run row5148Orientation.signs 2 0x42104031) = box5148_11_gram48_run0 :=
  box5148_11_gram48_run0_eq

private def box5148_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram48_run0 0 0 2 10 (185380471069630) false).map Grid.toRows)
private def box5148_11_gram48_left : Option (Grid 12) := box5148_11_gram48_leftRows.map Grid.ofRows
private theorem box5148_11_gram48_left_eq : splitChild? row5148Orientation.signs box5148_11_gram48_run0 0 0 2 10 (185380471069630) false = box5148_11_gram48_left := by decide +kernel

private def box5148_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_11_gram48_run0 0 0 2 10 (185380471069630) true).map Grid.toRows)
private def box5148_11_gram48_right : Option (Grid 12) := box5148_11_gram48_rightRows.map Grid.ofRows
private theorem box5148_11_gram48_right_eq : splitChild? row5148Orientation.signs box5148_11_gram48_run0 0 0 2 10 (185380471069630) true = box5148_11_gram48_right := by decide +kernel

private def box5148_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram48_left.bind (run row5148Orientation.signs 6 0xa3b2b3a2ba82b83282a3ba32))).map Grid.toRows)
private def box5148_11_gram49_run0 : Option (Grid 12) := box5148_11_gram49_run0Rows.map Grid.ofRows
private theorem box5148_11_gram49_run0_eq : (box5148_11_gram48_left.bind (run row5148Orientation.signs 6 0xa3b2b3a2ba82b83282a3ba32)) = box5148_11_gram49_run0 := by decide +kernel

private theorem box5148_11_gram49_run : box5148_11_gram48_left.bind (run row5148Orientation.signs 6 0xa3b2b3a2ba82b83282a3ba32) = box5148_11_gram49_run0 :=
  box5148_11_gram49_run0_eq

def box5148_11_gram49 : Tree 12 := .close 6 0xa3b2b3a2ba82b83282a3ba32
private theorem box5148_11_gram49_checked : box5148_11_gram49.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box5148_11_gram49_run (by decide +kernel)

private def box5148_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram48_right.bind (run row5148Orientation.signs 8 0x432042a3a483428340314321423042a840a3a483a032a4314031432142a882a3a162a062a652a632))).map Grid.toRows)
private def box5148_11_gram50_run0 : Option (Grid 12) := box5148_11_gram50_run0Rows.map Grid.ofRows
private theorem box5148_11_gram50_run0_eq : (box5148_11_gram48_right.bind (run row5148Orientation.signs 8 0x432042a3a483428340314321423042a840a3a483a032a4314031432142a882a3a162a062a652a632)) = box5148_11_gram50_run0 := by decide +kernel

private def box5148_11_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram50_run0.bind (run row5148Orientation.signs 8 0x432042a3a483428340314321423042a840a3a483a032a431))).map Grid.toRows)
private def box5148_11_gram50_run8 : Option (Grid 12) := box5148_11_gram50_run8Rows.map Grid.ofRows
private theorem box5148_11_gram50_run8_eq : (box5148_11_gram50_run0.bind (run row5148Orientation.signs 8 0x432042a3a483428340314321423042a840a3a483a032a431)) = box5148_11_gram50_run8 := by decide +kernel

private def box5148_11_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_11_gram50_run8.bind (run row5148Orientation.signs 4 0x432042a3a4834283))).map Grid.toRows)
private def box5148_11_gram50_run16 : Option (Grid 12) := box5148_11_gram50_run16Rows.map Grid.ofRows
private theorem box5148_11_gram50_run16_eq : (box5148_11_gram50_run8.bind (run row5148Orientation.signs 4 0x432042a3a4834283)) = box5148_11_gram50_run16 := by decide +kernel

private theorem box5148_11_gram50_run : box5148_11_gram48_right.bind (run row5148Orientation.signs 20 0x432042a3a483428340314321423042a840a3a483a032a4314031432142a882a3a162a062a652a632) = box5148_11_gram50_run16 :=
  run_from_eq row5148Orientation.signs 8 12 0x432042a3a483428340314321423042a840a3a483a032a4314031432142a882a3a162a062a652a632 box5148_11_gram50_run0_eq (run_from_eq row5148Orientation.signs 8 4 0x432042a3a483428340314321423042a840a3a483a032a431 box5148_11_gram50_run8_eq (box5148_11_gram50_run16_eq))

def box5148_11_gram50 : Tree 12 := .close 20 0x432042a3a483428340314321423042a840a3a483a032a4314031432142a882a3a162a062a652a632
private theorem box5148_11_gram50_checked : box5148_11_gram50.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box5148_11_gram50_run (by decide +kernel)

def box5148_11_gram48 : Tree 12 := .split 2 0x42104031 2 10 (185380471069630) box5148_11_gram49 box5148_11_gram50
private theorem box5148_11_gram48_checked : box5148_11_gram48.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram48_run box5148_11_gram48_left_eq box5148_11_gram48_right_eq box5148_11_gram49_checked box5148_11_gram50_checked

def box5148_11_gram42 : Tree 12 := .split 13 0x806243818263b362816260323210826321303210213032102130 3 10 (-55445285149240) box5148_11_gram43 box5148_11_gram48
private theorem box5148_11_gram42_checked : box5148_11_gram42.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram42_run box5148_11_gram42_left_eq box5148_11_gram42_right_eq box5148_11_gram43_checked box5148_11_gram48_checked

def box5148_11_gram34 : Tree 12 := .split 0 0x0 2 3 (85062988425743) box5148_11_gram35 box5148_11_gram42
private theorem box5148_11_gram34_checked : box5148_11_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram34_run box5148_11_gram34_left_eq box5148_11_gram34_right_eq box5148_11_gram35_checked box5148_11_gram42_checked

def box5148_11_gram30 : Tree 12 := .split 2 0x53a7a073 2 10 (162539828117554) box5148_11_gram31 box5148_11_gram34
private theorem box5148_11_gram30_checked : box5148_11_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram30_run box5148_11_gram30_left_eq box5148_11_gram30_right_eq box5148_11_gram31_checked box5148_11_gram34_checked

def box5148_11_gram8 : Tree 12 := .split 15 0x213032102130321032612130321032612130321032612130326121303210 3 10 (-85394599893381) box5148_11_gram9 box5148_11_gram30
private theorem box5148_11_gram8_checked : box5148_11_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_11_gram8_run box5148_11_gram8_left_eq box5148_11_gram8_right_eq box5148_11_gram9_checked box5148_11_gram30_checked

def box5148_11_gram0 : Tree 12 := .split 4 0x4031a483a1634381 2 10 (116858542213402) box5148_11_gram1 box5148_11_gram8
private theorem box5148_11_gram0_checked : box5148_11_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_11_start = true :=
  Tree.checkToFrom_split_eq box5148_11_gram0_run box5148_11_gram0_left_eq box5148_11_gram0_right_eq box5148_11_gram1_checked box5148_11_gram8_checked

def box5148_11 : CoherenceTree 12 := .box box5148_11_gram0

theorem box5148_11_checked : box5148_11.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box5148_11_gram0)
    box5148_11_start_eq box5148_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
