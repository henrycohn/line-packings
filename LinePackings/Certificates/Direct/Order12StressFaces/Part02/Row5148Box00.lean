module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5148_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box5148_0_start : Option (Grid 12) := box5148_0_startRows.map Grid.ofRows
private theorem box5148_0_start_eq : (some (angleStart row5148Pattern row5148Cuts (203787883138514, 204157319045446))) = box5148_0_start := by decide +kernel

private def box5148_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_start.bind (run row5148Orientation.signs 8 0x21303261403121303210a1634381326121303210))).map Grid.toRows)
private def box5148_0_gram0_run0 : Option (Grid 12) := box5148_0_gram0_run0Rows.map Grid.ofRows
private theorem box5148_0_gram0_run0_eq : (box5148_0_start.bind (run row5148Orientation.signs 8 0x21303261403121303210a1634381326121303210)) = box5148_0_gram0_run0 := by decide +kernel

private def box5148_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram0_run0.bind (run row5148Orientation.signs 2 0x21303261))).map Grid.toRows)
private def box5148_0_gram0_run8 : Option (Grid 12) := box5148_0_gram0_run8Rows.map Grid.ofRows
private theorem box5148_0_gram0_run8_eq : (box5148_0_gram0_run0.bind (run row5148Orientation.signs 2 0x21303261)) = box5148_0_gram0_run8 := by decide +kernel

private theorem box5148_0_gram0_run : box5148_0_start.bind (run row5148Orientation.signs 10 0x21303261403121303210a1634381326121303210) = box5148_0_gram0_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x21303261403121303210a1634381326121303210 box5148_0_gram0_run0_eq (box5148_0_gram0_run8_eq)

private def box5148_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram0_run8 0 0 2 10 (108883598559678) false).map Grid.toRows)
private def box5148_0_gram0_left : Option (Grid 12) := box5148_0_gram0_leftRows.map Grid.ofRows
private theorem box5148_0_gram0_left_eq : splitChild? row5148Orientation.signs box5148_0_gram0_run8 0 0 2 10 (108883598559678) false = box5148_0_gram0_left := by decide +kernel

private def box5148_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram0_run8 0 0 2 10 (108883598559678) true).map Grid.toRows)
private def box5148_0_gram0_right : Option (Grid 12) := box5148_0_gram0_rightRows.map Grid.ofRows
private theorem box5148_0_gram0_right_eq : splitChild? row5148Orientation.signs box5148_0_gram0_run8 0 0 2 10 (108883598559678) true = box5148_0_gram0_right := by decide +kernel

private def box5148_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram0_left.bind (run row5148Orientation.signs 8 0xb3626032321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5148_0_gram1_run0 : Option (Grid 12) := box5148_0_gram1_run0Rows.map Grid.ofRows
private theorem box5148_0_gram1_run0_eq : (box5148_0_gram0_left.bind (run row5148Orientation.signs 8 0xb3626032321021303210326121303210326121303210326121303210)) = box5148_0_gram1_run0 := by decide +kernel

private def box5148_0_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram1_run0.bind (run row5148Orientation.signs 6 0xb36260323210213032103261))).map Grid.toRows)
private def box5148_0_gram1_run8 : Option (Grid 12) := box5148_0_gram1_run8Rows.map Grid.ofRows
private theorem box5148_0_gram1_run8_eq : (box5148_0_gram1_run0.bind (run row5148Orientation.signs 6 0xb36260323210213032103261)) = box5148_0_gram1_run8 := by decide +kernel

private theorem box5148_0_gram1_run : box5148_0_gram0_left.bind (run row5148Orientation.signs 14 0xb3626032321021303210326121303210326121303210326121303210) = box5148_0_gram1_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0xb3626032321021303210326121303210326121303210326121303210 box5148_0_gram1_run0_eq (box5148_0_gram1_run8_eq)

private def box5148_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram1_run8 0 0 3 10 (-78516463634980) false).map Grid.toRows)
private def box5148_0_gram1_left : Option (Grid 12) := box5148_0_gram1_leftRows.map Grid.ofRows
private theorem box5148_0_gram1_left_eq : splitChild? row5148Orientation.signs box5148_0_gram1_run8 0 0 3 10 (-78516463634980) false = box5148_0_gram1_left := by decide +kernel

private def box5148_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram1_run8 0 0 3 10 (-78516463634980) true).map Grid.toRows)
private def box5148_0_gram1_right : Option (Grid 12) := box5148_0_gram1_rightRows.map Grid.ofRows
private theorem box5148_0_gram1_right_eq : splitChild? row5148Orientation.signs box5148_0_gram1_run8 0 0 3 10 (-78516463634980) true = box5148_0_gram1_right := by decide +kernel

private def box5148_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram1_left.bind (run row5148Orientation.signs 8 0xa38787a3a683a38787a3a38787a3a38787a3a387a163))).map Grid.toRows)
private def box5148_0_gram2_run0 : Option (Grid 12) := box5148_0_gram2_run0Rows.map Grid.ofRows
private theorem box5148_0_gram2_run0_eq : (box5148_0_gram1_left.bind (run row5148Orientation.signs 8 0xa38787a3a683a38787a3a38787a3a38787a3a387a163)) = box5148_0_gram2_run0 := by decide +kernel

private def box5148_0_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram2_run0.bind (run row5148Orientation.signs 3 0xa38787a3a683))).map Grid.toRows)
private def box5148_0_gram2_run8 : Option (Grid 12) := box5148_0_gram2_run8Rows.map Grid.ofRows
private theorem box5148_0_gram2_run8_eq : (box5148_0_gram2_run0.bind (run row5148Orientation.signs 3 0xa38787a3a683)) = box5148_0_gram2_run8 := by decide +kernel

private theorem box5148_0_gram2_run : box5148_0_gram1_left.bind (run row5148Orientation.signs 11 0xa38787a3a683a38787a3a38787a3a38787a3a387a163) = box5148_0_gram2_run8 :=
  run_from_eq row5148Orientation.signs 8 3 0xa38787a3a683a38787a3a38787a3a38787a3a387a163 box5148_0_gram2_run0_eq (box5148_0_gram2_run8_eq)

private def box5148_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram2_run8 0 0 2 10 (61246738316794) false).map Grid.toRows)
private def box5148_0_gram2_left : Option (Grid 12) := box5148_0_gram2_leftRows.map Grid.ofRows
private theorem box5148_0_gram2_left_eq : splitChild? row5148Orientation.signs box5148_0_gram2_run8 0 0 2 10 (61246738316794) false = box5148_0_gram2_left := by decide +kernel

private def box5148_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram2_run8 0 0 2 10 (61246738316794) true).map Grid.toRows)
private def box5148_0_gram2_right : Option (Grid 12) := box5148_0_gram2_rightRows.map Grid.ofRows
private theorem box5148_0_gram2_right_eq : splitChild? row5148Orientation.signs box5148_0_gram2_run8 0 0 2 10 (61246738316794) true = box5148_0_gram2_right := by decide +kernel

private def box5148_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621))).map Grid.toRows)
private def box5148_0_gram3_run0 : Option (Grid 12) := box5148_0_gram3_run0Rows.map Grid.ofRows
private theorem box5148_0_gram3_run0_eq : (box5148_0_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621)) = box5148_0_gram3_run0 := by decide +kernel

private theorem box5148_0_gram3_run : box5148_0_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621) = box5148_0_gram3_run0 :=
  box5148_0_gram3_run0_eq

def box5148_0_gram3 : Tree 12 := .close 5 0xa3b2b3a2ba62ba32a621
private theorem box5148_0_gram3_checked : box5148_0_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_0_gram3_run (by decide +kernel)

private def box5148_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162))).map Grid.toRows)
private def box5148_0_gram4_run0 : Option (Grid 12) := box5148_0_gram4_run0Rows.map Grid.ofRows
private theorem box5148_0_gram4_run0_eq : (box5148_0_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162)) = box5148_0_gram4_run0 := by decide +kernel

private theorem box5148_0_gram4_run : box5148_0_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162) = box5148_0_gram4_run0 :=
  box5148_0_gram4_run0_eq

private def box5148_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram4_run0 0 0 2 3 (76634094968796) false).map Grid.toRows)
private def box5148_0_gram4_left : Option (Grid 12) := box5148_0_gram4_leftRows.map Grid.ofRows
private theorem box5148_0_gram4_left_eq : splitChild? row5148Orientation.signs box5148_0_gram4_run0 0 0 2 3 (76634094968796) false = box5148_0_gram4_left := by decide +kernel

private def box5148_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram4_run0 0 0 2 3 (76634094968796) true).map Grid.toRows)
private def box5148_0_gram4_right : Option (Grid 12) := box5148_0_gram4_rightRows.map Grid.ofRows
private theorem box5148_0_gram4_right_eq : splitChild? row5148Orientation.signs box5148_0_gram4_run0 0 0 2 3 (76634094968796) true = box5148_0_gram4_right := by decide +kernel

private def box5148_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram4_left.bind (run row5148Orientation.signs 3 0xa231a3212130))).map Grid.toRows)
private def box5148_0_gram5_run0 : Option (Grid 12) := box5148_0_gram5_run0Rows.map Grid.ofRows
private theorem box5148_0_gram5_run0_eq : (box5148_0_gram4_left.bind (run row5148Orientation.signs 3 0xa231a3212130)) = box5148_0_gram5_run0 := by decide +kernel

private theorem box5148_0_gram5_run : box5148_0_gram4_left.bind (run row5148Orientation.signs 3 0xa231a3212130) = box5148_0_gram5_run0 :=
  box5148_0_gram5_run0_eq

def box5148_0_gram5 : Tree 12 := .close 3 0xa231a3212130
private theorem box5148_0_gram5_checked : box5148_0_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_0_gram5_run (by decide +kernel)

private def box5148_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram4_right.bind (run row5148Orientation.signs 8 0x31a2a362a162a632a231a621a3212130))).map Grid.toRows)
private def box5148_0_gram6_run0 : Option (Grid 12) := box5148_0_gram6_run0Rows.map Grid.ofRows
private theorem box5148_0_gram6_run0_eq : (box5148_0_gram4_right.bind (run row5148Orientation.signs 8 0x31a2a362a162a632a231a621a3212130)) = box5148_0_gram6_run0 := by decide +kernel

private theorem box5148_0_gram6_run : box5148_0_gram4_right.bind (run row5148Orientation.signs 8 0x31a2a362a162a632a231a621a3212130) = box5148_0_gram6_run0 :=
  box5148_0_gram6_run0_eq

def box5148_0_gram6 : Tree 12 := .close 8 0x31a2a362a162a632a231a621a3212130
private theorem box5148_0_gram6_checked : box5148_0_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_0_gram6_run (by decide +kernel)

def box5148_0_gram4 : Tree 12 := .split 2 0xa132a162 2 3 (76634094968796) box5148_0_gram5 box5148_0_gram6
private theorem box5148_0_gram4_checked : box5148_0_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_0_gram4_run box5148_0_gram4_left_eq box5148_0_gram4_right_eq box5148_0_gram5_checked box5148_0_gram6_checked

def box5148_0_gram2 : Tree 12 := .split 11 0xa38787a3a683a38787a3a38787a3a38787a3a387a163 2 10 (61246738316794) box5148_0_gram3 box5148_0_gram4
private theorem box5148_0_gram2_checked : box5148_0_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_0_gram2_run box5148_0_gram2_left_eq box5148_0_gram2_right_eq box5148_0_gram3_checked box5148_0_gram4_checked

private def box5148_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram1_right.bind (run row5148Orientation.signs 7 0xa062a0b7a073b063a6b2b3a2ba32))).map Grid.toRows)
private def box5148_0_gram7_run0 : Option (Grid 12) := box5148_0_gram7_run0Rows.map Grid.ofRows
private theorem box5148_0_gram7_run0_eq : (box5148_0_gram1_right.bind (run row5148Orientation.signs 7 0xa062a0b7a073b063a6b2b3a2ba32)) = box5148_0_gram7_run0 := by decide +kernel

private theorem box5148_0_gram7_run : box5148_0_gram1_right.bind (run row5148Orientation.signs 7 0xa062a0b7a073b063a6b2b3a2ba32) = box5148_0_gram7_run0 :=
  box5148_0_gram7_run0_eq

def box5148_0_gram7 : Tree 12 := .close 7 0xa062a0b7a073b063a6b2b3a2ba32
private theorem box5148_0_gram7_checked : box5148_0_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_0_gram7_run (by decide +kernel)

def box5148_0_gram1 : Tree 12 := .split 14 0xb3626032321021303210326121303210326121303210326121303210 3 10 (-78516463634980) box5148_0_gram2 box5148_0_gram7
private theorem box5148_0_gram1_checked : box5148_0_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_0_gram1_run box5148_0_gram1_left_eq box5148_0_gram1_right_eq box5148_0_gram2_checked box5148_0_gram7_checked

private def box5148_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram0_right.bind (run row5148Orientation.signs 8 0x42103210826321303210b3626032326121303210))).map Grid.toRows)
private def box5148_0_gram8_run0 : Option (Grid 12) := box5148_0_gram8_run0Rows.map Grid.ofRows
private theorem box5148_0_gram8_run0_eq : (box5148_0_gram0_right.bind (run row5148Orientation.signs 8 0x42103210826321303210b3626032326121303210)) = box5148_0_gram8_run0 := by decide +kernel

private def box5148_0_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram8_run0.bind (run row5148Orientation.signs 2 0x42103210))).map Grid.toRows)
private def box5148_0_gram8_run8 : Option (Grid 12) := box5148_0_gram8_run8Rows.map Grid.ofRows
private theorem box5148_0_gram8_run8_eq : (box5148_0_gram8_run0.bind (run row5148Orientation.signs 2 0x42103210)) = box5148_0_gram8_run8 := by decide +kernel

private theorem box5148_0_gram8_run : box5148_0_gram0_right.bind (run row5148Orientation.signs 10 0x42103210826321303210b3626032326121303210) = box5148_0_gram8_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x42103210826321303210b3626032326121303210 box5148_0_gram8_run0_eq (box5148_0_gram8_run8_eq)

private def box5148_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram8_run8 0 0 3 10 (-78516463634980) false).map Grid.toRows)
private def box5148_0_gram8_left : Option (Grid 12) := box5148_0_gram8_leftRows.map Grid.ofRows
private theorem box5148_0_gram8_left_eq : splitChild? row5148Orientation.signs box5148_0_gram8_run8 0 0 3 10 (-78516463634980) false = box5148_0_gram8_left := by decide +kernel

private def box5148_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram8_run8 0 0 3 10 (-78516463634980) true).map Grid.toRows)
private def box5148_0_gram8_right : Option (Grid 12) := box5148_0_gram8_rightRows.map Grid.ofRows
private theorem box5148_0_gram8_right_eq : splitChild? row5148Orientation.signs box5148_0_gram8_run8 0 0 3 10 (-78516463634980) true = box5148_0_gram8_right := by decide +kernel

private def box5148_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram8_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a483))).map Grid.toRows)
private def box5148_0_gram9_run0 : Option (Grid 12) := box5148_0_gram9_run0Rows.map Grid.ofRows
private theorem box5148_0_gram9_run0_eq : (box5148_0_gram8_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a483)) = box5148_0_gram9_run0 := by decide +kernel

private theorem box5148_0_gram9_run : box5148_0_gram8_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a483) = box5148_0_gram9_run0 :=
  box5148_0_gram9_run0_eq

private def box5148_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram9_run0 0 0 2 10 (156520458802562) false).map Grid.toRows)
private def box5148_0_gram9_left : Option (Grid 12) := box5148_0_gram9_leftRows.map Grid.ofRows
private theorem box5148_0_gram9_left_eq : splitChild? row5148Orientation.signs box5148_0_gram9_run0 0 0 2 10 (156520458802562) false = box5148_0_gram9_left := by decide +kernel

private def box5148_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram9_run0 0 0 2 10 (156520458802562) true).map Grid.toRows)
private def box5148_0_gram9_right : Option (Grid 12) := box5148_0_gram9_rightRows.map Grid.ofRows
private theorem box5148_0_gram9_right_eq : splitChild? row5148Orientation.signs box5148_0_gram9_run0 0 0 2 10 (156520458802562) true = box5148_0_gram9_right := by decide +kernel

private def box5148_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram9_left.bind (run row5148Orientation.signs 2 0xa031a162))).map Grid.toRows)
private def box5148_0_gram10_run0 : Option (Grid 12) := box5148_0_gram10_run0Rows.map Grid.ofRows
private theorem box5148_0_gram10_run0_eq : (box5148_0_gram9_left.bind (run row5148Orientation.signs 2 0xa031a162)) = box5148_0_gram10_run0 := by decide +kernel

private theorem box5148_0_gram10_run : box5148_0_gram9_left.bind (run row5148Orientation.signs 2 0xa031a162) = box5148_0_gram10_run0 :=
  box5148_0_gram10_run0_eq

private def box5148_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram10_run0 0 0 2 3 (76634094968796) false).map Grid.toRows)
private def box5148_0_gram10_left : Option (Grid 12) := box5148_0_gram10_leftRows.map Grid.ofRows
private theorem box5148_0_gram10_left_eq : splitChild? row5148Orientation.signs box5148_0_gram10_run0 0 0 2 3 (76634094968796) false = box5148_0_gram10_left := by decide +kernel

private def box5148_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram10_run0 0 0 2 3 (76634094968796) true).map Grid.toRows)
private def box5148_0_gram10_right : Option (Grid 12) := box5148_0_gram10_rightRows.map Grid.ofRows
private theorem box5148_0_gram10_right_eq : splitChild? row5148Orientation.signs box5148_0_gram10_run0 0 0 2 3 (76634094968796) true = box5148_0_gram10_right := by decide +kernel

private def box5148_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram10_left.bind (run row5148Orientation.signs 8 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2b3a23261a031ba7061302130ba73b063b362a062a632a1326032326172302130))).map Grid.toRows)
private def box5148_0_gram11_run0 : Option (Grid 12) := box5148_0_gram11_run0Rows.map Grid.ofRows
private theorem box5148_0_gram11_run0_eq : (box5148_0_gram10_left.bind (run row5148Orientation.signs 8 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2b3a23261a031ba7061302130ba73b063b362a062a632a1326032326172302130)) = box5148_0_gram11_run0 := by decide +kernel

private def box5148_0_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram11_run0.bind (run row5148Orientation.signs 8 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2b3a23261a031ba7061302130ba73b063))).map Grid.toRows)
private def box5148_0_gram11_run8 : Option (Grid 12) := box5148_0_gram11_run8Rows.map Grid.ofRows
private theorem box5148_0_gram11_run8_eq : (box5148_0_gram11_run0.bind (run row5148Orientation.signs 8 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2b3a23261a031ba7061302130ba73b063)) = box5148_0_gram11_run8 := by decide +kernel

private def box5148_0_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram11_run8.bind (run row5148Orientation.signs 8 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2))).map Grid.toRows)
private def box5148_0_gram11_run16 : Option (Grid 12) := box5148_0_gram11_run16Rows.map Grid.ofRows
private theorem box5148_0_gram11_run16_eq : (box5148_0_gram11_run8.bind (run row5148Orientation.signs 8 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2)) = box5148_0_gram11_run16 := by decide +kernel

private def box5148_0_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram11_run16.bind (run row5148Orientation.signs 8 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2))).map Grid.toRows)
private def box5148_0_gram11_run24 : Option (Grid 12) := box5148_0_gram11_run24Rows.map Grid.ofRows
private theorem box5148_0_gram11_run24_eq : (box5148_0_gram11_run16.bind (run row5148Orientation.signs 8 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2)) = box5148_0_gram11_run24 := by decide +kernel

private def box5148_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram11_run24.bind (run row5148Orientation.signs 7 0x72a572a3a3b2b3a2ba32a23172b0))).map Grid.toRows)
private def box5148_0_gram11_run32 : Option (Grid 12) := box5148_0_gram11_run32Rows.map Grid.ofRows
private theorem box5148_0_gram11_run32_eq : (box5148_0_gram11_run24.bind (run row5148Orientation.signs 7 0x72a572a3a3b2b3a2ba32a23172b0)) = box5148_0_gram11_run32 := by decide +kernel

private theorem box5148_0_gram11_run : box5148_0_gram10_left.bind (run row5148Orientation.signs 39 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2b3a23261a031ba7061302130ba73b063b362a062a632a1326032326172302130) = box5148_0_gram11_run32 :=
  run_from_eq row5148Orientation.signs 8 31 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2b3a23261a031ba7061302130ba73b063b362a062a632a1326032326172302130 box5148_0_gram11_run0_eq (run_from_eq row5148Orientation.signs 8 23 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2b3a23261a031ba7061302130ba73b063 box5148_0_gram11_run8_eq (run_from_eq row5148Orientation.signs 8 15 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2 box5148_0_gram11_run16_eq (run_from_eq row5148Orientation.signs 8 7 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2 box5148_0_gram11_run24_eq (box5148_0_gram11_run32_eq))))

def box5148_0_gram11 : Tree 12 := .close 39 0x72a572a3a3b2b3a2ba32a23172b075ba32bab3a7a38787a3b2a3b063a3b2b3a2ba32ba702130a38787a3b063a3b2b3a23261a031ba7061302130ba73b063b362a062a632a1326032326172302130
private theorem box5148_0_gram11_checked : box5148_0_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box5148_0_gram11_run (by decide +kernel)

private def box5148_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram10_right.bind (run row5148Orientation.signs 8 0x432042a8a4838243a4324031a32143214230213042838243403143214230321042a88263a4314031432142304210a1324031432121304210321042a882632130))).map Grid.toRows)
private def box5148_0_gram12_run0 : Option (Grid 12) := box5148_0_gram12_run0Rows.map Grid.ofRows
private theorem box5148_0_gram12_run0_eq : (box5148_0_gram10_right.bind (run row5148Orientation.signs 8 0x432042a8a4838243a4324031a32143214230213042838243403143214230321042a88263a4314031432142304210a1324031432121304210321042a882632130)) = box5148_0_gram12_run0 := by decide +kernel

private def box5148_0_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram12_run0.bind (run row5148Orientation.signs 8 0x432042a8a4838243a4324031a32143214230213042838243403143214230321042a88263a4314031432142304210a132))).map Grid.toRows)
private def box5148_0_gram12_run8 : Option (Grid 12) := box5148_0_gram12_run8Rows.map Grid.ofRows
private theorem box5148_0_gram12_run8_eq : (box5148_0_gram12_run0.bind (run row5148Orientation.signs 8 0x432042a8a4838243a4324031a32143214230213042838243403143214230321042a88263a4314031432142304210a132)) = box5148_0_gram12_run8 := by decide +kernel

private def box5148_0_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram12_run8.bind (run row5148Orientation.signs 8 0x432042a8a4838243a4324031a321432142302130428382434031432142303210))).map Grid.toRows)
private def box5148_0_gram12_run16 : Option (Grid 12) := box5148_0_gram12_run16Rows.map Grid.ofRows
private theorem box5148_0_gram12_run16_eq : (box5148_0_gram12_run8.bind (run row5148Orientation.signs 8 0x432042a8a4838243a4324031a321432142302130428382434031432142303210)) = box5148_0_gram12_run16 := by decide +kernel

private def box5148_0_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram12_run16.bind (run row5148Orientation.signs 8 0x432042a8a4838243a4324031a3214321))).map Grid.toRows)
private def box5148_0_gram12_run24 : Option (Grid 12) := box5148_0_gram12_run24Rows.map Grid.ofRows
private theorem box5148_0_gram12_run24_eq : (box5148_0_gram12_run16.bind (run row5148Orientation.signs 8 0x432042a8a4838243a4324031a3214321)) = box5148_0_gram12_run24 := by decide +kernel

private theorem box5148_0_gram12_run : box5148_0_gram10_right.bind (run row5148Orientation.signs 32 0x432042a8a4838243a4324031a32143214230213042838243403143214230321042a88263a4314031432142304210a1324031432121304210321042a882632130) = box5148_0_gram12_run24 :=
  run_from_eq row5148Orientation.signs 8 24 0x432042a8a4838243a4324031a32143214230213042838243403143214230321042a88263a4314031432142304210a1324031432121304210321042a882632130 box5148_0_gram12_run0_eq (run_from_eq row5148Orientation.signs 8 16 0x432042a8a4838243a4324031a32143214230213042838243403143214230321042a88263a4314031432142304210a132 box5148_0_gram12_run8_eq (run_from_eq row5148Orientation.signs 8 8 0x432042a8a4838243a4324031a321432142302130428382434031432142303210 box5148_0_gram12_run16_eq (box5148_0_gram12_run24_eq)))

def box5148_0_gram12 : Tree 12 := .close 32 0x432042a8a4838243a4324031a32143214230213042838243403143214230321042a88263a4314031432142304210a1324031432121304210321042a882632130
private theorem box5148_0_gram12_checked : box5148_0_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box5148_0_gram12_run (by decide +kernel)

def box5148_0_gram10 : Tree 12 := .split 2 0xa031a162 2 3 (76634094968796) box5148_0_gram11 box5148_0_gram12
private theorem box5148_0_gram10_checked : box5148_0_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_0_gram10_run box5148_0_gram10_left_eq box5148_0_gram10_right_eq box5148_0_gram11_checked box5148_0_gram12_checked

private def box5148_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram9_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_0_gram13_run0 : Option (Grid 12) := box5148_0_gram13_run0Rows.map Grid.ofRows
private theorem box5148_0_gram13_run0_eq : (box5148_0_gram9_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_0_gram13_run0 := by decide +kernel

private theorem box5148_0_gram13_run : box5148_0_gram9_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_0_gram13_run0 :=
  box5148_0_gram13_run0_eq

private def box5148_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram13_run0 0 0 2 3 (76634094968796) false).map Grid.toRows)
private def box5148_0_gram13_left : Option (Grid 12) := box5148_0_gram13_leftRows.map Grid.ofRows
private theorem box5148_0_gram13_left_eq : splitChild? row5148Orientation.signs box5148_0_gram13_run0 0 0 2 3 (76634094968796) false = box5148_0_gram13_left := by decide +kernel

private def box5148_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram13_run0 0 0 2 3 (76634094968796) true).map Grid.toRows)
private def box5148_0_gram13_right : Option (Grid 12) := box5148_0_gram13_rightRows.map Grid.ofRows
private theorem box5148_0_gram13_right_eq : splitChild? row5148Orientation.signs box5148_0_gram13_run0 0 0 2 3 (76634094968796) true = box5148_0_gram13_right := by decide +kernel

private def box5148_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram13_left.bind (run row5148Orientation.signs 8 0x4210213032616130213085a280626032326161308263603232612130))).map Grid.toRows)
private def box5148_0_gram14_run0 : Option (Grid 12) := box5148_0_gram14_run0Rows.map Grid.ofRows
private theorem box5148_0_gram14_run0_eq : (box5148_0_gram13_left.bind (run row5148Orientation.signs 8 0x4210213032616130213085a280626032326161308263603232612130)) = box5148_0_gram14_run0 := by decide +kernel

private def box5148_0_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram14_run0.bind (run row5148Orientation.signs 6 0x4210213032616130213085a2))).map Grid.toRows)
private def box5148_0_gram14_run8 : Option (Grid 12) := box5148_0_gram14_run8Rows.map Grid.ofRows
private theorem box5148_0_gram14_run8_eq : (box5148_0_gram14_run0.bind (run row5148Orientation.signs 6 0x4210213032616130213085a2)) = box5148_0_gram14_run8 := by decide +kernel

private theorem box5148_0_gram14_run : box5148_0_gram13_left.bind (run row5148Orientation.signs 14 0x4210213032616130213085a280626032326161308263603232612130) = box5148_0_gram14_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x4210213032616130213085a280626032326161308263603232612130 box5148_0_gram14_run0_eq (box5148_0_gram14_run8_eq)

private def box5148_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram14_run8 0 0 3 10 (-108920503626352) false).map Grid.toRows)
private def box5148_0_gram14_left : Option (Grid 12) := box5148_0_gram14_leftRows.map Grid.ofRows
private theorem box5148_0_gram14_left_eq : splitChild? row5148Orientation.signs box5148_0_gram14_run8 0 0 3 10 (-108920503626352) false = box5148_0_gram14_left := by decide +kernel

private def box5148_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram14_run8 0 0 3 10 (-108920503626352) true).map Grid.toRows)
private def box5148_0_gram14_right : Option (Grid 12) := box5148_0_gram14_rightRows.map Grid.ofRows
private theorem box5148_0_gram14_right_eq : splitChild? row5148Orientation.signs box5148_0_gram14_run8 0 0 3 10 (-108920503626352) true = box5148_0_gram14_right := by decide +kernel

private def box5148_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram14_left.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8a38787a3a6838263806350624031432142a8b3a783a7a38787a3a48365a2a632))).map Grid.toRows)
private def box5148_0_gram15_run0 : Option (Grid 12) := box5148_0_gram15_run0Rows.map Grid.ofRows
private theorem box5148_0_gram15_run0_eq : (box5148_0_gram14_left.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8a38787a3a6838263806350624031432142a8b3a783a7a38787a3a48365a2a632)) = box5148_0_gram15_run0 := by decide +kernel

private def box5148_0_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram15_run0.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8a38787a3a68382638063506240314321))).map Grid.toRows)
private def box5148_0_gram15_run8 : Option (Grid 12) := box5148_0_gram15_run8Rows.map Grid.ofRows
private theorem box5148_0_gram15_run8_eq : (box5148_0_gram15_run0.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8a38787a3a68382638063506240314321)) = box5148_0_gram15_run8 := by decide +kernel

private def box5148_0_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram15_run8.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8))).map Grid.toRows)
private def box5148_0_gram15_run16 : Option (Grid 12) := box5148_0_gram15_run16Rows.map Grid.ofRows
private theorem box5148_0_gram15_run16_eq : (box5148_0_gram15_run8.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8)) = box5148_0_gram15_run16 := by decide +kernel

private def box5148_0_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram15_run16.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a2))).map Grid.toRows)
private def box5148_0_gram15_run24 : Option (Grid 12) := box5148_0_gram15_run24Rows.map Grid.ofRows
private theorem box5148_0_gram15_run24_eq : (box5148_0_gram15_run16.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a2)) = box5148_0_gram15_run24 := by decide +kernel

private def box5148_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram15_run24.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b4324031))).map Grid.toRows)
private def box5148_0_gram15_run32 : Option (Grid 12) := box5148_0_gram15_run32Rows.map Grid.ofRows
private theorem box5148_0_gram15_run32_eq : (box5148_0_gram15_run24.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b4324031)) = box5148_0_gram15_run32 := by decide +kernel

private def box5148_0_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram15_run32.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a3))).map Grid.toRows)
private def box5148_0_gram15_run40 : Option (Grid 12) := box5148_0_gram15_run40Rows.map Grid.ofRows
private theorem box5148_0_gram15_run40_eq : (box5148_0_gram15_run32.bind (run row5148Orientation.signs 8 0x80538043504385324031432140215320421054b953a785a3)) = box5148_0_gram15_run40 := by decide +kernel

private def box5148_0_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram15_run40.bind (run row5148Orientation.signs 4 0x8053804350438532))).map Grid.toRows)
private def box5148_0_gram15_run48 : Option (Grid 12) := box5148_0_gram15_run48Rows.map Grid.ofRows
private theorem box5148_0_gram15_run48_eq : (box5148_0_gram15_run40.bind (run row5148Orientation.signs 4 0x8053804350438532)) = box5148_0_gram15_run48 := by decide +kernel

private theorem box5148_0_gram15_run : box5148_0_gram14_left.bind (run row5148Orientation.signs 52 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8a38787a3a6838263806350624031432142a8b3a783a7a38787a3a48365a2a632) = box5148_0_gram15_run48 :=
  run_from_eq row5148Orientation.signs 8 44 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8a38787a3a6838263806350624031432142a8b3a783a7a38787a3a48365a2a632 box5148_0_gram15_run0_eq (run_from_eq row5148Orientation.signs 8 36 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8a38787a3a68382638063506240314321 box5148_0_gram15_run8_eq (run_from_eq row5148Orientation.signs 8 28 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8 box5148_0_gram15_run16_eq (run_from_eq row5148Orientation.signs 8 20 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a2 box5148_0_gram15_run24_eq (run_from_eq row5148Orientation.signs 8 12 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b4324031 box5148_0_gram15_run32_eq (run_from_eq row5148Orientation.signs 8 4 0x80538043504385324031432140215320421054b953a785a3 box5148_0_gram15_run40_eq (box5148_0_gram15_run48_eq))))))

def box5148_0_gram15 : Tree 12 := .close 52 0x80538043504385324031432140215320421054b953a785a375834283508353625062b532b43240314321421042a853a7a38787a3a48385a265a253628062403143217580421042a8a38787a3a6838263806350624031432142a8b3a783a7a38787a3a48365a2a632
private theorem box5148_0_gram15_checked : box5148_0_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box5148_0_gram15_run (by decide +kernel)

private def box5148_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram14_right.bind (run row5148Orientation.signs 3 0x506265a287a3))).map Grid.toRows)
private def box5148_0_gram16_run0 : Option (Grid 12) := box5148_0_gram16_run0Rows.map Grid.ofRows
private theorem box5148_0_gram16_run0_eq : (box5148_0_gram14_right.bind (run row5148Orientation.signs 3 0x506265a287a3)) = box5148_0_gram16_run0 := by decide +kernel

private theorem box5148_0_gram16_run : box5148_0_gram14_right.bind (run row5148Orientation.signs 3 0x506265a287a3) = box5148_0_gram16_run0 :=
  box5148_0_gram16_run0_eq

private def box5148_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram16_run0 0 0 2 10 (180338888924004) false).map Grid.toRows)
private def box5148_0_gram16_left : Option (Grid 12) := box5148_0_gram16_leftRows.map Grid.ofRows
private theorem box5148_0_gram16_left_eq : splitChild? row5148Orientation.signs box5148_0_gram16_run0 0 0 2 10 (180338888924004) false = box5148_0_gram16_left := by decide +kernel

private def box5148_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram16_run0 0 0 2 10 (180338888924004) true).map Grid.toRows)
private def box5148_0_gram16_right : Option (Grid 12) := box5148_0_gram16_rightRows.map Grid.ofRows
private theorem box5148_0_gram16_right_eq : splitChild? row5148Orientation.signs box5148_0_gram16_run0 0 0 2 10 (180338888924004) true = box5148_0_gram16_right := by decide +kernel

private def box5148_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram16_left.bind (run row5148Orientation.signs 6 0x53a753a25362758085a265a2))).map Grid.toRows)
private def box5148_0_gram17_run0 : Option (Grid 12) := box5148_0_gram17_run0Rows.map Grid.ofRows
private theorem box5148_0_gram17_run0_eq : (box5148_0_gram16_left.bind (run row5148Orientation.signs 6 0x53a753a25362758085a265a2)) = box5148_0_gram17_run0 := by decide +kernel

private theorem box5148_0_gram17_run : box5148_0_gram16_left.bind (run row5148Orientation.signs 6 0x53a753a25362758085a265a2) = box5148_0_gram17_run0 :=
  box5148_0_gram17_run0_eq

def box5148_0_gram17 : Tree 12 := .close 6 0x53a753a25362758085a265a2
private theorem box5148_0_gram17_checked : box5148_0_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box5148_0_gram17_run (by decide +kernel)

private def box5148_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram16_right.bind (run row5148Orientation.signs 8 0xa53253a753a25362758085a265a2a652))).map Grid.toRows)
private def box5148_0_gram18_run0 : Option (Grid 12) := box5148_0_gram18_run0Rows.map Grid.ofRows
private theorem box5148_0_gram18_run0_eq : (box5148_0_gram16_right.bind (run row5148Orientation.signs 8 0xa53253a753a25362758085a265a2a652)) = box5148_0_gram18_run0 := by decide +kernel

private theorem box5148_0_gram18_run : box5148_0_gram16_right.bind (run row5148Orientation.signs 8 0xa53253a753a25362758085a265a2a652) = box5148_0_gram18_run0 :=
  box5148_0_gram18_run0_eq

def box5148_0_gram18 : Tree 12 := .close 8 0xa53253a753a25362758085a265a2a652
private theorem box5148_0_gram18_checked : box5148_0_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box5148_0_gram18_run (by decide +kernel)

def box5148_0_gram16 : Tree 12 := .split 3 0x506265a287a3 2 10 (180338888924004) box5148_0_gram17 box5148_0_gram18
private theorem box5148_0_gram16_checked : box5148_0_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box5148_0_gram16_run box5148_0_gram16_left_eq box5148_0_gram16_right_eq box5148_0_gram17_checked box5148_0_gram18_checked

def box5148_0_gram14 : Tree 12 := .split 14 0x4210213032616130213085a280626032326161308263603232612130 3 10 (-108920503626352) box5148_0_gram15 box5148_0_gram16
private theorem box5148_0_gram14_checked : box5148_0_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box5148_0_gram14_run box5148_0_gram14_left_eq box5148_0_gram14_right_eq box5148_0_gram15_checked box5148_0_gram16_checked

private def box5148_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram13_right.bind (run row5148Orientation.signs 8 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210321040314321213042104381321042a882638162213032108263213032102130))).map Grid.toRows)
private def box5148_0_gram19_run0 : Option (Grid 12) := box5148_0_gram19_run0Rows.map Grid.ofRows
private theorem box5148_0_gram19_run0_eq : (box5148_0_gram13_right.bind (run row5148Orientation.signs 8 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210321040314321213042104381321042a882638162213032108263213032102130)) = box5148_0_gram19_run0 := by decide +kernel

private def box5148_0_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram19_run0.bind (run row5148Orientation.signs 8 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210321040314321213042104381321042a8))).map Grid.toRows)
private def box5148_0_gram19_run8 : Option (Grid 12) := box5148_0_gram19_run8Rows.map Grid.ofRows
private theorem box5148_0_gram19_run8_eq : (box5148_0_gram19_run0.bind (run row5148Orientation.signs 8 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210321040314321213042104381321042a8)) = box5148_0_gram19_run8 := by decide +kernel

private def box5148_0_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram19_run8.bind (run row5148Orientation.signs 8 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210))).map Grid.toRows)
private def box5148_0_gram19_run16 : Option (Grid 12) := box5148_0_gram19_run16Rows.map Grid.ofRows
private theorem box5148_0_gram19_run16_eq : (box5148_0_gram19_run8.bind (run row5148Orientation.signs 8 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210)) = box5148_0_gram19_run16 := by decide +kernel

private def box5148_0_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram19_run16.bind (run row5148Orientation.signs 8 0x403143214230816240314321423060324031432142304031))).map Grid.toRows)
private def box5148_0_gram19_run24 : Option (Grid 12) := box5148_0_gram19_run24Rows.map Grid.ofRows
private theorem box5148_0_gram19_run24_eq : (box5148_0_gram19_run16.bind (run row5148Orientation.signs 8 0x403143214230816240314321423060324031432142304031)) = box5148_0_gram19_run24 := by decide +kernel

private def box5148_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram19_run24.bind (run row5148Orientation.signs 4 0x4031432142308162))).map Grid.toRows)
private def box5148_0_gram19_run32 : Option (Grid 12) := box5148_0_gram19_run32Rows.map Grid.ofRows
private theorem box5148_0_gram19_run32_eq : (box5148_0_gram19_run24.bind (run row5148Orientation.signs 4 0x4031432142308162)) = box5148_0_gram19_run32 := by decide +kernel

private theorem box5148_0_gram19_run : box5148_0_gram13_right.bind (run row5148Orientation.signs 36 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210321040314321213042104381321042a882638162213032108263213032102130) = box5148_0_gram19_run32 :=
  run_from_eq row5148Orientation.signs 8 28 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210321040314321213042104381321042a882638162213032108263213032102130 box5148_0_gram19_run0_eq (run_from_eq row5148Orientation.signs 8 20 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210321040314321213042104381321042a8 box5148_0_gram19_run8_eq (run_from_eq row5148Orientation.signs 8 12 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210 box5148_0_gram19_run16_eq (run_from_eq row5148Orientation.signs 8 4 0x403143214230816240314321423060324031432142304031 box5148_0_gram19_run24_eq (box5148_0_gram19_run32_eq))))

private def box5148_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram19_run32 0 0 3 10 (-108920503626352) false).map Grid.toRows)
private def box5148_0_gram19_left : Option (Grid 12) := box5148_0_gram19_leftRows.map Grid.ofRows
private theorem box5148_0_gram19_left_eq : splitChild? row5148Orientation.signs box5148_0_gram19_run32 0 0 3 10 (-108920503626352) false = box5148_0_gram19_left := by decide +kernel

private def box5148_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram19_run32 0 0 3 10 (-108920503626352) true).map Grid.toRows)
private def box5148_0_gram19_right : Option (Grid 12) := box5148_0_gram19_rightRows.map Grid.ofRows
private theorem box5148_0_gram19_right_eq : splitChild? row5148Orientation.signs box5148_0_gram19_run32 0 0 3 10 (-108920503626352) true = box5148_0_gram19_right := by decide +kernel

private def box5148_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram19_left.bind (run row5148Orientation.signs 8 0x3210218442838243814381628241324143214230428340314321423042a8a48382634031432142a883a7a483))).map Grid.toRows)
private def box5148_0_gram20_run0 : Option (Grid 12) := box5148_0_gram20_run0Rows.map Grid.ofRows
private theorem box5148_0_gram20_run0_eq : (box5148_0_gram19_left.bind (run row5148Orientation.signs 8 0x3210218442838243814381628241324143214230428340314321423042a8a48382634031432142a883a7a483)) = box5148_0_gram20_run0 := by decide +kernel

private def box5148_0_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram20_run0.bind (run row5148Orientation.signs 8 0x32102184428382438143816282413241432142304283403143214230))).map Grid.toRows)
private def box5148_0_gram20_run8 : Option (Grid 12) := box5148_0_gram20_run8Rows.map Grid.ofRows
private theorem box5148_0_gram20_run8_eq : (box5148_0_gram20_run0.bind (run row5148Orientation.signs 8 0x32102184428382438143816282413241432142304283403143214230)) = box5148_0_gram20_run8 := by decide +kernel

private def box5148_0_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram20_run8.bind (run row5148Orientation.signs 6 0x321021844283824381438162))).map Grid.toRows)
private def box5148_0_gram20_run16 : Option (Grid 12) := box5148_0_gram20_run16Rows.map Grid.ofRows
private theorem box5148_0_gram20_run16_eq : (box5148_0_gram20_run8.bind (run row5148Orientation.signs 6 0x321021844283824381438162)) = box5148_0_gram20_run16 := by decide +kernel

private theorem box5148_0_gram20_run : box5148_0_gram19_left.bind (run row5148Orientation.signs 22 0x3210218442838243814381628241324143214230428340314321423042a8a48382634031432142a883a7a483) = box5148_0_gram20_run16 :=
  run_from_eq row5148Orientation.signs 8 14 0x3210218442838243814381628241324143214230428340314321423042a8a48382634031432142a883a7a483 box5148_0_gram20_run0_eq (run_from_eq row5148Orientation.signs 8 6 0x32102184428382438143816282413241432142304283403143214230 box5148_0_gram20_run8_eq (box5148_0_gram20_run16_eq))

def box5148_0_gram20 : Tree 12 := .close 22 0x3210218442838243814381628241324143214230428340314321423042a8a48382634031432142a883a7a483
private theorem box5148_0_gram20_checked : box5148_0_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box5148_0_gram20_run (by decide +kernel)

private def box5148_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram19_right.bind (run row5148Orientation.signs 8 0x80323281824180414031438083404230428340838143804383628162806282414031432142304283824381438162824140314321423042a8a483814340314321423042a8a483403143214230))).map Grid.toRows)
private def box5148_0_gram21_run0 : Option (Grid 12) := box5148_0_gram21_run0Rows.map Grid.ofRows
private theorem box5148_0_gram21_run0_eq : (box5148_0_gram19_right.bind (run row5148Orientation.signs 8 0x80323281824180414031438083404230428340838143804383628162806282414031432142304283824381438162824140314321423042a8a483814340314321423042a8a483403143214230)) = box5148_0_gram21_run0 := by decide +kernel

private def box5148_0_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram21_run0.bind (run row5148Orientation.signs 8 0x80323281824180414031438083404230428340838143804383628162806282414031432142304283824381438162824140314321423042a8a4838143))).map Grid.toRows)
private def box5148_0_gram21_run8 : Option (Grid 12) := box5148_0_gram21_run8Rows.map Grid.ofRows
private theorem box5148_0_gram21_run8_eq : (box5148_0_gram21_run0.bind (run row5148Orientation.signs 8 0x80323281824180414031438083404230428340838143804383628162806282414031432142304283824381438162824140314321423042a8a4838143)) = box5148_0_gram21_run8 := by decide +kernel

private def box5148_0_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram21_run8.bind (run row5148Orientation.signs 8 0x8032328182418041403143808340423042834083814380438362816280628241403143214230428382438143))).map Grid.toRows)
private def box5148_0_gram21_run16 : Option (Grid 12) := box5148_0_gram21_run16Rows.map Grid.ofRows
private theorem box5148_0_gram21_run16_eq : (box5148_0_gram21_run8.bind (run row5148Orientation.signs 8 0x8032328182418041403143808340423042834083814380438362816280628241403143214230428382438143)) = box5148_0_gram21_run16 := by decide +kernel

private def box5148_0_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram21_run16.bind (run row5148Orientation.signs 8 0x80323281824180414031438083404230428340838143804383628162))).map Grid.toRows)
private def box5148_0_gram21_run24 : Option (Grid 12) := box5148_0_gram21_run24Rows.map Grid.ofRows
private theorem box5148_0_gram21_run24_eq : (box5148_0_gram21_run16.bind (run row5148Orientation.signs 8 0x80323281824180414031438083404230428340838143804383628162)) = box5148_0_gram21_run24 := by decide +kernel

private def box5148_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram21_run24.bind (run row5148Orientation.signs 6 0x803232818241804140314380))).map Grid.toRows)
private def box5148_0_gram21_run32 : Option (Grid 12) := box5148_0_gram21_run32Rows.map Grid.ofRows
private theorem box5148_0_gram21_run32_eq : (box5148_0_gram21_run24.bind (run row5148Orientation.signs 6 0x803232818241804140314380)) = box5148_0_gram21_run32 := by decide +kernel

private theorem box5148_0_gram21_run : box5148_0_gram19_right.bind (run row5148Orientation.signs 38 0x80323281824180414031438083404230428340838143804383628162806282414031432142304283824381438162824140314321423042a8a483814340314321423042a8a483403143214230) = box5148_0_gram21_run32 :=
  run_from_eq row5148Orientation.signs 8 30 0x80323281824180414031438083404230428340838143804383628162806282414031432142304283824381438162824140314321423042a8a483814340314321423042a8a483403143214230 box5148_0_gram21_run0_eq (run_from_eq row5148Orientation.signs 8 22 0x80323281824180414031438083404230428340838143804383628162806282414031432142304283824381438162824140314321423042a8a4838143 box5148_0_gram21_run8_eq (run_from_eq row5148Orientation.signs 8 14 0x8032328182418041403143808340423042834083814380438362816280628241403143214230428382438143 box5148_0_gram21_run16_eq (run_from_eq row5148Orientation.signs 8 6 0x80323281824180414031438083404230428340838143804383628162 box5148_0_gram21_run24_eq (box5148_0_gram21_run32_eq))))

def box5148_0_gram21 : Tree 12 := .close 38 0x80323281824180414031438083404230428340838143804383628162806282414031432142304283824381438162824140314321423042a8a483814340314321423042a8a483403143214230
private theorem box5148_0_gram21_checked : box5148_0_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box5148_0_gram21_run (by decide +kernel)

def box5148_0_gram19 : Tree 12 := .split 36 0x4031432142308162403143214230603240314321423040314321421042a882634031432121304210321040314321213042104381321042a882638162213032108263213032102130 3 10 (-108920503626352) box5148_0_gram20 box5148_0_gram21
private theorem box5148_0_gram19_checked : box5148_0_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box5148_0_gram19_run box5148_0_gram19_left_eq box5148_0_gram19_right_eq box5148_0_gram20_checked box5148_0_gram21_checked

def box5148_0_gram13 : Tree 12 := .split 1 0xa652 2 3 (76634094968796) box5148_0_gram14 box5148_0_gram19
private theorem box5148_0_gram13_checked : box5148_0_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_0_gram13_run box5148_0_gram13_left_eq box5148_0_gram13_right_eq box5148_0_gram14_checked box5148_0_gram19_checked

def box5148_0_gram9 : Tree 12 := .split 7 0xa38787a3a683a38787a3a387a483 2 10 (156520458802562) box5148_0_gram10 box5148_0_gram13
private theorem box5148_0_gram9_checked : box5148_0_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_0_gram9_run box5148_0_gram9_left_eq box5148_0_gram9_right_eq box5148_0_gram10_checked box5148_0_gram13_checked

private def box5148_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_0_gram22_run0 : Option (Grid 12) := box5148_0_gram22_run0Rows.map Grid.ofRows
private theorem box5148_0_gram22_run0_eq : (box5148_0_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_0_gram22_run0 := by decide +kernel

private theorem box5148_0_gram22_run : box5148_0_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_0_gram22_run0 :=
  box5148_0_gram22_run0_eq

private def box5148_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram22_run0 0 0 2 10 (156520458802562) false).map Grid.toRows)
private def box5148_0_gram22_left : Option (Grid 12) := box5148_0_gram22_leftRows.map Grid.ofRows
private theorem box5148_0_gram22_left_eq : splitChild? row5148Orientation.signs box5148_0_gram22_run0 0 0 2 10 (156520458802562) false = box5148_0_gram22_left := by decide +kernel

private def box5148_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram22_run0 0 0 2 10 (156520458802562) true).map Grid.toRows)
private def box5148_0_gram22_right : Option (Grid 12) := box5148_0_gram22_rightRows.map Grid.ofRows
private theorem box5148_0_gram22_right_eq : splitChild? row5148Orientation.signs box5148_0_gram22_run0 0 0 2 10 (156520458802562) true = box5148_0_gram22_right := by decide +kernel

private def box5148_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram22_left.bind (run row5148Orientation.signs 7 0x42a8a431a130a162a062a6b2ba32))).map Grid.toRows)
private def box5148_0_gram23_run0 : Option (Grid 12) := box5148_0_gram23_run0Rows.map Grid.ofRows
private theorem box5148_0_gram23_run0_eq : (box5148_0_gram22_left.bind (run row5148Orientation.signs 7 0x42a8a431a130a162a062a6b2ba32)) = box5148_0_gram23_run0 := by decide +kernel

private theorem box5148_0_gram23_run : box5148_0_gram22_left.bind (run row5148Orientation.signs 7 0x42a8a431a130a162a062a6b2ba32) = box5148_0_gram23_run0 :=
  box5148_0_gram23_run0_eq

private def box5148_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram23_run0 0 0 2 3 (76634094968796) false).map Grid.toRows)
private def box5148_0_gram23_left : Option (Grid 12) := box5148_0_gram23_leftRows.map Grid.ofRows
private theorem box5148_0_gram23_left_eq : splitChild? row5148Orientation.signs box5148_0_gram23_run0 0 0 2 3 (76634094968796) false = box5148_0_gram23_left := by decide +kernel

private def box5148_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram23_run0 0 0 2 3 (76634094968796) true).map Grid.toRows)
private def box5148_0_gram23_right : Option (Grid 12) := box5148_0_gram23_rightRows.map Grid.ofRows
private theorem box5148_0_gram23_right_eq : splitChild? row5148Orientation.signs box5148_0_gram23_run0 0 0 2 3 (76634094968796) true = box5148_0_gram23_right := by decide +kernel

private def box5148_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram23_left.bind (run row5148Orientation.signs 8 0x208482a342a3a483a283826343212130))).map Grid.toRows)
private def box5148_0_gram24_run0 : Option (Grid 12) := box5148_0_gram24_run0Rows.map Grid.ofRows
private theorem box5148_0_gram24_run0_eq : (box5148_0_gram23_left.bind (run row5148Orientation.signs 8 0x208482a342a3a483a283826343212130)) = box5148_0_gram24_run0 := by decide +kernel

private theorem box5148_0_gram24_run : box5148_0_gram23_left.bind (run row5148Orientation.signs 8 0x208482a342a3a483a283826343212130) = box5148_0_gram24_run0 :=
  box5148_0_gram24_run0_eq

def box5148_0_gram24 : Tree 12 := .close 8 0x208482a342a3a483a283826343212130
private theorem box5148_0_gram24_checked : box5148_0_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box5148_0_gram24_run (by decide +kernel)

private def box5148_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram23_right.bind (run row5148Orientation.signs 8 0xb0a7b0a6ba86b063ba32b832a632a0326032a6303210a03260322130))).map Grid.toRows)
private def box5148_0_gram25_run0 : Option (Grid 12) := box5148_0_gram25_run0Rows.map Grid.ofRows
private theorem box5148_0_gram25_run0_eq : (box5148_0_gram23_right.bind (run row5148Orientation.signs 8 0xb0a7b0a6ba86b063ba32b832a632a0326032a6303210a03260322130)) = box5148_0_gram25_run0 := by decide +kernel

private def box5148_0_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram25_run0.bind (run row5148Orientation.signs 6 0xb0a7b0a6ba86b063ba32b832))).map Grid.toRows)
private def box5148_0_gram25_run8 : Option (Grid 12) := box5148_0_gram25_run8Rows.map Grid.ofRows
private theorem box5148_0_gram25_run8_eq : (box5148_0_gram25_run0.bind (run row5148Orientation.signs 6 0xb0a7b0a6ba86b063ba32b832)) = box5148_0_gram25_run8 := by decide +kernel

private theorem box5148_0_gram25_run : box5148_0_gram23_right.bind (run row5148Orientation.signs 14 0xb0a7b0a6ba86b063ba32b832a632a0326032a6303210a03260322130) = box5148_0_gram25_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0xb0a7b0a6ba86b063ba32b832a632a0326032a6303210a03260322130 box5148_0_gram25_run0_eq (box5148_0_gram25_run8_eq)

def box5148_0_gram25 : Tree 12 := .close 14 0xb0a7b0a6ba86b063ba32b832a632a0326032a6303210a03260322130
private theorem box5148_0_gram25_checked : box5148_0_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box5148_0_gram25_run (by decide +kernel)

def box5148_0_gram23 : Tree 12 := .split 7 0x42a8a431a130a162a062a6b2ba32 2 3 (76634094968796) box5148_0_gram24 box5148_0_gram25
private theorem box5148_0_gram23_checked : box5148_0_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box5148_0_gram23_run box5148_0_gram23_left_eq box5148_0_gram23_right_eq box5148_0_gram24_checked box5148_0_gram25_checked

private def box5148_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram22_right.bind (run row5148Orientation.signs 2 0x65a2a652))).map Grid.toRows)
private def box5148_0_gram26_run0 : Option (Grid 12) := box5148_0_gram26_run0Rows.map Grid.ofRows
private theorem box5148_0_gram26_run0_eq : (box5148_0_gram22_right.bind (run row5148Orientation.signs 2 0x65a2a652)) = box5148_0_gram26_run0 := by decide +kernel

private theorem box5148_0_gram26_run : box5148_0_gram22_right.bind (run row5148Orientation.signs 2 0x65a2a652) = box5148_0_gram26_run0 :=
  box5148_0_gram26_run0_eq

private def box5148_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram26_run0 0 0 2 3 (76634094968796) false).map Grid.toRows)
private def box5148_0_gram26_left : Option (Grid 12) := box5148_0_gram26_leftRows.map Grid.ofRows
private theorem box5148_0_gram26_left_eq : splitChild? row5148Orientation.signs box5148_0_gram26_run0 0 0 2 3 (76634094968796) false = box5148_0_gram26_left := by decide +kernel

private def box5148_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram26_run0 0 0 2 3 (76634094968796) true).map Grid.toRows)
private def box5148_0_gram26_right : Option (Grid 12) := box5148_0_gram26_rightRows.map Grid.ofRows
private theorem box5148_0_gram26_right_eq : splitChild? row5148Orientation.signs box5148_0_gram26_run0 0 0 2 3 (76634094968796) true = box5148_0_gram26_right := by decide +kernel

private def box5148_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram26_left.bind (run row5148Orientation.signs 4 0x326121308263b362))).map Grid.toRows)
private def box5148_0_gram27_run0 : Option (Grid 12) := box5148_0_gram27_run0Rows.map Grid.ofRows
private theorem box5148_0_gram27_run0_eq : (box5148_0_gram26_left.bind (run row5148Orientation.signs 4 0x326121308263b362)) = box5148_0_gram27_run0 := by decide +kernel

private theorem box5148_0_gram27_run : box5148_0_gram26_left.bind (run row5148Orientation.signs 4 0x326121308263b362) = box5148_0_gram27_run0 :=
  box5148_0_gram27_run0_eq

private def box5148_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram27_run0 0 0 3 10 (-46063170854445) false).map Grid.toRows)
private def box5148_0_gram27_left : Option (Grid 12) := box5148_0_gram27_leftRows.map Grid.ofRows
private theorem box5148_0_gram27_left_eq : splitChild? row5148Orientation.signs box5148_0_gram27_run0 0 0 3 10 (-46063170854445) false = box5148_0_gram27_left := by decide +kernel

private def box5148_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram27_run0 0 0 3 10 (-46063170854445) true).map Grid.toRows)
private def box5148_0_gram27_right : Option (Grid 12) := box5148_0_gram27_rightRows.map Grid.ofRows
private theorem box5148_0_gram27_right_eq : splitChild? row5148Orientation.signs box5148_0_gram27_run0 0 0 3 10 (-46063170854445) true = box5148_0_gram27_right := by decide +kernel

private def box5148_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram27_left.bind (run row5148Orientation.signs 8 0xba83b362ba32b83282baa3b7b3a783b632b6b286b8a3ba32b832b3a7ba32))).map Grid.toRows)
private def box5148_0_gram28_run0 : Option (Grid 12) := box5148_0_gram28_run0Rows.map Grid.ofRows
private theorem box5148_0_gram28_run0_eq : (box5148_0_gram27_left.bind (run row5148Orientation.signs 8 0xba83b362ba32b83282baa3b7b3a783b632b6b286b8a3ba32b832b3a7ba32)) = box5148_0_gram28_run0 := by decide +kernel

private def box5148_0_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram28_run0.bind (run row5148Orientation.signs 7 0xba83b362ba32b83282baa3b7b3a7))).map Grid.toRows)
private def box5148_0_gram28_run8 : Option (Grid 12) := box5148_0_gram28_run8Rows.map Grid.ofRows
private theorem box5148_0_gram28_run8_eq : (box5148_0_gram28_run0.bind (run row5148Orientation.signs 7 0xba83b362ba32b83282baa3b7b3a7)) = box5148_0_gram28_run8 := by decide +kernel

private theorem box5148_0_gram28_run : box5148_0_gram27_left.bind (run row5148Orientation.signs 15 0xba83b362ba32b83282baa3b7b3a783b632b6b286b8a3ba32b832b3a7ba32) = box5148_0_gram28_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0xba83b362ba32b83282baa3b7b3a783b632b6b286b8a3ba32b832b3a7ba32 box5148_0_gram28_run0_eq (box5148_0_gram28_run8_eq)

def box5148_0_gram28 : Tree 12 := .close 15 0xba83b362ba32b83282baa3b7b3a783b632b6b286b8a3ba32b832b3a7ba32
private theorem box5148_0_gram28_checked : box5148_0_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box5148_0_gram28_run (by decide +kernel)

private def box5148_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram27_right.bind (run row5148Orientation.signs 2 0x328682a3))).map Grid.toRows)
private def box5148_0_gram29_run0 : Option (Grid 12) := box5148_0_gram29_run0Rows.map Grid.ofRows
private theorem box5148_0_gram29_run0_eq : (box5148_0_gram27_right.bind (run row5148Orientation.signs 2 0x328682a3)) = box5148_0_gram29_run0 := by decide +kernel

private theorem box5148_0_gram29_run : box5148_0_gram27_right.bind (run row5148Orientation.signs 2 0x328682a3) = box5148_0_gram29_run0 :=
  box5148_0_gram29_run0_eq

def box5148_0_gram29 : Tree 12 := .close 2 0x328682a3
private theorem box5148_0_gram29_checked : box5148_0_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box5148_0_gram29_run (by decide +kernel)

def box5148_0_gram27 : Tree 12 := .split 4 0x326121308263b362 3 10 (-46063170854445) box5148_0_gram28 box5148_0_gram29
private theorem box5148_0_gram27_checked : box5148_0_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram26_left = true :=
  Tree.checkToFrom_split_eq box5148_0_gram27_run box5148_0_gram27_left_eq box5148_0_gram27_right_eq box5148_0_gram28_checked box5148_0_gram29_checked

private def box5148_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram26_right.bind (run row5148Orientation.signs 8 0x806260324381816240312130532032108263b063b36250626132603243812130321081626132213032108263213032102130))).map Grid.toRows)
private def box5148_0_gram30_run0 : Option (Grid 12) := box5148_0_gram30_run0Rows.map Grid.ofRows
private theorem box5148_0_gram30_run0_eq : (box5148_0_gram26_right.bind (run row5148Orientation.signs 8 0x806260324381816240312130532032108263b063b36250626132603243812130321081626132213032108263213032102130)) = box5148_0_gram30_run0 := by decide +kernel

private def box5148_0_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram30_run0.bind (run row5148Orientation.signs 8 0x806260324381816240312130532032108263b063b362506261326032438121303210))).map Grid.toRows)
private def box5148_0_gram30_run8 : Option (Grid 12) := box5148_0_gram30_run8Rows.map Grid.ofRows
private theorem box5148_0_gram30_run8_eq : (box5148_0_gram30_run0.bind (run row5148Orientation.signs 8 0x806260324381816240312130532032108263b063b362506261326032438121303210)) = box5148_0_gram30_run8 := by decide +kernel

private def box5148_0_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram30_run8.bind (run row5148Orientation.signs 8 0x806260324381816240312130532032108263))).map Grid.toRows)
private def box5148_0_gram30_run16 : Option (Grid 12) := box5148_0_gram30_run16Rows.map Grid.ofRows
private theorem box5148_0_gram30_run16_eq : (box5148_0_gram30_run8.bind (run row5148Orientation.signs 8 0x806260324381816240312130532032108263)) = box5148_0_gram30_run16 := by decide +kernel

private def box5148_0_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram30_run16.bind (run row5148Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5148_0_gram30_run24 : Option (Grid 12) := box5148_0_gram30_run24Rows.map Grid.ofRows
private theorem box5148_0_gram30_run24_eq : (box5148_0_gram30_run16.bind (run row5148Orientation.signs 1 0x8062)) = box5148_0_gram30_run24 := by decide +kernel

private theorem box5148_0_gram30_run : box5148_0_gram26_right.bind (run row5148Orientation.signs 25 0x806260324381816240312130532032108263b063b36250626132603243812130321081626132213032108263213032102130) = box5148_0_gram30_run24 :=
  run_from_eq row5148Orientation.signs 8 17 0x806260324381816240312130532032108263b063b36250626132603243812130321081626132213032108263213032102130 box5148_0_gram30_run0_eq (run_from_eq row5148Orientation.signs 8 9 0x806260324381816240312130532032108263b063b362506261326032438121303210 box5148_0_gram30_run8_eq (run_from_eq row5148Orientation.signs 8 1 0x806260324381816240312130532032108263 box5148_0_gram30_run16_eq (box5148_0_gram30_run24_eq)))

private def box5148_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram30_run24 0 0 3 10 (-46063170854445) false).map Grid.toRows)
private def box5148_0_gram30_left : Option (Grid 12) := box5148_0_gram30_leftRows.map Grid.ofRows
private theorem box5148_0_gram30_left_eq : splitChild? row5148Orientation.signs box5148_0_gram30_run24 0 0 3 10 (-46063170854445) false = box5148_0_gram30_left := by decide +kernel

private def box5148_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram30_run24 0 0 3 10 (-46063170854445) true).map Grid.toRows)
private def box5148_0_gram30_right : Option (Grid 12) := box5148_0_gram30_rightRows.map Grid.ofRows
private theorem box5148_0_gram30_right_eq : splitChild? row5148Orientation.signs box5148_0_gram30_run24 0 0 3 10 (-46063170854445) true = box5148_0_gram30_right := by decide +kernel

private def box5148_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram30_left.bind (run row5148Orientation.signs 2 0x87a3ba73))).map Grid.toRows)
private def box5148_0_gram31_run0 : Option (Grid 12) := box5148_0_gram31_run0Rows.map Grid.ofRows
private theorem box5148_0_gram31_run0_eq : (box5148_0_gram30_left.bind (run row5148Orientation.signs 2 0x87a3ba73)) = box5148_0_gram31_run0 := by decide +kernel

private theorem box5148_0_gram31_run : box5148_0_gram30_left.bind (run row5148Orientation.signs 2 0x87a3ba73) = box5148_0_gram31_run0 :=
  box5148_0_gram31_run0_eq

private def box5148_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram31_run0 0 0 2 10 (180338888924004) false).map Grid.toRows)
private def box5148_0_gram31_left : Option (Grid 12) := box5148_0_gram31_leftRows.map Grid.ofRows
private theorem box5148_0_gram31_left_eq : splitChild? row5148Orientation.signs box5148_0_gram31_run0 0 0 2 10 (180338888924004) false = box5148_0_gram31_left := by decide +kernel

private def box5148_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_0_gram31_run0 0 0 2 10 (180338888924004) true).map Grid.toRows)
private def box5148_0_gram31_right : Option (Grid 12) := box5148_0_gram31_rightRows.map Grid.ofRows
private theorem box5148_0_gram31_right_eq : splitChild? row5148Orientation.signs box5148_0_gram31_run0 0 0 2 10 (180338888924004) true = box5148_0_gram31_right := by decide +kernel

private def box5148_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram31_left.bind (run row5148Orientation.signs 8 0xb832b8a0b3a7b0a782a3a062ba32a632))).map Grid.toRows)
private def box5148_0_gram32_run0 : Option (Grid 12) := box5148_0_gram32_run0Rows.map Grid.ofRows
private theorem box5148_0_gram32_run0_eq : (box5148_0_gram31_left.bind (run row5148Orientation.signs 8 0xb832b8a0b3a7b0a782a3a062ba32a632)) = box5148_0_gram32_run0 := by decide +kernel

private theorem box5148_0_gram32_run : box5148_0_gram31_left.bind (run row5148Orientation.signs 8 0xb832b8a0b3a7b0a782a3a062ba32a632) = box5148_0_gram32_run0 :=
  box5148_0_gram32_run0_eq

def box5148_0_gram32 : Tree 12 := .close 8 0xb832b8a0b3a7b0a782a3a062ba32a632
private theorem box5148_0_gram32_checked : box5148_0_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box5148_0_gram32_run (by decide +kernel)

private def box5148_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram31_right.bind (run row5148Orientation.signs 8 0x53a7758353a2a35253a785a353a25362758085a385a265a2a652))).map Grid.toRows)
private def box5148_0_gram33_run0 : Option (Grid 12) := box5148_0_gram33_run0Rows.map Grid.ofRows
private theorem box5148_0_gram33_run0_eq : (box5148_0_gram31_right.bind (run row5148Orientation.signs 8 0x53a7758353a2a35253a785a353a25362758085a385a265a2a652)) = box5148_0_gram33_run0 := by decide +kernel

private def box5148_0_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram33_run0.bind (run row5148Orientation.signs 5 0x53a7758353a2a35253a7))).map Grid.toRows)
private def box5148_0_gram33_run8 : Option (Grid 12) := box5148_0_gram33_run8Rows.map Grid.ofRows
private theorem box5148_0_gram33_run8_eq : (box5148_0_gram33_run0.bind (run row5148Orientation.signs 5 0x53a7758353a2a35253a7)) = box5148_0_gram33_run8 := by decide +kernel

private theorem box5148_0_gram33_run : box5148_0_gram31_right.bind (run row5148Orientation.signs 13 0x53a7758353a2a35253a785a353a25362758085a385a265a2a652) = box5148_0_gram33_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x53a7758353a2a35253a785a353a25362758085a385a265a2a652 box5148_0_gram33_run0_eq (box5148_0_gram33_run8_eq)

def box5148_0_gram33 : Tree 12 := .close 13 0x53a7758353a2a35253a785a353a25362758085a385a265a2a652
private theorem box5148_0_gram33_checked : box5148_0_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram31_right = true :=
  Tree.checkToFrom_close_eq box5148_0_gram33_run (by decide +kernel)

def box5148_0_gram31 : Tree 12 := .split 2 0x87a3ba73 2 10 (180338888924004) box5148_0_gram32 box5148_0_gram33
private theorem box5148_0_gram31_checked : box5148_0_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box5148_0_gram31_run box5148_0_gram31_left_eq box5148_0_gram31_right_eq box5148_0_gram32_checked box5148_0_gram33_checked

private def box5148_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram30_right.bind (run row5148Orientation.signs 8 0x3120328442a3a48382434321423042a8a4834031432142a8a4834210))).map Grid.toRows)
private def box5148_0_gram34_run0 : Option (Grid 12) := box5148_0_gram34_run0Rows.map Grid.ofRows
private theorem box5148_0_gram34_run0_eq : (box5148_0_gram30_right.bind (run row5148Orientation.signs 8 0x3120328442a3a48382434321423042a8a4834031432142a8a4834210)) = box5148_0_gram34_run0 := by decide +kernel

private def box5148_0_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_0_gram34_run0.bind (run row5148Orientation.signs 6 0x3120328442a3a48382434321))).map Grid.toRows)
private def box5148_0_gram34_run8 : Option (Grid 12) := box5148_0_gram34_run8Rows.map Grid.ofRows
private theorem box5148_0_gram34_run8_eq : (box5148_0_gram34_run0.bind (run row5148Orientation.signs 6 0x3120328442a3a48382434321)) = box5148_0_gram34_run8 := by decide +kernel

private theorem box5148_0_gram34_run : box5148_0_gram30_right.bind (run row5148Orientation.signs 14 0x3120328442a3a48382434321423042a8a4834031432142a8a4834210) = box5148_0_gram34_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x3120328442a3a48382434321423042a8a4834031432142a8a4834210 box5148_0_gram34_run0_eq (box5148_0_gram34_run8_eq)

def box5148_0_gram34 : Tree 12 := .close 14 0x3120328442a3a48382434321423042a8a4834031432142a8a4834210
private theorem box5148_0_gram34_checked : box5148_0_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box5148_0_gram34_run (by decide +kernel)

def box5148_0_gram30 : Tree 12 := .split 25 0x806260324381816240312130532032108263b063b36250626132603243812130321081626132213032108263213032102130 3 10 (-46063170854445) box5148_0_gram31 box5148_0_gram34
private theorem box5148_0_gram30_checked : box5148_0_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box5148_0_gram30_run box5148_0_gram30_left_eq box5148_0_gram30_right_eq box5148_0_gram31_checked box5148_0_gram34_checked

def box5148_0_gram26 : Tree 12 := .split 2 0x65a2a652 2 3 (76634094968796) box5148_0_gram27 box5148_0_gram30
private theorem box5148_0_gram26_checked : box5148_0_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram22_right = true :=
  Tree.checkToFrom_split_eq box5148_0_gram26_run box5148_0_gram26_left_eq box5148_0_gram26_right_eq box5148_0_gram27_checked box5148_0_gram30_checked

def box5148_0_gram22 : Tree 12 := .split 2 0x53a7a073 2 10 (156520458802562) box5148_0_gram23 box5148_0_gram26
private theorem box5148_0_gram22_checked : box5148_0_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_0_gram22_run box5148_0_gram22_left_eq box5148_0_gram22_right_eq box5148_0_gram23_checked box5148_0_gram26_checked

def box5148_0_gram8 : Tree 12 := .split 10 0x42103210826321303210b3626032326121303210 3 10 (-78516463634980) box5148_0_gram9 box5148_0_gram22
private theorem box5148_0_gram8_checked : box5148_0_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_0_gram8_run box5148_0_gram8_left_eq box5148_0_gram8_right_eq box5148_0_gram9_checked box5148_0_gram22_checked

def box5148_0_gram0 : Tree 12 := .split 10 0x21303261403121303210a1634381326121303210 2 10 (108883598559678) box5148_0_gram1 box5148_0_gram8
private theorem box5148_0_gram0_checked : box5148_0_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_0_start = true :=
  Tree.checkToFrom_split_eq box5148_0_gram0_run box5148_0_gram0_left_eq box5148_0_gram0_right_eq box5148_0_gram1_checked box5148_0_gram8_checked

def box5148_0 : CoherenceTree 12 := .box box5148_0_gram0

theorem box5148_0_checked : box5148_0.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box5148_0_gram0)
    box5148_0_start_eq box5148_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
