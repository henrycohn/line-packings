module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5148_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box5148_6_start : Option (Grid 12) := box5148_6_startRows.map Grid.ofRows
private theorem box5148_6_start_eq : (some (angleStart row5148Pattern row5148Cuts (206004498580110, 206373934487043))) = box5148_6_start := by decide +kernel

private def box5148_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_start.bind (run row5148Orientation.signs 5 0x326121303210a4834381))).map Grid.toRows)
private def box5148_6_gram0_run0 : Option (Grid 12) := box5148_6_gram0_run0Rows.map Grid.ofRows
private theorem box5148_6_gram0_run0_eq : (box5148_6_start.bind (run row5148Orientation.signs 5 0x326121303210a4834381)) = box5148_6_gram0_run0 := by decide +kernel

private theorem box5148_6_gram0_run : box5148_6_start.bind (run row5148Orientation.signs 5 0x326121303210a4834381) = box5148_6_gram0_run0 :=
  box5148_6_gram0_run0_eq

private def box5148_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram0_run0 0 0 2 10 (113219021286510) false).map Grid.toRows)
private def box5148_6_gram0_left : Option (Grid 12) := box5148_6_gram0_leftRows.map Grid.ofRows
private theorem box5148_6_gram0_left_eq : splitChild? row5148Orientation.signs box5148_6_gram0_run0 0 0 2 10 (113219021286510) false = box5148_6_gram0_left := by decide +kernel

private def box5148_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram0_run0 0 0 2 10 (113219021286510) true).map Grid.toRows)
private def box5148_6_gram0_right : Option (Grid 12) := box5148_6_gram0_rightRows.map Grid.ofRows
private theorem box5148_6_gram0_right_eq : splitChild? row5148Orientation.signs box5148_6_gram0_run0 0 0 2 10 (113219021286510) true = box5148_6_gram0_right := by decide +kernel

private def box5148_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram0_left.bind (run row5148Orientation.signs 8 0xb3626032321021303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5148_6_gram1_run0 : Option (Grid 12) := box5148_6_gram1_run0Rows.map Grid.ofRows
private theorem box5148_6_gram1_run0_eq : (box5148_6_gram0_left.bind (run row5148Orientation.signs 8 0xb3626032321021303210326121303210326121303210326121303210326121303210)) = box5148_6_gram1_run0 := by decide +kernel

private def box5148_6_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram1_run0.bind (run row5148Orientation.signs 8 0xb36260323210213032103261213032103261))).map Grid.toRows)
private def box5148_6_gram1_run8 : Option (Grid 12) := box5148_6_gram1_run8Rows.map Grid.ofRows
private theorem box5148_6_gram1_run8_eq : (box5148_6_gram1_run0.bind (run row5148Orientation.signs 8 0xb36260323210213032103261213032103261)) = box5148_6_gram1_run8 := by decide +kernel

private def box5148_6_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram1_run8.bind (run row5148Orientation.signs 1 0xb362))).map Grid.toRows)
private def box5148_6_gram1_run16 : Option (Grid 12) := box5148_6_gram1_run16Rows.map Grid.ofRows
private theorem box5148_6_gram1_run16_eq : (box5148_6_gram1_run8.bind (run row5148Orientation.signs 1 0xb362)) = box5148_6_gram1_run16 := by decide +kernel

private theorem box5148_6_gram1_run : box5148_6_gram0_left.bind (run row5148Orientation.signs 17 0xb3626032321021303210326121303210326121303210326121303210326121303210) = box5148_6_gram1_run16 :=
  run_from_eq row5148Orientation.signs 8 9 0xb3626032321021303210326121303210326121303210326121303210326121303210 box5148_6_gram1_run0_eq (run_from_eq row5148Orientation.signs 8 1 0xb36260323210213032103261213032103261 box5148_6_gram1_run8_eq (box5148_6_gram1_run16_eq))

private def box5148_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram1_run16 0 0 3 10 (-82294194938272) false).map Grid.toRows)
private def box5148_6_gram1_left : Option (Grid 12) := box5148_6_gram1_leftRows.map Grid.ofRows
private theorem box5148_6_gram1_left_eq : splitChild? row5148Orientation.signs box5148_6_gram1_run16 0 0 3 10 (-82294194938272) false = box5148_6_gram1_left := by decide +kernel

private def box5148_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram1_run16 0 0 3 10 (-82294194938272) true).map Grid.toRows)
private def box5148_6_gram1_right : Option (Grid 12) := box5148_6_gram1_rightRows.map Grid.ofRows
private theorem box5148_6_gram1_right_eq : splitChild? row5148Orientation.signs box5148_6_gram1_run16 0 0 3 10 (-82294194938272) true = box5148_6_gram1_right := by decide +kernel

private def box5148_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163))).map Grid.toRows)
private def box5148_6_gram2_run0 : Option (Grid 12) := box5148_6_gram2_run0Rows.map Grid.ofRows
private theorem box5148_6_gram2_run0_eq : (box5148_6_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163)) = box5148_6_gram2_run0 := by decide +kernel

private theorem box5148_6_gram2_run : box5148_6_gram1_left.bind (run row5148Orientation.signs 7 0xa38787a3a683a38787a3a387a163) = box5148_6_gram2_run0 :=
  box5148_6_gram2_run0_eq

private def box5148_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram2_run0 0 0 2 10 (66641564686244) false).map Grid.toRows)
private def box5148_6_gram2_left : Option (Grid 12) := box5148_6_gram2_leftRows.map Grid.ofRows
private theorem box5148_6_gram2_left_eq : splitChild? row5148Orientation.signs box5148_6_gram2_run0 0 0 2 10 (66641564686244) false = box5148_6_gram2_left := by decide +kernel

private def box5148_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram2_run0 0 0 2 10 (66641564686244) true).map Grid.toRows)
private def box5148_6_gram2_right : Option (Grid 12) := box5148_6_gram2_rightRows.map Grid.ofRows
private theorem box5148_6_gram2_right_eq : splitChild? row5148Orientation.signs box5148_6_gram2_run0 0 0 2 10 (66641564686244) true = box5148_6_gram2_right := by decide +kernel

private def box5148_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621))).map Grid.toRows)
private def box5148_6_gram3_run0 : Option (Grid 12) := box5148_6_gram3_run0Rows.map Grid.ofRows
private theorem box5148_6_gram3_run0_eq : (box5148_6_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621)) = box5148_6_gram3_run0 := by decide +kernel

private theorem box5148_6_gram3_run : box5148_6_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621) = box5148_6_gram3_run0 :=
  box5148_6_gram3_run0_eq

def box5148_6_gram3 : Tree 12 := .close 5 0xa3b2b3a2ba62ba32a621
private theorem box5148_6_gram3_checked : box5148_6_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram3_run (by decide +kernel)

private def box5148_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162))).map Grid.toRows)
private def box5148_6_gram4_run0 : Option (Grid 12) := box5148_6_gram4_run0Rows.map Grid.ofRows
private theorem box5148_6_gram4_run0_eq : (box5148_6_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162)) = box5148_6_gram4_run0 := by decide +kernel

private theorem box5148_6_gram4_run : box5148_6_gram2_right.bind (run row5148Orientation.signs 2 0xa132a162) = box5148_6_gram4_run0 :=
  box5148_6_gram4_run0_eq

private def box5148_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram4_run0 0 0 2 3 (81195570100746) false).map Grid.toRows)
private def box5148_6_gram4_left : Option (Grid 12) := box5148_6_gram4_leftRows.map Grid.ofRows
private theorem box5148_6_gram4_left_eq : splitChild? row5148Orientation.signs box5148_6_gram4_run0 0 0 2 3 (81195570100746) false = box5148_6_gram4_left := by decide +kernel

private def box5148_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram4_run0 0 0 2 3 (81195570100746) true).map Grid.toRows)
private def box5148_6_gram4_right : Option (Grid 12) := box5148_6_gram4_rightRows.map Grid.ofRows
private theorem box5148_6_gram4_right_eq : splitChild? row5148Orientation.signs box5148_6_gram4_run0 0 0 2 3 (81195570100746) true = box5148_6_gram4_right := by decide +kernel

private def box5148_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram4_left.bind (run row5148Orientation.signs 5 0xb2a3ba73b362a3212130))).map Grid.toRows)
private def box5148_6_gram5_run0 : Option (Grid 12) := box5148_6_gram5_run0Rows.map Grid.ofRows
private theorem box5148_6_gram5_run0_eq : (box5148_6_gram4_left.bind (run row5148Orientation.signs 5 0xb2a3ba73b362a3212130)) = box5148_6_gram5_run0 := by decide +kernel

private theorem box5148_6_gram5_run : box5148_6_gram4_left.bind (run row5148Orientation.signs 5 0xb2a3ba73b362a3212130) = box5148_6_gram5_run0 :=
  box5148_6_gram5_run0_eq

def box5148_6_gram5 : Tree 12 := .close 5 0xb2a3ba73b362a3212130
private theorem box5148_6_gram5_checked : box5148_6_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram5_run (by decide +kernel)

private def box5148_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram4_right.bind (run row5148Orientation.signs 5 0x312021a3a132a3212130))).map Grid.toRows)
private def box5148_6_gram6_run0 : Option (Grid 12) := box5148_6_gram6_run0Rows.map Grid.ofRows
private theorem box5148_6_gram6_run0_eq : (box5148_6_gram4_right.bind (run row5148Orientation.signs 5 0x312021a3a132a3212130)) = box5148_6_gram6_run0 := by decide +kernel

private theorem box5148_6_gram6_run : box5148_6_gram4_right.bind (run row5148Orientation.signs 5 0x312021a3a132a3212130) = box5148_6_gram6_run0 :=
  box5148_6_gram6_run0_eq

def box5148_6_gram6 : Tree 12 := .close 5 0x312021a3a132a3212130
private theorem box5148_6_gram6_checked : box5148_6_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram6_run (by decide +kernel)

def box5148_6_gram4 : Tree 12 := .split 2 0xa132a162 2 3 (81195570100746) box5148_6_gram5 box5148_6_gram6
private theorem box5148_6_gram4_checked : box5148_6_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram4_run box5148_6_gram4_left_eq box5148_6_gram4_right_eq box5148_6_gram5_checked box5148_6_gram6_checked

def box5148_6_gram2 : Tree 12 := .split 7 0xa38787a3a683a38787a3a387a163 2 10 (66641564686244) box5148_6_gram3 box5148_6_gram4
private theorem box5148_6_gram2_checked : box5148_6_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_6_gram2_run box5148_6_gram2_left_eq box5148_6_gram2_right_eq box5148_6_gram3_checked box5148_6_gram4_checked

private def box5148_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b063b362ba32603232a0a062a073a6b2ba32))).map Grid.toRows)
private def box5148_6_gram7_run0 : Option (Grid 12) := box5148_6_gram7_run0Rows.map Grid.ofRows
private theorem box5148_6_gram7_run0_eq : (box5148_6_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b063b362ba32603232a0a062a073a6b2ba32)) = box5148_6_gram7_run0 := by decide +kernel

private def box5148_6_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram7_run0.bind (run row5148Orientation.signs 2 0xb0a7b063))).map Grid.toRows)
private def box5148_6_gram7_run8 : Option (Grid 12) := box5148_6_gram7_run8Rows.map Grid.ofRows
private theorem box5148_6_gram7_run8_eq : (box5148_6_gram7_run0.bind (run row5148Orientation.signs 2 0xb0a7b063)) = box5148_6_gram7_run8 := by decide +kernel

private theorem box5148_6_gram7_run : box5148_6_gram1_right.bind (run row5148Orientation.signs 10 0xb0a7b063b362ba32603232a0a062a073a6b2ba32) = box5148_6_gram7_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xb0a7b063b362ba32603232a0a062a073a6b2ba32 box5148_6_gram7_run0_eq (box5148_6_gram7_run8_eq)

def box5148_6_gram7 : Tree 12 := .close 10 0xb0a7b063b362ba32603232a0a062a073a6b2ba32
private theorem box5148_6_gram7_checked : box5148_6_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram7_run (by decide +kernel)

def box5148_6_gram1 : Tree 12 := .split 17 0xb3626032321021303210326121303210326121303210326121303210326121303210 3 10 (-82294194938272) box5148_6_gram2 box5148_6_gram7
private theorem box5148_6_gram1_checked : box5148_6_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_6_gram1_run box5148_6_gram1_left_eq box5148_6_gram1_right_eq box5148_6_gram2_checked box5148_6_gram7_checked

private def box5148_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram0_right.bind (run row5148Orientation.signs 8 0x3210213032106032326121303210326121303210326121303210))).map Grid.toRows)
private def box5148_6_gram8_run0 : Option (Grid 12) := box5148_6_gram8_run0Rows.map Grid.ofRows
private theorem box5148_6_gram8_run0_eq : (box5148_6_gram0_right.bind (run row5148Orientation.signs 8 0x3210213032106032326121303210326121303210326121303210)) = box5148_6_gram8_run0 := by decide +kernel

private def box5148_6_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram8_run0.bind (run row5148Orientation.signs 5 0x32102130321060323261))).map Grid.toRows)
private def box5148_6_gram8_run8 : Option (Grid 12) := box5148_6_gram8_run8Rows.map Grid.ofRows
private theorem box5148_6_gram8_run8_eq : (box5148_6_gram8_run0.bind (run row5148Orientation.signs 5 0x32102130321060323261)) = box5148_6_gram8_run8 := by decide +kernel

private theorem box5148_6_gram8_run : box5148_6_gram0_right.bind (run row5148Orientation.signs 13 0x3210213032106032326121303210326121303210326121303210) = box5148_6_gram8_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x3210213032106032326121303210326121303210326121303210 box5148_6_gram8_run0_eq (box5148_6_gram8_run8_eq)

private def box5148_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram8_run8 0 0 3 10 (-82294194938272) false).map Grid.toRows)
private def box5148_6_gram8_left : Option (Grid 12) := box5148_6_gram8_leftRows.map Grid.ofRows
private theorem box5148_6_gram8_left_eq : splitChild? row5148Orientation.signs box5148_6_gram8_run8 0 0 3 10 (-82294194938272) false = box5148_6_gram8_left := by decide +kernel

private def box5148_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram8_run8 0 0 3 10 (-82294194938272) true).map Grid.toRows)
private def box5148_6_gram8_right : Option (Grid 12) := box5148_6_gram8_rightRows.map Grid.ofRows
private theorem box5148_6_gram8_right_eq : splitChild? row5148Orientation.signs box5148_6_gram8_run8 0 0 3 10 (-82294194938272) true = box5148_6_gram8_right := by decide +kernel

private def box5148_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram8_left.bind (run row5148Orientation.signs 6 0xa38787a3a683a387a483a163))).map Grid.toRows)
private def box5148_6_gram9_run0 : Option (Grid 12) := box5148_6_gram9_run0Rows.map Grid.ofRows
private theorem box5148_6_gram9_run0_eq : (box5148_6_gram8_left.bind (run row5148Orientation.signs 6 0xa38787a3a683a387a483a163)) = box5148_6_gram9_run0 := by decide +kernel

private theorem box5148_6_gram9_run : box5148_6_gram8_left.bind (run row5148Orientation.signs 6 0xa38787a3a683a387a483a163) = box5148_6_gram9_run0 :=
  box5148_6_gram9_run0_eq

private def box5148_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram9_run0 0 0 2 10 (159796477886776) false).map Grid.toRows)
private def box5148_6_gram9_left : Option (Grid 12) := box5148_6_gram9_leftRows.map Grid.ofRows
private theorem box5148_6_gram9_left_eq : splitChild? row5148Orientation.signs box5148_6_gram9_run0 0 0 2 10 (159796477886776) false = box5148_6_gram9_left := by decide +kernel

private def box5148_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram9_run0 0 0 2 10 (159796477886776) true).map Grid.toRows)
private def box5148_6_gram9_right : Option (Grid 12) := box5148_6_gram9_rightRows.map Grid.ofRows
private theorem box5148_6_gram9_right_eq : splitChild? row5148Orientation.signs box5148_6_gram9_run0 0 0 2 10 (159796477886776) true = box5148_6_gram9_right := by decide +kernel

private def box5148_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram9_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_6_gram10_run0 : Option (Grid 12) := box5148_6_gram10_run0Rows.map Grid.ofRows
private theorem box5148_6_gram10_run0_eq : (box5148_6_gram9_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_6_gram10_run0 := by decide +kernel

private theorem box5148_6_gram10_run : box5148_6_gram9_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_6_gram10_run0 :=
  box5148_6_gram10_run0_eq

private def box5148_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram10_run0 0 0 2 3 (81195570100746) false).map Grid.toRows)
private def box5148_6_gram10_left : Option (Grid 12) := box5148_6_gram10_leftRows.map Grid.ofRows
private theorem box5148_6_gram10_left_eq : splitChild? row5148Orientation.signs box5148_6_gram10_run0 0 0 2 3 (81195570100746) false = box5148_6_gram10_left := by decide +kernel

private def box5148_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram10_run0 0 0 2 3 (81195570100746) true).map Grid.toRows)
private def box5148_6_gram10_right : Option (Grid 12) := box5148_6_gram10_rightRows.map Grid.ofRows
private theorem box5148_6_gram10_right_eq : splitChild? row5148Orientation.signs box5148_6_gram10_run0 0 0 2 3 (81195570100746) true = box5148_6_gram10_right := by decide +kernel

private def box5148_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram10_left.bind (run row5148Orientation.signs 8 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a0628062a632a132603232612130826332616130ba732163b063b362603232612130))).map Grid.toRows)
private def box5148_6_gram11_run0 : Option (Grid 12) := box5148_6_gram11_run0Rows.map Grid.ofRows
private theorem box5148_6_gram11_run0_eq : (box5148_6_gram10_left.bind (run row5148Orientation.signs 8 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a0628062a632a132603232612130826332616130ba732163b063b362603232612130)) = box5148_6_gram11_run0 := by decide +kernel

private def box5148_6_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram11_run0.bind (run row5148Orientation.signs 8 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a0628062a632a13260323261213082633261))).map Grid.toRows)
private def box5148_6_gram11_run8 : Option (Grid 12) := box5148_6_gram11_run8Rows.map Grid.ofRows
private theorem box5148_6_gram11_run8_eq : (box5148_6_gram11_run0.bind (run row5148Orientation.signs 8 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a0628062a632a13260323261213082633261)) = box5148_6_gram11_run8 := by decide +kernel

private def box5148_6_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram11_run8.bind (run row5148Orientation.signs 8 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a062))).map Grid.toRows)
private def box5148_6_gram11_run16 : Option (Grid 12) := box5148_6_gram11_run16Rows.map Grid.ofRows
private theorem box5148_6_gram11_run16_eq : (box5148_6_gram11_run8.bind (run row5148Orientation.signs 8 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a062)) = box5148_6_gram11_run16 := by decide +kernel

private def box5148_6_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram11_run16.bind (run row5148Orientation.signs 7 0xa387b063b3a287a0ba70b063b3a2))).map Grid.toRows)
private def box5148_6_gram11_run24 : Option (Grid 12) := box5148_6_gram11_run24Rows.map Grid.ofRows
private theorem box5148_6_gram11_run24_eq : (box5148_6_gram11_run16.bind (run row5148Orientation.signs 7 0xa387b063b3a287a0ba70b063b3a2)) = box5148_6_gram11_run24 := by decide +kernel

private theorem box5148_6_gram11_run : box5148_6_gram10_left.bind (run row5148Orientation.signs 31 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a0628062a632a132603232612130826332616130ba732163b063b362603232612130) = box5148_6_gram11_run24 :=
  run_from_eq row5148Orientation.signs 8 23 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a0628062a632a132603232612130826332616130ba732163b063b362603232612130 box5148_6_gram11_run0_eq (run_from_eq row5148Orientation.signs 8 15 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a0628062a632a13260323261213082633261 box5148_6_gram11_run8_eq (run_from_eq row5148Orientation.signs 8 7 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a062 box5148_6_gram11_run16_eq (box5148_6_gram11_run24_eq)))

private def box5148_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram11_run24 0 0 3 10 (-110680462176473) false).map Grid.toRows)
private def box5148_6_gram11_left : Option (Grid 12) := box5148_6_gram11_leftRows.map Grid.ofRows
private theorem box5148_6_gram11_left_eq : splitChild? row5148Orientation.signs box5148_6_gram11_run24 0 0 3 10 (-110680462176473) false = box5148_6_gram11_left := by decide +kernel

private def box5148_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram11_run24 0 0 3 10 (-110680462176473) true).map Grid.toRows)
private def box5148_6_gram11_right : Option (Grid 12) := box5148_6_gram11_rightRows.map Grid.ofRows
private theorem box5148_6_gram11_right_eq : splitChild? row5148Orientation.signs box5148_6_gram11_run24 0 0 3 10 (-110680462176473) true = box5148_6_gram11_right := by decide +kernel

private def box5148_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram11_left.bind (run row5148Orientation.signs 8 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062ba32a231a031ba70b3a783a7a38787a3b06365a2b3a2a062a632a132a031ba70))).map Grid.toRows)
private def box5148_6_gram12_run0 : Option (Grid 12) := box5148_6_gram12_run0Rows.map Grid.ofRows
private theorem box5148_6_gram12_run0_eq : (box5148_6_gram11_left.bind (run row5148Orientation.signs 8 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062ba32a231a031ba70b3a783a7a38787a3b06365a2b3a2a062a632a132a031ba70)) = box5148_6_gram12_run0 := by decide +kernel

private def box5148_6_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram12_run0.bind (run row5148Orientation.signs 8 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062ba32a231a031ba70b3a783a7a38787a3))).map Grid.toRows)
private def box5148_6_gram12_run8 : Option (Grid 12) := box5148_6_gram12_run8Rows.map Grid.ofRows
private theorem box5148_6_gram12_run8_eq : (box5148_6_gram12_run0.bind (run row5148Orientation.signs 8 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062ba32a231a031ba70b3a783a7a38787a3)) = box5148_6_gram12_run8 := by decide +kernel

private def box5148_6_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram12_run8.bind (run row5148Orientation.signs 8 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062))).map Grid.toRows)
private def box5148_6_gram12_run16 : Option (Grid 12) := box5148_6_gram12_run16Rows.map Grid.ofRows
private theorem box5148_6_gram12_run16_eq : (box5148_6_gram12_run8.bind (run row5148Orientation.signs 8 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062)) = box5148_6_gram12_run16 := by decide +kernel

private def box5148_6_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram12_run16.bind (run row5148Orientation.signs 8 0x75a3a3b253a2b362a2312130532075ba53ba32ba))).map Grid.toRows)
private def box5148_6_gram12_run24 : Option (Grid 12) := box5148_6_gram12_run24Rows.map Grid.ofRows
private theorem box5148_6_gram12_run24_eq : (box5148_6_gram12_run16.bind (run row5148Orientation.signs 8 0x75a3a3b253a2b362a2312130532075ba53ba32ba)) = box5148_6_gram12_run24 := by decide +kernel

private def box5148_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram12_run24.bind (run row5148Orientation.signs 2 0x75a3a3b2))).map Grid.toRows)
private def box5148_6_gram12_run32 : Option (Grid 12) := box5148_6_gram12_run32Rows.map Grid.ofRows
private theorem box5148_6_gram12_run32_eq : (box5148_6_gram12_run24.bind (run row5148Orientation.signs 2 0x75a3a3b2)) = box5148_6_gram12_run32 := by decide +kernel

private theorem box5148_6_gram12_run : box5148_6_gram11_left.bind (run row5148Orientation.signs 34 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062ba32a231a031ba70b3a783a7a38787a3b06365a2b3a2a062a632a132a031ba70) = box5148_6_gram12_run32 :=
  run_from_eq row5148Orientation.signs 8 26 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062ba32a231a031ba70b3a783a7a38787a3b06365a2b3a2a062a632a132a031ba70 box5148_6_gram12_run0_eq (run_from_eq row5148Orientation.signs 8 18 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062ba32a231a031ba70b3a783a7a38787a3 box5148_6_gram12_run8_eq (run_from_eq row5148Orientation.signs 8 10 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062 box5148_6_gram12_run16_eq (run_from_eq row5148Orientation.signs 8 2 0x75a3a3b253a2b362a2312130532075ba53ba32ba box5148_6_gram12_run24_eq (box5148_6_gram12_run32_eq))))

def box5148_6_gram12 : Tree 12 := .close 34 0x75a3a3b253a2b362a2312130532075ba53ba32ba50bab5a753a7a38787a3b2a3b0635062ba32a231a031ba70b3a783a7a38787a3b06365a2b3a2a062a632a132a031ba70
private theorem box5148_6_gram12_checked : box5148_6_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram12_run (by decide +kernel)

private def box5148_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram11_right.bind (run row5148Orientation.signs 3 0xa3b2b3a2ba32))).map Grid.toRows)
private def box5148_6_gram13_run0 : Option (Grid 12) := box5148_6_gram13_run0Rows.map Grid.ofRows
private theorem box5148_6_gram13_run0_eq : (box5148_6_gram11_right.bind (run row5148Orientation.signs 3 0xa3b2b3a2ba32)) = box5148_6_gram13_run0 := by decide +kernel

private theorem box5148_6_gram13_run : box5148_6_gram11_right.bind (run row5148Orientation.signs 3 0xa3b2b3a2ba32) = box5148_6_gram13_run0 :=
  box5148_6_gram13_run0_eq

def box5148_6_gram13 : Tree 12 := .close 3 0xa3b2b3a2ba32
private theorem box5148_6_gram13_checked : box5148_6_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram13_run (by decide +kernel)

def box5148_6_gram11 : Tree 12 := .split 31 0xa387b063b3a287a0ba70b063b3a2a031ba70a1323261a03161302130a0628062a632a132603232612130826332616130ba732163b063b362603232612130 3 10 (-110680462176473) box5148_6_gram12 box5148_6_gram13
private theorem box5148_6_gram11_checked : box5148_6_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_6_gram11_run box5148_6_gram11_left_eq box5148_6_gram11_right_eq box5148_6_gram12_checked box5148_6_gram13_checked

private def box5148_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram10_right.bind (run row5148Orientation.signs 8 0x403143214230321042a88263a132403143214230213032104031432172304230213032104031432121304210321042a88263403121303210a1622130))).map Grid.toRows)
private def box5148_6_gram14_run0 : Option (Grid 12) := box5148_6_gram14_run0Rows.map Grid.ofRows
private theorem box5148_6_gram14_run0_eq : (box5148_6_gram10_right.bind (run row5148Orientation.signs 8 0x403143214230321042a88263a132403143214230213032104031432172304230213032104031432121304210321042a88263403121303210a1622130)) = box5148_6_gram14_run0 := by decide +kernel

private def box5148_6_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram14_run0.bind (run row5148Orientation.signs 8 0x403143214230321042a88263a132403143214230213032104031432172304230213032104031432121304210))).map Grid.toRows)
private def box5148_6_gram14_run8 : Option (Grid 12) := box5148_6_gram14_run8Rows.map Grid.ofRows
private theorem box5148_6_gram14_run8_eq : (box5148_6_gram14_run0.bind (run row5148Orientation.signs 8 0x403143214230321042a88263a132403143214230213032104031432172304230213032104031432121304210)) = box5148_6_gram14_run8 := by decide +kernel

private def box5148_6_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram14_run8.bind (run row5148Orientation.signs 8 0x403143214230321042a88263a1324031432142302130321040314321))).map Grid.toRows)
private def box5148_6_gram14_run16 : Option (Grid 12) := box5148_6_gram14_run16Rows.map Grid.ofRows
private theorem box5148_6_gram14_run16_eq : (box5148_6_gram14_run8.bind (run row5148Orientation.signs 8 0x403143214230321042a88263a1324031432142302130321040314321)) = box5148_6_gram14_run16 := by decide +kernel

private def box5148_6_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram14_run16.bind (run row5148Orientation.signs 6 0x403143214230321042a88263))).map Grid.toRows)
private def box5148_6_gram14_run24 : Option (Grid 12) := box5148_6_gram14_run24Rows.map Grid.ofRows
private theorem box5148_6_gram14_run24_eq : (box5148_6_gram14_run16.bind (run row5148Orientation.signs 6 0x403143214230321042a88263)) = box5148_6_gram14_run24 := by decide +kernel

private theorem box5148_6_gram14_run : box5148_6_gram10_right.bind (run row5148Orientation.signs 30 0x403143214230321042a88263a132403143214230213032104031432172304230213032104031432121304210321042a88263403121303210a1622130) = box5148_6_gram14_run24 :=
  run_from_eq row5148Orientation.signs 8 22 0x403143214230321042a88263a132403143214230213032104031432172304230213032104031432121304210321042a88263403121303210a1622130 box5148_6_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 14 0x403143214230321042a88263a132403143214230213032104031432172304230213032104031432121304210 box5148_6_gram14_run8_eq (run_from_eq row5148Orientation.signs 8 6 0x403143214230321042a88263a1324031432142302130321040314321 box5148_6_gram14_run16_eq (box5148_6_gram14_run24_eq)))

private def box5148_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram14_run24 0 0 3 10 (-110862914038572) false).map Grid.toRows)
private def box5148_6_gram14_left : Option (Grid 12) := box5148_6_gram14_leftRows.map Grid.ofRows
private theorem box5148_6_gram14_left_eq : splitChild? row5148Orientation.signs box5148_6_gram14_run24 0 0 3 10 (-110862914038572) false = box5148_6_gram14_left := by decide +kernel

private def box5148_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram14_run24 0 0 3 10 (-110862914038572) true).map Grid.toRows)
private def box5148_6_gram14_right : Option (Grid 12) := box5148_6_gram14_rightRows.map Grid.ofRows
private theorem box5148_6_gram14_right_eq : splitChild? row5148Orientation.signs box5148_6_gram14_run24 0 0 3 10 (-110862914038572) true = box5148_6_gram14_right := by decide +kernel

private def box5148_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram14_left.bind (run row5148Orientation.signs 8 0x72a575a474a372a3a483a28382437243a432a23143214230a38787a37483428382434031432142a883a7a38787a3a483a1324230))).map Grid.toRows)
private def box5148_6_gram15_run0 : Option (Grid 12) := box5148_6_gram15_run0Rows.map Grid.ofRows
private theorem box5148_6_gram15_run0_eq : (box5148_6_gram14_left.bind (run row5148Orientation.signs 8 0x72a575a474a372a3a483a28382437243a432a23143214230a38787a37483428382434031432142a883a7a38787a3a483a1324230)) = box5148_6_gram15_run0 := by decide +kernel

private def box5148_6_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram15_run0.bind (run row5148Orientation.signs 8 0x72a575a474a372a3a483a28382437243a432a23143214230a38787a37483428382434031))).map Grid.toRows)
private def box5148_6_gram15_run8 : Option (Grid 12) := box5148_6_gram15_run8Rows.map Grid.ofRows
private theorem box5148_6_gram15_run8_eq : (box5148_6_gram15_run0.bind (run row5148Orientation.signs 8 0x72a575a474a372a3a483a28382437243a432a23143214230a38787a37483428382434031)) = box5148_6_gram15_run8 := by decide +kernel

private def box5148_6_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram15_run8.bind (run row5148Orientation.signs 8 0x72a575a474a372a3a483a28382437243a432a231))).map Grid.toRows)
private def box5148_6_gram15_run16 : Option (Grid 12) := box5148_6_gram15_run16Rows.map Grid.ofRows
private theorem box5148_6_gram15_run16_eq : (box5148_6_gram15_run8.bind (run row5148Orientation.signs 8 0x72a575a474a372a3a483a28382437243a432a231)) = box5148_6_gram15_run16 := by decide +kernel

private def box5148_6_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram15_run16.bind (run row5148Orientation.signs 2 0x72a575a4))).map Grid.toRows)
private def box5148_6_gram15_run24 : Option (Grid 12) := box5148_6_gram15_run24Rows.map Grid.ofRows
private theorem box5148_6_gram15_run24_eq : (box5148_6_gram15_run16.bind (run row5148Orientation.signs 2 0x72a575a4)) = box5148_6_gram15_run24 := by decide +kernel

private theorem box5148_6_gram15_run : box5148_6_gram14_left.bind (run row5148Orientation.signs 26 0x72a575a474a372a3a483a28382437243a432a23143214230a38787a37483428382434031432142a883a7a38787a3a483a1324230) = box5148_6_gram15_run24 :=
  run_from_eq row5148Orientation.signs 8 18 0x72a575a474a372a3a483a28382437243a432a23143214230a38787a37483428382434031432142a883a7a38787a3a483a1324230 box5148_6_gram15_run0_eq (run_from_eq row5148Orientation.signs 8 10 0x72a575a474a372a3a483a28382437243a432a23143214230a38787a37483428382434031 box5148_6_gram15_run8_eq (run_from_eq row5148Orientation.signs 8 2 0x72a575a474a372a3a483a28382437243a432a231 box5148_6_gram15_run16_eq (box5148_6_gram15_run24_eq)))

def box5148_6_gram15 : Tree 12 := .close 26 0x72a575a474a372a3a483a28382437243a432a23143214230a38787a37483428382434031432142a883a7a38787a3a483a1324230
private theorem box5148_6_gram15_checked : box5148_6_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram15_run (by decide +kernel)

private def box5148_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram14_right.bind (run row5148Orientation.signs 8 0x432042a3a4834031432142a8a483a431))).map Grid.toRows)
private def box5148_6_gram16_run0 : Option (Grid 12) := box5148_6_gram16_run0Rows.map Grid.ofRows
private theorem box5148_6_gram16_run0_eq : (box5148_6_gram14_right.bind (run row5148Orientation.signs 8 0x432042a3a4834031432142a8a483a431)) = box5148_6_gram16_run0 := by decide +kernel

private theorem box5148_6_gram16_run : box5148_6_gram14_right.bind (run row5148Orientation.signs 8 0x432042a3a4834031432142a8a483a431) = box5148_6_gram16_run0 :=
  box5148_6_gram16_run0_eq

def box5148_6_gram16 : Tree 12 := .close 8 0x432042a3a4834031432142a8a483a431
private theorem box5148_6_gram16_checked : box5148_6_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram16_run (by decide +kernel)

def box5148_6_gram14 : Tree 12 := .split 30 0x403143214230321042a88263a132403143214230213032104031432172304230213032104031432121304210321042a88263403121303210a1622130 3 10 (-110862914038572) box5148_6_gram15 box5148_6_gram16
private theorem box5148_6_gram14_checked : box5148_6_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram14_run box5148_6_gram14_left_eq box5148_6_gram14_right_eq box5148_6_gram15_checked box5148_6_gram16_checked

def box5148_6_gram10 : Tree 12 := .split 1 0xa162 2 3 (81195570100746) box5148_6_gram11 box5148_6_gram14
private theorem box5148_6_gram10_checked : box5148_6_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_6_gram10_run box5148_6_gram10_left_eq box5148_6_gram10_right_eq box5148_6_gram11_checked box5148_6_gram14_checked

private def box5148_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram9_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_6_gram17_run0 : Option (Grid 12) := box5148_6_gram17_run0Rows.map Grid.ofRows
private theorem box5148_6_gram17_run0_eq : (box5148_6_gram9_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_6_gram17_run0 := by decide +kernel

private theorem box5148_6_gram17_run : box5148_6_gram9_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_6_gram17_run0 :=
  box5148_6_gram17_run0_eq

private def box5148_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram17_run0 0 0 2 3 (81195570100746) false).map Grid.toRows)
private def box5148_6_gram17_left : Option (Grid 12) := box5148_6_gram17_leftRows.map Grid.ofRows
private theorem box5148_6_gram17_left_eq : splitChild? row5148Orientation.signs box5148_6_gram17_run0 0 0 2 3 (81195570100746) false = box5148_6_gram17_left := by decide +kernel

private def box5148_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram17_run0 0 0 2 3 (81195570100746) true).map Grid.toRows)
private def box5148_6_gram17_right : Option (Grid 12) := box5148_6_gram17_rightRows.map Grid.ofRows
private theorem box5148_6_gram17_right_eq : splitChild? row5148Orientation.signs box5148_6_gram17_run0 0 0 2 3 (81195570100746) true = box5148_6_gram17_right := by decide +kernel

private def box5148_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram17_left.bind (run row5148Orientation.signs 8 0x32616130213085a280626032326121308263))).map Grid.toRows)
private def box5148_6_gram18_run0 : Option (Grid 12) := box5148_6_gram18_run0Rows.map Grid.ofRows
private theorem box5148_6_gram18_run0_eq : (box5148_6_gram17_left.bind (run row5148Orientation.signs 8 0x32616130213085a280626032326121308263)) = box5148_6_gram18_run0 := by decide +kernel

private def box5148_6_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram18_run0.bind (run row5148Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5148_6_gram18_run8 : Option (Grid 12) := box5148_6_gram18_run8Rows.map Grid.ofRows
private theorem box5148_6_gram18_run8_eq : (box5148_6_gram18_run0.bind (run row5148Orientation.signs 1 0x3261)) = box5148_6_gram18_run8 := by decide +kernel

private theorem box5148_6_gram18_run : box5148_6_gram17_left.bind (run row5148Orientation.signs 9 0x32616130213085a280626032326121308263) = box5148_6_gram18_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x32616130213085a280626032326121308263 box5148_6_gram18_run0_eq (box5148_6_gram18_run8_eq)

private def box5148_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram18_run8 0 0 3 10 (-110862914038572) false).map Grid.toRows)
private def box5148_6_gram18_left : Option (Grid 12) := box5148_6_gram18_leftRows.map Grid.ofRows
private theorem box5148_6_gram18_left_eq : splitChild? row5148Orientation.signs box5148_6_gram18_run8 0 0 3 10 (-110862914038572) false = box5148_6_gram18_left := by decide +kernel

private def box5148_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram18_run8 0 0 3 10 (-110862914038572) true).map Grid.toRows)
private def box5148_6_gram18_right : Option (Grid 12) := box5148_6_gram18_rightRows.map Grid.ofRows
private theorem box5148_6_gram18_right_eq : splitChild? row5148Orientation.signs box5148_6_gram18_run8 0 0 3 10 (-110862914038572) true = box5148_6_gram18_right := by decide +kernel

private def box5148_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram18_left.bind (run row5148Orientation.signs 8 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a2806243217580421042a8a38787a3a683826380635062403183a7a38787a3a48365a2a632))).map Grid.toRows)
private def box5148_6_gram19_run0 : Option (Grid 12) := box5148_6_gram19_run0Rows.map Grid.ofRows
private theorem box5148_6_gram19_run0_eq : (box5148_6_gram18_left.bind (run row5148Orientation.signs 8 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a2806243217580421042a8a38787a3a683826380635062403183a7a38787a3a48365a2a632)) = box5148_6_gram19_run0 := by decide +kernel

private def box5148_6_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram19_run0.bind (run row5148Orientation.signs 8 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a2806243217580421042a8a38787a3a68382638063))).map Grid.toRows)
private def box5148_6_gram19_run8 : Option (Grid 12) := box5148_6_gram19_run8Rows.map Grid.ofRows
private theorem box5148_6_gram19_run8_eq : (box5148_6_gram19_run0.bind (run row5148Orientation.signs 8 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a2806243217580421042a8a38787a3a68382638063)) = box5148_6_gram19_run8 := by decide +kernel

private def box5148_6_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram19_run8.bind (run row5148Orientation.signs 8 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a280624321))).map Grid.toRows)
private def box5148_6_gram19_run16 : Option (Grid 12) := box5148_6_gram19_run16Rows.map Grid.ofRows
private theorem box5148_6_gram19_run16_eq : (box5148_6_gram19_run8.bind (run row5148Orientation.signs 8 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a280624321)) = box5148_6_gram19_run16 := by decide +kernel

private def box5148_6_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram19_run16.bind (run row5148Orientation.signs 8 0x523053a853a77583508380435062853240314321421053a7758342835362403143217580))).map Grid.toRows)
private def box5148_6_gram19_run24 : Option (Grid 12) := box5148_6_gram19_run24Rows.map Grid.ofRows
private theorem box5148_6_gram19_run24_eq : (box5148_6_gram19_run16.bind (run row5148Orientation.signs 8 0x523053a853a77583508380435062853240314321421053a7758342835362403143217580)) = box5148_6_gram19_run24 := by decide +kernel

private def box5148_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram19_run24.bind (run row5148Orientation.signs 8 0x523053a853a77583508380435062853240314321))).map Grid.toRows)
private def box5148_6_gram19_run32 : Option (Grid 12) := box5148_6_gram19_run32Rows.map Grid.ofRows
private theorem box5148_6_gram19_run32_eq : (box5148_6_gram19_run24.bind (run row5148Orientation.signs 8 0x523053a853a77583508380435062853240314321)) = box5148_6_gram19_run32 := by decide +kernel

private def box5148_6_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram19_run32.bind (run row5148Orientation.signs 2 0x523053a8))).map Grid.toRows)
private def box5148_6_gram19_run40 : Option (Grid 12) := box5148_6_gram19_run40Rows.map Grid.ofRows
private theorem box5148_6_gram19_run40_eq : (box5148_6_gram19_run32.bind (run row5148Orientation.signs 2 0x523053a8)) = box5148_6_gram19_run40 := by decide +kernel

private theorem box5148_6_gram19_run : box5148_6_gram18_left.bind (run row5148Orientation.signs 42 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a2806243217580421042a8a38787a3a683826380635062403183a7a38787a3a48365a2a632) = box5148_6_gram19_run40 :=
  run_from_eq row5148Orientation.signs 8 34 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a2806243217580421042a8a38787a3a683826380635062403183a7a38787a3a48365a2a632 box5148_6_gram19_run0_eq (run_from_eq row5148Orientation.signs 8 26 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a2806243217580421042a8a38787a3a68382638063 box5148_6_gram19_run8_eq (run_from_eq row5148Orientation.signs 8 18 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a280624321 box5148_6_gram19_run16_eq (run_from_eq row5148Orientation.signs 8 10 0x523053a853a77583508380435062853240314321421053a7758342835362403143217580 box5148_6_gram19_run24_eq (run_from_eq row5148Orientation.signs 8 2 0x523053a853a77583508380435062853240314321 box5148_6_gram19_run32_eq (box5148_6_gram19_run40_eq)))))

def box5148_6_gram19 : Tree 12 := .close 42 0x523053a853a77583508380435062853240314321421053a775834283536240314321758053a7a38787a3428385a265a2806243217580421042a8a38787a3a683826380635062403183a7a38787a3a48365a2a632
private theorem box5148_6_gram19_checked : box5148_6_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram19_run (by decide +kernel)

private def box5148_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram18_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683))).map Grid.toRows)
private def box5148_6_gram20_run0 : Option (Grid 12) := box5148_6_gram20_run0Rows.map Grid.ofRows
private theorem box5148_6_gram20_run0_eq : (box5148_6_gram18_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683)) = box5148_6_gram20_run0 := by decide +kernel

private theorem box5148_6_gram20_run : box5148_6_gram18_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683) = box5148_6_gram20_run0 :=
  box5148_6_gram20_run0_eq

private def box5148_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram20_run0 0 0 2 10 (183085206186909) false).map Grid.toRows)
private def box5148_6_gram20_left : Option (Grid 12) := box5148_6_gram20_leftRows.map Grid.ofRows
private theorem box5148_6_gram20_left_eq : splitChild? row5148Orientation.signs box5148_6_gram20_run0 0 0 2 10 (183085206186909) false = box5148_6_gram20_left := by decide +kernel

private def box5148_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram20_run0 0 0 2 10 (183085206186909) true).map Grid.toRows)
private def box5148_6_gram20_right : Option (Grid 12) := box5148_6_gram20_rightRows.map Grid.ofRows
private theorem box5148_6_gram20_right_eq : splitChild? row5148Orientation.signs box5148_6_gram20_run0 0 0 2 10 (183085206186909) true = box5148_6_gram20_right := by decide +kernel

private def box5148_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram20_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2))).map Grid.toRows)
private def box5148_6_gram21_run0 : Option (Grid 12) := box5148_6_gram21_run0Rows.map Grid.ofRows
private theorem box5148_6_gram21_run0_eq : (box5148_6_gram20_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2)) = box5148_6_gram21_run0 := by decide +kernel

private theorem box5148_6_gram21_run : box5148_6_gram20_left.bind (run row5148Orientation.signs 7 0xa53253a753a25362758085a265a2) = box5148_6_gram21_run0 :=
  box5148_6_gram21_run0_eq

def box5148_6_gram21 : Tree 12 := .close 7 0xa53253a753a25362758085a265a2
private theorem box5148_6_gram21_checked : box5148_6_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram21_run (by decide +kernel)

private def box5148_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram20_right.bind (run row5148Orientation.signs 8 0x536265326530532053a77583506353625062653253a75362758085a265a2a652a632))).map Grid.toRows)
private def box5148_6_gram22_run0 : Option (Grid 12) := box5148_6_gram22_run0Rows.map Grid.ofRows
private theorem box5148_6_gram22_run0_eq : (box5148_6_gram20_right.bind (run row5148Orientation.signs 8 0x536265326530532053a77583506353625062653253a75362758085a265a2a652a632)) = box5148_6_gram22_run0 := by decide +kernel

private def box5148_6_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram22_run0.bind (run row5148Orientation.signs 8 0x536265326530532053a77583506353625062))).map Grid.toRows)
private def box5148_6_gram22_run8 : Option (Grid 12) := box5148_6_gram22_run8Rows.map Grid.ofRows
private theorem box5148_6_gram22_run8_eq : (box5148_6_gram22_run0.bind (run row5148Orientation.signs 8 0x536265326530532053a77583506353625062)) = box5148_6_gram22_run8 := by decide +kernel

private def box5148_6_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram22_run8.bind (run row5148Orientation.signs 1 0x5362))).map Grid.toRows)
private def box5148_6_gram22_run16 : Option (Grid 12) := box5148_6_gram22_run16Rows.map Grid.ofRows
private theorem box5148_6_gram22_run16_eq : (box5148_6_gram22_run8.bind (run row5148Orientation.signs 1 0x5362)) = box5148_6_gram22_run16 := by decide +kernel

private theorem box5148_6_gram22_run : box5148_6_gram20_right.bind (run row5148Orientation.signs 17 0x536265326530532053a77583506353625062653253a75362758085a265a2a652a632) = box5148_6_gram22_run16 :=
  run_from_eq row5148Orientation.signs 8 9 0x536265326530532053a77583506353625062653253a75362758085a265a2a652a632 box5148_6_gram22_run0_eq (run_from_eq row5148Orientation.signs 8 1 0x536265326530532053a77583506353625062 box5148_6_gram22_run8_eq (box5148_6_gram22_run16_eq))

def box5148_6_gram22 : Tree 12 := .close 17 0x536265326530532053a77583506353625062653253a75362758085a265a2a652a632
private theorem box5148_6_gram22_checked : box5148_6_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram22_run (by decide +kernel)

def box5148_6_gram20 : Tree 12 := .split 4 0x506265a287a3a683 2 10 (183085206186909) box5148_6_gram21 box5148_6_gram22
private theorem box5148_6_gram20_checked : box5148_6_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram20_run box5148_6_gram20_left_eq box5148_6_gram20_right_eq box5148_6_gram21_checked box5148_6_gram22_checked

def box5148_6_gram18 : Tree 12 := .split 9 0x32616130213085a280626032326121308263 3 10 (-110862914038572) box5148_6_gram19 box5148_6_gram20
private theorem box5148_6_gram18_checked : box5148_6_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box5148_6_gram18_run box5148_6_gram18_left_eq box5148_6_gram18_right_eq box5148_6_gram19_checked box5148_6_gram20_checked

private def box5148_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram17_right.bind (run row5148Orientation.signs 8 0x6032213032108263403121303210213032102130))).map Grid.toRows)
private def box5148_6_gram23_run0 : Option (Grid 12) := box5148_6_gram23_run0Rows.map Grid.ofRows
private theorem box5148_6_gram23_run0_eq : (box5148_6_gram17_right.bind (run row5148Orientation.signs 8 0x6032213032108263403121303210213032102130)) = box5148_6_gram23_run0 := by decide +kernel

private def box5148_6_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram23_run0.bind (run row5148Orientation.signs 2 0x60322130))).map Grid.toRows)
private def box5148_6_gram23_run8 : Option (Grid 12) := box5148_6_gram23_run8Rows.map Grid.ofRows
private theorem box5148_6_gram23_run8_eq : (box5148_6_gram23_run0.bind (run row5148Orientation.signs 2 0x60322130)) = box5148_6_gram23_run8 := by decide +kernel

private theorem box5148_6_gram23_run : box5148_6_gram17_right.bind (run row5148Orientation.signs 10 0x6032213032108263403121303210213032102130) = box5148_6_gram23_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x6032213032108263403121303210213032102130 box5148_6_gram23_run0_eq (box5148_6_gram23_run8_eq)

private def box5148_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram23_run8 0 0 3 10 (-110862914038572) false).map Grid.toRows)
private def box5148_6_gram23_left : Option (Grid 12) := box5148_6_gram23_leftRows.map Grid.ofRows
private theorem box5148_6_gram23_left_eq : splitChild? row5148Orientation.signs box5148_6_gram23_run8 0 0 3 10 (-110862914038572) false = box5148_6_gram23_left := by decide +kernel

private def box5148_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram23_run8 0 0 3 10 (-110862914038572) true).map Grid.toRows)
private def box5148_6_gram23_right : Option (Grid 12) := box5148_6_gram23_rightRows.map Grid.ofRows
private theorem box5148_6_gram23_right_eq : splitChild? row5148Orientation.signs box5148_6_gram23_run8 0 0 3 10 (-110862914038572) true = box5148_6_gram23_right := by decide +kernel

private def box5148_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram23_left.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321423042a8a38787a3a48382634031432142a883a7a38787a382a3a483a6324210))).map Grid.toRows)
private def box5148_6_gram24_run0 : Option (Grid 12) := box5148_6_gram24_run0Rows.map Grid.ofRows
private theorem box5148_6_gram24_run0_eq : (box5148_6_gram23_left.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321423042a8a38787a3a48382634031432142a883a7a38787a382a3a483a6324210)) = box5148_6_gram24_run0 := by decide +kernel

private def box5148_6_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram24_run0.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321423042a8a38787a3a483826340314321))).map Grid.toRows)
private def box5148_6_gram24_run8 : Option (Grid 12) := box5148_6_gram24_run8Rows.map Grid.ofRows
private theorem box5148_6_gram24_run8_eq : (box5148_6_gram24_run0.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321423042a8a38787a3a483826340314321)) = box5148_6_gram24_run8 := by decide +kernel

private def box5148_6_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram24_run8.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321))).map Grid.toRows)
private def box5148_6_gram24_run16 : Option (Grid 12) := box5148_6_gram24_run16Rows.map Grid.ofRows
private theorem box5148_6_gram24_run16_eq : (box5148_6_gram24_run8.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321)) = box5148_6_gram24_run16 := by decide +kernel

private def box5148_6_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram24_run16.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8))).map Grid.toRows)
private def box5148_6_gram24_run24 : Option (Grid 12) := box5148_6_gram24_run24Rows.map Grid.ofRows
private theorem box5148_6_gram24_run24_eq : (box5148_6_gram24_run16.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8)) = box5148_6_gram24_run24 := by decide +kernel

private def box5148_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram24_run24.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a2816280625062))).map Grid.toRows)
private def box5148_6_gram24_run32 : Option (Grid 12) := box5148_6_gram24_run32Rows.map Grid.ofRows
private theorem box5148_6_gram24_run32_eq : (box5148_6_gram24_run24.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a2816280625062)) = box5148_6_gram24_run32 := by decide +kernel

private def box5148_6_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram24_run32.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120))).map Grid.toRows)
private def box5148_6_gram24_run40 : Option (Grid 12) := box5148_6_gram24_run40Rows.map Grid.ofRows
private theorem box5148_6_gram24_run40_eq : (box5148_6_gram24_run32.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120)) = box5148_6_gram24_run40 := by decide +kernel

private def box5148_6_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram24_run40.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a04380438062))).map Grid.toRows)
private def box5148_6_gram24_run48 : Option (Grid 12) := box5148_6_gram24_run48Rows.map Grid.ofRows
private theorem box5148_6_gram24_run48_eq : (box5148_6_gram24_run40.bind (run row5148Orientation.signs 8 0x51405430513054205320432053a750a74283a08370834083a04380438062)) = box5148_6_gram24_run48 := by decide +kernel

private def box5148_6_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram24_run48.bind (run row5148Orientation.signs 7 0x51405430513054205320432053a7))).map Grid.toRows)
private def box5148_6_gram24_run56 : Option (Grid 12) := box5148_6_gram24_run56Rows.map Grid.ofRows
private theorem box5148_6_gram24_run56_eq : (box5148_6_gram24_run48.bind (run row5148Orientation.signs 7 0x51405430513054205320432053a7)) = box5148_6_gram24_run56 := by decide +kernel

private theorem box5148_6_gram24_run : box5148_6_gram23_left.bind (run row5148Orientation.signs 63 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321423042a8a38787a3a48382634031432142a883a7a38787a382a3a483a6324210) = box5148_6_gram24_run56 :=
  run_from_eq row5148Orientation.signs 8 55 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321423042a8a38787a3a48382634031432142a883a7a38787a382a3a483a6324210 box5148_6_gram24_run0_eq (run_from_eq row5148Orientation.signs 8 47 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321423042a8a38787a3a483826340314321 box5148_6_gram24_run8_eq (run_from_eq row5148Orientation.signs 8 39 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321 box5148_6_gram24_run16_eq (run_from_eq row5148Orientation.signs 8 31 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8 box5148_6_gram24_run24_eq (run_from_eq row5148Orientation.signs 8 23 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a2816280625062 box5148_6_gram24_run32_eq (run_from_eq row5148Orientation.signs 8 15 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120 box5148_6_gram24_run40_eq (run_from_eq row5148Orientation.signs 8 7 0x51405430513054205320432053a750a74283a08370834083a04380438062 box5148_6_gram24_run48_eq (box5148_6_gram24_run56_eq)))))))

def box5148_6_gram24 : Tree 12 := .close 63 0x51405430513054205320432053a750a74283a08370834083a0438043806250628241403165214321758042305120428370838143804385a281628062506251428241a031803140314321423042a8a38787a3a483814365a2816240314321423042a8a38787a3a48382634031432142a883a7a38787a382a3a483a6324210
private theorem box5148_6_gram24_checked : box5148_6_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram24_run (by decide +kernel)

private def box5148_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram23_right.bind (run row5148Orientation.signs 2 0x87a34210))).map Grid.toRows)
private def box5148_6_gram25_run0 : Option (Grid 12) := box5148_6_gram25_run0Rows.map Grid.ofRows
private theorem box5148_6_gram25_run0_eq : (box5148_6_gram23_right.bind (run row5148Orientation.signs 2 0x87a34210)) = box5148_6_gram25_run0 := by decide +kernel

private theorem box5148_6_gram25_run : box5148_6_gram23_right.bind (run row5148Orientation.signs 2 0x87a34210) = box5148_6_gram25_run0 :=
  box5148_6_gram25_run0_eq

private def box5148_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram25_run0 0 0 2 10 (183085206186909) false).map Grid.toRows)
private def box5148_6_gram25_left : Option (Grid 12) := box5148_6_gram25_leftRows.map Grid.ofRows
private theorem box5148_6_gram25_left_eq : splitChild? row5148Orientation.signs box5148_6_gram25_run0 0 0 2 10 (183085206186909) false = box5148_6_gram25_left := by decide +kernel

private def box5148_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram25_run0 0 0 2 10 (183085206186909) true).map Grid.toRows)
private def box5148_6_gram25_right : Option (Grid 12) := box5148_6_gram25_rightRows.map Grid.ofRows
private theorem box5148_6_gram25_right_eq : splitChild? row5148Orientation.signs box5148_6_gram25_run0 0 0 2 10 (183085206186909) true = box5148_6_gram25_right := by decide +kernel

private def box5148_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram25_left.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a48374838243514240314321423042a8a483a431a031403143214230512053625062a1324031432142a865a2a162))).map Grid.toRows)
private def box5148_6_gram26_run0 : Option (Grid 12) := box5148_6_gram26_run0Rows.map Grid.ofRows
private theorem box5148_6_gram26_run0_eq : (box5148_6_gram25_left.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a48374838243514240314321423042a8a483a431a031403143214230512053625062a1324031432142a865a2a162)) = box5148_6_gram26_run0 := by decide +kernel

private def box5148_6_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram26_run0.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a48374838243514240314321423042a8a483a431a0314031432142305120))).map Grid.toRows)
private def box5148_6_gram26_run8 : Option (Grid 12) := box5148_6_gram26_run8Rows.map Grid.ofRows
private theorem box5148_6_gram26_run8_eq : (box5148_6_gram26_run0.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a48374838243514240314321423042a8a483a431a0314031432142305120)) = box5148_6_gram26_run8 := by decide +kernel

private def box5148_6_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram26_run8.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a483748382435142403143214230))).map Grid.toRows)
private def box5148_6_gram26_run16 : Option (Grid 12) := box5148_6_gram26_run16Rows.map Grid.ofRows
private theorem box5148_6_gram26_run16_eq : (box5148_6_gram26_run8.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a483748382435142403143214230)) = box5148_6_gram26_run16 := by decide +kernel

private def box5148_6_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram26_run16.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a3))).map Grid.toRows)
private def box5148_6_gram26_run24 : Option (Grid 12) := box5148_6_gram26_run24Rows.map Grid.ofRows
private theorem box5148_6_gram26_run24_eq : (box5148_6_gram26_run16.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a3)) = box5148_6_gram26_run24 := by decide +kernel

private def box5148_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram26_run24.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a432))).map Grid.toRows)
private def box5148_6_gram26_run32 : Option (Grid 12) := box5148_6_gram26_run32Rows.map Grid.ofRows
private theorem box5148_6_gram26_run32_eq : (box5148_6_gram26_run24.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a432)) = box5148_6_gram26_run32 := by decide +kernel

private def box5148_6_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram26_run32.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043))).map Grid.toRows)
private def box5148_6_gram26_run40 : Option (Grid 12) := box5148_6_gram26_run40Rows.map Grid.ofRows
private theorem box5148_6_gram26_run40_eq : (box5148_6_gram26_run32.bind (run row5148Orientation.signs 8 0x5430542042a840a853a750a7a084a483408375438243a043)) = box5148_6_gram26_run40 := by decide +kernel

private def box5148_6_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram26_run40.bind (run row5148Orientation.signs 4 0x5430542042a840a8))).map Grid.toRows)
private def box5148_6_gram26_run48 : Option (Grid 12) := box5148_6_gram26_run48Rows.map Grid.ofRows
private theorem box5148_6_gram26_run48_eq : (box5148_6_gram26_run40.bind (run row5148Orientation.signs 4 0x5430542042a840a8)) = box5148_6_gram26_run48 := by decide +kernel

private theorem box5148_6_gram26_run : box5148_6_gram25_left.bind (run row5148Orientation.signs 52 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a48374838243514240314321423042a8a483a431a031403143214230512053625062a1324031432142a865a2a162) = box5148_6_gram26_run48 :=
  run_from_eq row5148Orientation.signs 8 44 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a48374838243514240314321423042a8a483a431a031403143214230512053625062a1324031432142a865a2a162 box5148_6_gram26_run0_eq (run_from_eq row5148Orientation.signs 8 36 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a48374838243514240314321423042a8a483a431a0314031432142305120 box5148_6_gram26_run8_eq (run_from_eq row5148Orientation.signs 8 28 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a483748382435142403143214230 box5148_6_gram26_run16_eq (run_from_eq row5148Orientation.signs 8 20 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a3 box5148_6_gram26_run24_eq (run_from_eq row5148Orientation.signs 8 12 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a432 box5148_6_gram26_run32_eq (run_from_eq row5148Orientation.signs 8 4 0x5430542042a840a853a750a7a084a483408375438243a043 box5148_6_gram26_run40_eq (box5148_6_gram26_run48_eq))))))

def box5148_6_gram26 : Tree 12 := .close 52 0x5430542042a840a853a750a7a084a483408375438243a043804354a253a25362806250625342a4324031652143217540423074a842a874a354a3a48374838243514240314321423042a8a483a431a031403143214230512053625062a1324031432142a865a2a162
private theorem box5148_6_gram26_checked : box5148_6_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram26_run (by decide +kernel)

private def box5148_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram25_right.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a253628162806250624031432142a882a365a2a652a632))).map Grid.toRows)
private def box5148_6_gram27_run0 : Option (Grid 12) := box5148_6_gram27_run0Rows.map Grid.ofRows
private theorem box5148_6_gram27_run0_eq : (box5148_6_gram25_right.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a253628162806250624031432142a882a365a2a652a632)) = box5148_6_gram27_run0 := by decide +kernel

private def box5148_6_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram27_run0.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a2536281628062))).map Grid.toRows)
private def box5148_6_gram27_run8 : Option (Grid 12) := box5148_6_gram27_run8Rows.map Grid.ofRows
private theorem box5148_6_gram27_run8_eq : (box5148_6_gram27_run0.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a2536281628062)) = box5148_6_gram27_run8 := by decide +kernel

private def box5148_6_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram27_run8.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031))).map Grid.toRows)
private def box5148_6_gram27_run16 : Option (Grid 12) := box5148_6_gram27_run16Rows.map Grid.ofRows
private theorem box5148_6_gram27_run16_eq : (box5148_6_gram27_run8.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031)) = box5148_6_gram27_run16 := by decide +kernel

private def box5148_6_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram27_run16.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321))).map Grid.toRows)
private def box5148_6_gram27_run24 : Option (Grid 12) := box5148_6_gram27_run24Rows.map Grid.ofRows
private theorem box5148_6_gram27_run24_eq : (box5148_6_gram27_run16.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321)) = box5148_6_gram27_run24 := by decide +kernel

private def box5148_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram27_run24.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483))).map Grid.toRows)
private def box5148_6_gram27_run32 : Option (Grid 12) := box5148_6_gram27_run32Rows.map Grid.ofRows
private theorem box5148_6_gram27_run32_eq : (box5148_6_gram27_run24.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483)) = box5148_6_gram27_run32 := by decide +kernel

private def box5148_6_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram27_run32.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8))).map Grid.toRows)
private def box5148_6_gram27_run40 : Option (Grid 12) := box5148_6_gram27_run40Rows.map Grid.ofRows
private theorem box5148_6_gram27_run40_eq : (box5148_6_gram27_run32.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8)) = box5148_6_gram27_run40 := by decide +kernel

private def box5148_6_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram27_run40.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243))).map Grid.toRows)
private def box5148_6_gram27_run48 : Option (Grid 12) := box5148_6_gram27_run48Rows.map Grid.ofRows
private theorem box5148_6_gram27_run48_eq : (box5148_6_gram27_run40.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243)) = box5148_6_gram27_run48 := by decide +kernel

private def box5148_6_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram27_run48.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532))).map Grid.toRows)
private def box5148_6_gram27_run56 : Option (Grid 12) := box5148_6_gram27_run56Rows.map Grid.ofRows
private theorem box5148_6_gram27_run56_eq : (box5148_6_gram27_run48.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532)) = box5148_6_gram27_run56 := by decide +kernel

private def box5148_6_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram27_run56.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a3758354835083))).map Grid.toRows)
private def box5148_6_gram27_run64 : Option (Grid 12) := box5148_6_gram27_run64Rows.map Grid.ofRows
private theorem box5148_6_gram27_run64_eq : (box5148_6_gram27_run56.bind (run row5148Orientation.signs 8 0x5430532054b953a7b58685a3758354835083)) = box5148_6_gram27_run64 := by decide +kernel

private def box5148_6_gram27_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram27_run64.bind (run row5148Orientation.signs 1 0x5430))).map Grid.toRows)
private def box5148_6_gram27_run72 : Option (Grid 12) := box5148_6_gram27_run72Rows.map Grid.ofRows
private theorem box5148_6_gram27_run72_eq : (box5148_6_gram27_run64.bind (run row5148Orientation.signs 1 0x5430)) = box5148_6_gram27_run72 := by decide +kernel

private theorem box5148_6_gram27_run : box5148_6_gram25_right.bind (run row5148Orientation.signs 73 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a253628162806250624031432142a882a365a2a652a632) = box5148_6_gram27_run72 :=
  run_from_eq row5148Orientation.signs 8 65 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a253628162806250624031432142a882a365a2a652a632 box5148_6_gram27_run0_eq (run_from_eq row5148Orientation.signs 8 57 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a2536281628062 box5148_6_gram27_run8_eq (run_from_eq row5148Orientation.signs 8 49 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031 box5148_6_gram27_run16_eq (run_from_eq row5148Orientation.signs 8 41 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321 box5148_6_gram27_run24_eq (run_from_eq row5148Orientation.signs 8 33 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483 box5148_6_gram27_run32_eq (run_from_eq row5148Orientation.signs 8 25 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8 box5148_6_gram27_run40_eq (run_from_eq row5148Orientation.signs 8 17 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243 box5148_6_gram27_run48_eq (run_from_eq row5148Orientation.signs 8 9 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532 box5148_6_gram27_run56_eq (run_from_eq row5148Orientation.signs 8 1 0x5430532054b953a7b58685a3758354835083 box5148_6_gram27_run64_eq (box5148_6_gram27_run72_eq)))))))))

def box5148_6_gram27 : Tree 12 := .close 73 0x5430532054b953a7b58685a375835483508340838043536280625062b83285326532b43282414321423053a7758342838243814385a28162403143217580423042a8a4838243806282414321423042a8a483814340314321423042a8a48340314321423042a8a48340314321423053a74031432175804230421085a253628162806250624031432142a882a365a2a652a632
private theorem box5148_6_gram27_checked : box5148_6_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram27_run (by decide +kernel)

def box5148_6_gram25 : Tree 12 := .split 2 0x87a34210 2 10 (183085206186909) box5148_6_gram26 box5148_6_gram27
private theorem box5148_6_gram25_checked : box5148_6_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram25_run box5148_6_gram25_left_eq box5148_6_gram25_right_eq box5148_6_gram26_checked box5148_6_gram27_checked

def box5148_6_gram23 : Tree 12 := .split 10 0x6032213032108263403121303210213032102130 3 10 (-110862914038572) box5148_6_gram24 box5148_6_gram25
private theorem box5148_6_gram23_checked : box5148_6_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram23_run box5148_6_gram23_left_eq box5148_6_gram23_right_eq box5148_6_gram24_checked box5148_6_gram25_checked

def box5148_6_gram17 : Tree 12 := .split 1 0xa652 2 3 (81195570100746) box5148_6_gram18 box5148_6_gram23
private theorem box5148_6_gram17_checked : box5148_6_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram17_run box5148_6_gram17_left_eq box5148_6_gram17_right_eq box5148_6_gram18_checked box5148_6_gram23_checked

def box5148_6_gram9 : Tree 12 := .split 6 0xa38787a3a683a387a483a163 2 10 (159796477886776) box5148_6_gram10 box5148_6_gram17
private theorem box5148_6_gram9_checked : box5148_6_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_6_gram9_run box5148_6_gram9_left_eq box5148_6_gram9_right_eq box5148_6_gram10_checked box5148_6_gram17_checked

private def box5148_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_6_gram28_run0 : Option (Grid 12) := box5148_6_gram28_run0Rows.map Grid.ofRows
private theorem box5148_6_gram28_run0_eq : (box5148_6_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_6_gram28_run0 := by decide +kernel

private theorem box5148_6_gram28_run : box5148_6_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_6_gram28_run0 :=
  box5148_6_gram28_run0_eq

private def box5148_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram28_run0 0 0 2 10 (159796477886776) false).map Grid.toRows)
private def box5148_6_gram28_left : Option (Grid 12) := box5148_6_gram28_leftRows.map Grid.ofRows
private theorem box5148_6_gram28_left_eq : splitChild? row5148Orientation.signs box5148_6_gram28_run0 0 0 2 10 (159796477886776) false = box5148_6_gram28_left := by decide +kernel

private def box5148_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram28_run0 0 0 2 10 (159796477886776) true).map Grid.toRows)
private def box5148_6_gram28_right : Option (Grid 12) := box5148_6_gram28_rightRows.map Grid.ofRows
private theorem box5148_6_gram28_right_eq : splitChild? row5148Orientation.signs box5148_6_gram28_run0 0 0 2 10 (159796477886776) true = box5148_6_gram28_right := by decide +kernel

private def box5148_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram28_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32))).map Grid.toRows)
private def box5148_6_gram29_run0 : Option (Grid 12) := box5148_6_gram29_run0Rows.map Grid.ofRows
private theorem box5148_6_gram29_run0_eq : (box5148_6_gram28_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32)) = box5148_6_gram29_run0 := by decide +kernel

private theorem box5148_6_gram29_run : box5148_6_gram28_left.bind (run row5148Orientation.signs 3 0xa062a6b2ba32) = box5148_6_gram29_run0 :=
  box5148_6_gram29_run0_eq

private def box5148_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram29_run0 0 0 2 3 (81195570100746) false).map Grid.toRows)
private def box5148_6_gram29_left : Option (Grid 12) := box5148_6_gram29_leftRows.map Grid.ofRows
private theorem box5148_6_gram29_left_eq : splitChild? row5148Orientation.signs box5148_6_gram29_run0 0 0 2 3 (81195570100746) false = box5148_6_gram29_left := by decide +kernel

private def box5148_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram29_run0 0 0 2 3 (81195570100746) true).map Grid.toRows)
private def box5148_6_gram29_right : Option (Grid 12) := box5148_6_gram29_rightRows.map Grid.ofRows
private theorem box5148_6_gram29_right_eq : splitChild? row5148Orientation.signs box5148_6_gram29_run0 0 0 2 3 (81195570100746) true = box5148_6_gram29_right := by decide +kernel

private def box5148_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram29_left.bind (run row5148Orientation.signs 3 0x32a882a38263))).map Grid.toRows)
private def box5148_6_gram30_run0 : Option (Grid 12) := box5148_6_gram30_run0Rows.map Grid.ofRows
private theorem box5148_6_gram30_run0_eq : (box5148_6_gram29_left.bind (run row5148Orientation.signs 3 0x32a882a38263)) = box5148_6_gram30_run0 := by decide +kernel

private theorem box5148_6_gram30_run : box5148_6_gram29_left.bind (run row5148Orientation.signs 3 0x32a882a38263) = box5148_6_gram30_run0 :=
  box5148_6_gram30_run0_eq

def box5148_6_gram30 : Tree 12 := .close 3 0x32a882a38263
private theorem box5148_6_gram30_checked : box5148_6_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram30_run (by decide +kernel)

private def box5148_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram29_right.bind (run row5148Orientation.signs 8 0xa320a0b7b0a6b063a6b2ba32a632a6303210a032603221303210b3622130))).map Grid.toRows)
private def box5148_6_gram31_run0 : Option (Grid 12) := box5148_6_gram31_run0Rows.map Grid.ofRows
private theorem box5148_6_gram31_run0_eq : (box5148_6_gram29_right.bind (run row5148Orientation.signs 8 0xa320a0b7b0a6b063a6b2ba32a632a6303210a032603221303210b3622130)) = box5148_6_gram31_run0 := by decide +kernel

private def box5148_6_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram31_run0.bind (run row5148Orientation.signs 7 0xa320a0b7b0a6b063a6b2ba32a632))).map Grid.toRows)
private def box5148_6_gram31_run8 : Option (Grid 12) := box5148_6_gram31_run8Rows.map Grid.ofRows
private theorem box5148_6_gram31_run8_eq : (box5148_6_gram31_run0.bind (run row5148Orientation.signs 7 0xa320a0b7b0a6b063a6b2ba32a632)) = box5148_6_gram31_run8 := by decide +kernel

private theorem box5148_6_gram31_run : box5148_6_gram29_right.bind (run row5148Orientation.signs 15 0xa320a0b7b0a6b063a6b2ba32a632a6303210a032603221303210b3622130) = box5148_6_gram31_run8 :=
  run_from_eq row5148Orientation.signs 8 7 0xa320a0b7b0a6b063a6b2ba32a632a6303210a032603221303210b3622130 box5148_6_gram31_run0_eq (box5148_6_gram31_run8_eq)

def box5148_6_gram31 : Tree 12 := .close 15 0xa320a0b7b0a6b063a6b2ba32a632a6303210a032603221303210b3622130
private theorem box5148_6_gram31_checked : box5148_6_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram31_run (by decide +kernel)

def box5148_6_gram29 : Tree 12 := .split 3 0xa062a6b2ba32 2 3 (81195570100746) box5148_6_gram30 box5148_6_gram31
private theorem box5148_6_gram29_checked : box5148_6_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box5148_6_gram29_run box5148_6_gram29_left_eq box5148_6_gram29_right_eq box5148_6_gram30_checked box5148_6_gram31_checked

private def box5148_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram28_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_6_gram32_run0 : Option (Grid 12) := box5148_6_gram32_run0Rows.map Grid.ofRows
private theorem box5148_6_gram32_run0_eq : (box5148_6_gram28_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_6_gram32_run0 := by decide +kernel

private theorem box5148_6_gram32_run : box5148_6_gram28_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_6_gram32_run0 :=
  box5148_6_gram32_run0_eq

private def box5148_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram32_run0 0 0 2 3 (81195570100746) false).map Grid.toRows)
private def box5148_6_gram32_left : Option (Grid 12) := box5148_6_gram32_leftRows.map Grid.ofRows
private theorem box5148_6_gram32_left_eq : splitChild? row5148Orientation.signs box5148_6_gram32_run0 0 0 2 3 (81195570100746) false = box5148_6_gram32_left := by decide +kernel

private def box5148_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram32_run0 0 0 2 3 (81195570100746) true).map Grid.toRows)
private def box5148_6_gram32_right : Option (Grid 12) := box5148_6_gram32_rightRows.map Grid.ofRows
private theorem box5148_6_gram32_right_eq : splitChild? row5148Orientation.signs box5148_6_gram32_run0 0 0 2 3 (81195570100746) true = box5148_6_gram32_right := by decide +kernel

private def box5148_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram32_left.bind (run row5148Orientation.signs 8 0x326161302130b06385a2603232618263b362))).map Grid.toRows)
private def box5148_6_gram33_run0 : Option (Grid 12) := box5148_6_gram33_run0Rows.map Grid.ofRows
private theorem box5148_6_gram33_run0_eq : (box5148_6_gram32_left.bind (run row5148Orientation.signs 8 0x326161302130b06385a2603232618263b362)) = box5148_6_gram33_run0 := by decide +kernel

private def box5148_6_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram33_run0.bind (run row5148Orientation.signs 1 0x3261))).map Grid.toRows)
private def box5148_6_gram33_run8 : Option (Grid 12) := box5148_6_gram33_run8Rows.map Grid.ofRows
private theorem box5148_6_gram33_run8_eq : (box5148_6_gram33_run0.bind (run row5148Orientation.signs 1 0x3261)) = box5148_6_gram33_run8 := by decide +kernel

private theorem box5148_6_gram33_run : box5148_6_gram32_left.bind (run row5148Orientation.signs 9 0x326161302130b06385a2603232618263b362) = box5148_6_gram33_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x326161302130b06385a2603232618263b362 box5148_6_gram33_run0_eq (box5148_6_gram33_run8_eq)

private def box5148_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram33_run8 0 0 3 10 (-51179151512125) false).map Grid.toRows)
private def box5148_6_gram33_left : Option (Grid 12) := box5148_6_gram33_leftRows.map Grid.ofRows
private theorem box5148_6_gram33_left_eq : splitChild? row5148Orientation.signs box5148_6_gram33_run8 0 0 3 10 (-51179151512125) false = box5148_6_gram33_left := by decide +kernel

private def box5148_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram33_run8 0 0 3 10 (-51179151512125) true).map Grid.toRows)
private def box5148_6_gram33_right : Option (Grid 12) := box5148_6_gram33_rightRows.map Grid.ofRows
private theorem box5148_6_gram33_right_eq : splitChild? row5148Orientation.signs box5148_6_gram33_run8 0 0 3 10 (-51179151512125) true = box5148_6_gram33_right := by decide +kernel

private theorem box5148_6_gram34_run : box5148_6_gram33_left.bind (run row5148Orientation.signs 0 0x0) = box5148_6_gram33_left :=
  run_from_zero row5148Orientation.signs 0 box5148_6_gram33_left

private def box5148_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram33_left 0 0 2 10 (183085206186909) false).map Grid.toRows)
private def box5148_6_gram34_left : Option (Grid 12) := box5148_6_gram34_leftRows.map Grid.ofRows
private theorem box5148_6_gram34_left_eq : splitChild? row5148Orientation.signs box5148_6_gram33_left 0 0 2 10 (183085206186909) false = box5148_6_gram34_left := by decide +kernel

private def box5148_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram33_left 0 0 2 10 (183085206186909) true).map Grid.toRows)
private def box5148_6_gram34_right : Option (Grid 12) := box5148_6_gram34_rightRows.map Grid.ofRows
private theorem box5148_6_gram34_right_eq : splitChild? row5148Orientation.signs box5148_6_gram33_left 0 0 2 10 (183085206186909) true = box5148_6_gram34_right := by decide +kernel

private def box5148_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram34_left.bind (run row5148Orientation.signs 8 0xa032a320a0b7328682a3a062ba32a632))).map Grid.toRows)
private def box5148_6_gram35_run0 : Option (Grid 12) := box5148_6_gram35_run0Rows.map Grid.ofRows
private theorem box5148_6_gram35_run0_eq : (box5148_6_gram34_left.bind (run row5148Orientation.signs 8 0xa032a320a0b7328682a3a062ba32a632)) = box5148_6_gram35_run0 := by decide +kernel

private theorem box5148_6_gram35_run : box5148_6_gram34_left.bind (run row5148Orientation.signs 8 0xa032a320a0b7328682a3a062ba32a632) = box5148_6_gram35_run0 :=
  box5148_6_gram35_run0_eq

def box5148_6_gram35 : Tree 12 := .close 8 0xa032a320a0b7328682a3a062ba32a632
private theorem box5148_6_gram35_checked : box5148_6_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram35_run (by decide +kernel)

private def box5148_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram34_right.bind (run row5148Orientation.signs 6 0xb0a8ba32b832b3a782a3ba32))).map Grid.toRows)
private def box5148_6_gram36_run0 : Option (Grid 12) := box5148_6_gram36_run0Rows.map Grid.ofRows
private theorem box5148_6_gram36_run0_eq : (box5148_6_gram34_right.bind (run row5148Orientation.signs 6 0xb0a8ba32b832b3a782a3ba32)) = box5148_6_gram36_run0 := by decide +kernel

private theorem box5148_6_gram36_run : box5148_6_gram34_right.bind (run row5148Orientation.signs 6 0xb0a8ba32b832b3a782a3ba32) = box5148_6_gram36_run0 :=
  box5148_6_gram36_run0_eq

def box5148_6_gram36 : Tree 12 := .close 6 0xb0a8ba32b832b3a782a3ba32
private theorem box5148_6_gram36_checked : box5148_6_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram36_run (by decide +kernel)

def box5148_6_gram34 : Tree 12 := .split 0 0x0 2 10 (183085206186909) box5148_6_gram35 box5148_6_gram36
private theorem box5148_6_gram34_checked : box5148_6_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box5148_6_gram34_run box5148_6_gram34_left_eq box5148_6_gram34_right_eq box5148_6_gram35_checked box5148_6_gram36_checked

private def box5148_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram33_right.bind (run row5148Orientation.signs 4 0x5320506265a253a7))).map Grid.toRows)
private def box5148_6_gram37_run0 : Option (Grid 12) := box5148_6_gram37_run0Rows.map Grid.ofRows
private theorem box5148_6_gram37_run0_eq : (box5148_6_gram33_right.bind (run row5148Orientation.signs 4 0x5320506265a253a7)) = box5148_6_gram37_run0 := by decide +kernel

private theorem box5148_6_gram37_run : box5148_6_gram33_right.bind (run row5148Orientation.signs 4 0x5320506265a253a7) = box5148_6_gram37_run0 :=
  box5148_6_gram37_run0_eq

private def box5148_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram37_run0 0 0 2 10 (183085206186909) false).map Grid.toRows)
private def box5148_6_gram37_left : Option (Grid 12) := box5148_6_gram37_leftRows.map Grid.ofRows
private theorem box5148_6_gram37_left_eq : splitChild? row5148Orientation.signs box5148_6_gram37_run0 0 0 2 10 (183085206186909) false = box5148_6_gram37_left := by decide +kernel

private def box5148_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram37_run0 0 0 2 10 (183085206186909) true).map Grid.toRows)
private def box5148_6_gram37_right : Option (Grid 12) := box5148_6_gram37_rightRows.map Grid.ofRows
private theorem box5148_6_gram37_right_eq : splitChild? row5148Orientation.signs box5148_6_gram37_run0 0 0 2 10 (183085206186909) true = box5148_6_gram37_right := by decide +kernel

private def box5148_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram37_left.bind (run row5148Orientation.signs 1 0x82a3))).map Grid.toRows)
private def box5148_6_gram38_run0 : Option (Grid 12) := box5148_6_gram38_run0Rows.map Grid.ofRows
private theorem box5148_6_gram38_run0_eq : (box5148_6_gram37_left.bind (run row5148Orientation.signs 1 0x82a3)) = box5148_6_gram38_run0 := by decide +kernel

private theorem box5148_6_gram38_run : box5148_6_gram37_left.bind (run row5148Orientation.signs 1 0x82a3) = box5148_6_gram38_run0 :=
  box5148_6_gram38_run0_eq

def box5148_6_gram38 : Tree 12 := .close 1 0x82a3
private theorem box5148_6_gram38_checked : box5148_6_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram38_run (by decide +kernel)

private def box5148_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram37_right.bind (run row5148Orientation.signs 5 0x8362835285a382a353a2))).map Grid.toRows)
private def box5148_6_gram39_run0 : Option (Grid 12) := box5148_6_gram39_run0Rows.map Grid.ofRows
private theorem box5148_6_gram39_run0_eq : (box5148_6_gram37_right.bind (run row5148Orientation.signs 5 0x8362835285a382a353a2)) = box5148_6_gram39_run0 := by decide +kernel

private theorem box5148_6_gram39_run : box5148_6_gram37_right.bind (run row5148Orientation.signs 5 0x8362835285a382a353a2) = box5148_6_gram39_run0 :=
  box5148_6_gram39_run0_eq

def box5148_6_gram39 : Tree 12 := .close 5 0x8362835285a382a353a2
private theorem box5148_6_gram39_checked : box5148_6_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram39_run (by decide +kernel)

def box5148_6_gram37 : Tree 12 := .split 4 0x5320506265a253a7 2 10 (183085206186909) box5148_6_gram38 box5148_6_gram39
private theorem box5148_6_gram37_checked : box5148_6_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram37_run box5148_6_gram37_left_eq box5148_6_gram37_right_eq box5148_6_gram38_checked box5148_6_gram39_checked

def box5148_6_gram33 : Tree 12 := .split 9 0x326161302130b06385a2603232618263b362 3 10 (-51179151512125) box5148_6_gram34 box5148_6_gram37
private theorem box5148_6_gram33_checked : box5148_6_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box5148_6_gram33_run box5148_6_gram33_left_eq box5148_6_gram33_right_eq box5148_6_gram34_checked box5148_6_gram37_checked

private def box5148_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram32_right.bind (run row5148Orientation.signs 8 0xa183806240318263b36260324381213032102130321081622130))).map Grid.toRows)
private def box5148_6_gram40_run0 : Option (Grid 12) := box5148_6_gram40_run0Rows.map Grid.ofRows
private theorem box5148_6_gram40_run0_eq : (box5148_6_gram32_right.bind (run row5148Orientation.signs 8 0xa183806240318263b36260324381213032102130321081622130)) = box5148_6_gram40_run0 := by decide +kernel

private def box5148_6_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram40_run0.bind (run row5148Orientation.signs 5 0xa183806240318263b362))).map Grid.toRows)
private def box5148_6_gram40_run8 : Option (Grid 12) := box5148_6_gram40_run8Rows.map Grid.ofRows
private theorem box5148_6_gram40_run8_eq : (box5148_6_gram40_run0.bind (run row5148Orientation.signs 5 0xa183806240318263b362)) = box5148_6_gram40_run8 := by decide +kernel

private theorem box5148_6_gram40_run : box5148_6_gram32_right.bind (run row5148Orientation.signs 13 0xa183806240318263b36260324381213032102130321081622130) = box5148_6_gram40_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0xa183806240318263b36260324381213032102130321081622130 box5148_6_gram40_run0_eq (box5148_6_gram40_run8_eq)

private def box5148_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram40_run8 0 0 3 10 (-51179151512125) false).map Grid.toRows)
private def box5148_6_gram40_left : Option (Grid 12) := box5148_6_gram40_leftRows.map Grid.ofRows
private theorem box5148_6_gram40_left_eq : splitChild? row5148Orientation.signs box5148_6_gram40_run8 0 0 3 10 (-51179151512125) false = box5148_6_gram40_left := by decide +kernel

private def box5148_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram40_run8 0 0 3 10 (-51179151512125) true).map Grid.toRows)
private def box5148_6_gram40_right : Option (Grid 12) := box5148_6_gram40_rightRows.map Grid.ofRows
private theorem box5148_6_gram40_right_eq : splitChild? row5148Orientation.signs box5148_6_gram40_run8 0 0 3 10 (-51179151512125) true = box5148_6_gram40_right := by decide +kernel

private def box5148_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram40_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_6_gram41_run0 : Option (Grid 12) := box5148_6_gram41_run0Rows.map Grid.ofRows
private theorem box5148_6_gram41_run0_eq : (box5148_6_gram40_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_6_gram41_run0 := by decide +kernel

private theorem box5148_6_gram41_run : box5148_6_gram40_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_6_gram41_run0 :=
  box5148_6_gram41_run0_eq

private def box5148_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram41_run0 0 0 2 10 (183085206186909) false).map Grid.toRows)
private def box5148_6_gram41_left : Option (Grid 12) := box5148_6_gram41_leftRows.map Grid.ofRows
private theorem box5148_6_gram41_left_eq : splitChild? row5148Orientation.signs box5148_6_gram41_run0 0 0 2 10 (183085206186909) false = box5148_6_gram41_left := by decide +kernel

private def box5148_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram41_run0 0 0 2 10 (183085206186909) true).map Grid.toRows)
private def box5148_6_gram41_right : Option (Grid 12) := box5148_6_gram41_rightRows.map Grid.ofRows
private theorem box5148_6_gram41_right_eq : splitChild? row5148Orientation.signs box5148_6_gram41_run0 0 0 2 10 (183085206186909) true = box5148_6_gram41_right := by decide +kernel

private def box5148_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram41_left.bind (run row5148Orientation.signs 8 0xba60b0a7b063ba32a032b3a7a062ba32))).map Grid.toRows)
private def box5148_6_gram42_run0 : Option (Grid 12) := box5148_6_gram42_run0Rows.map Grid.ofRows
private theorem box5148_6_gram42_run0_eq : (box5148_6_gram41_left.bind (run row5148Orientation.signs 8 0xba60b0a7b063ba32a032b3a7a062ba32)) = box5148_6_gram42_run0 := by decide +kernel

private theorem box5148_6_gram42_run : box5148_6_gram41_left.bind (run row5148Orientation.signs 8 0xba60b0a7b063ba32a032b3a7a062ba32) = box5148_6_gram42_run0 :=
  box5148_6_gram42_run0_eq

def box5148_6_gram42 : Tree 12 := .close 8 0xba60b0a7b063ba32a032b3a7a062ba32
private theorem box5148_6_gram42_checked : box5148_6_gram42.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram42_run (by decide +kernel)

private def box5148_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram41_right.bind (run row5148Orientation.signs 8 0xa53253a77583758085a353a25362506285a265a2a652a632))).map Grid.toRows)
private def box5148_6_gram43_run0 : Option (Grid 12) := box5148_6_gram43_run0Rows.map Grid.ofRows
private theorem box5148_6_gram43_run0_eq : (box5148_6_gram41_right.bind (run row5148Orientation.signs 8 0xa53253a77583758085a353a25362506285a265a2a652a632)) = box5148_6_gram43_run0 := by decide +kernel

private def box5148_6_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram43_run0.bind (run row5148Orientation.signs 4 0xa53253a775837580))).map Grid.toRows)
private def box5148_6_gram43_run8 : Option (Grid 12) := box5148_6_gram43_run8Rows.map Grid.ofRows
private theorem box5148_6_gram43_run8_eq : (box5148_6_gram43_run0.bind (run row5148Orientation.signs 4 0xa53253a775837580)) = box5148_6_gram43_run8 := by decide +kernel

private theorem box5148_6_gram43_run : box5148_6_gram41_right.bind (run row5148Orientation.signs 12 0xa53253a77583758085a353a25362506285a265a2a652a632) = box5148_6_gram43_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0xa53253a77583758085a353a25362506285a265a2a652a632 box5148_6_gram43_run0_eq (box5148_6_gram43_run8_eq)

def box5148_6_gram43 : Tree 12 := .close 12 0xa53253a77583758085a353a25362506285a265a2a652a632
private theorem box5148_6_gram43_checked : box5148_6_gram43.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram43_run (by decide +kernel)

def box5148_6_gram41 : Tree 12 := .split 1 0x87a3 2 10 (183085206186909) box5148_6_gram42 box5148_6_gram43
private theorem box5148_6_gram41_checked : box5148_6_gram41.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box5148_6_gram41_run box5148_6_gram41_left_eq box5148_6_gram41_right_eq box5148_6_gram42_checked box5148_6_gram43_checked

private def box5148_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram40_right.bind (run row5148Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5148_6_gram44_run0 : Option (Grid 12) := box5148_6_gram44_run0Rows.map Grid.ofRows
private theorem box5148_6_gram44_run0_eq : (box5148_6_gram40_right.bind (run row5148Orientation.signs 1 0x4210)) = box5148_6_gram44_run0 := by decide +kernel

private theorem box5148_6_gram44_run : box5148_6_gram40_right.bind (run row5148Orientation.signs 1 0x4210) = box5148_6_gram44_run0 :=
  box5148_6_gram44_run0_eq

private def box5148_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram44_run0 0 0 2 10 (183085206186909) false).map Grid.toRows)
private def box5148_6_gram44_left : Option (Grid 12) := box5148_6_gram44_leftRows.map Grid.ofRows
private theorem box5148_6_gram44_left_eq : splitChild? row5148Orientation.signs box5148_6_gram44_run0 0 0 2 10 (183085206186909) false = box5148_6_gram44_left := by decide +kernel

private def box5148_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_6_gram44_run0 0 0 2 10 (183085206186909) true).map Grid.toRows)
private def box5148_6_gram44_right : Option (Grid 12) := box5148_6_gram44_rightRows.map Grid.ofRows
private theorem box5148_6_gram44_right_eq : splitChild? row5148Orientation.signs box5148_6_gram44_run0 0 0 2 10 (183085206186909) true = box5148_6_gram44_right := by decide +kernel

private def box5148_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram44_left.bind (run row5148Orientation.signs 7 0x816281428132213042a8328682a3))).map Grid.toRows)
private def box5148_6_gram45_run0 : Option (Grid 12) := box5148_6_gram45_run0Rows.map Grid.ofRows
private theorem box5148_6_gram45_run0_eq : (box5148_6_gram44_left.bind (run row5148Orientation.signs 7 0x816281428132213042a8328682a3)) = box5148_6_gram45_run0 := by decide +kernel

private theorem box5148_6_gram45_run : box5148_6_gram44_left.bind (run row5148Orientation.signs 7 0x816281428132213042a8328682a3) = box5148_6_gram45_run0 :=
  box5148_6_gram45_run0_eq

def box5148_6_gram45 : Tree 12 := .close 7 0x816281428132213042a8328682a3
private theorem box5148_6_gram45_checked : box5148_6_gram45.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram44_left = true :=
  Tree.checkToFrom_close_eq box5148_6_gram45_run (by decide +kernel)

private def box5148_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram44_right.bind (run row5148Orientation.signs 8 0x324142a8a483a431432142a882a3a162a652))).map Grid.toRows)
private def box5148_6_gram46_run0 : Option (Grid 12) := box5148_6_gram46_run0Rows.map Grid.ofRows
private theorem box5148_6_gram46_run0_eq : (box5148_6_gram44_right.bind (run row5148Orientation.signs 8 0x324142a8a483a431432142a882a3a162a652)) = box5148_6_gram46_run0 := by decide +kernel

private def box5148_6_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_6_gram46_run0.bind (run row5148Orientation.signs 1 0x3241))).map Grid.toRows)
private def box5148_6_gram46_run8 : Option (Grid 12) := box5148_6_gram46_run8Rows.map Grid.ofRows
private theorem box5148_6_gram46_run8_eq : (box5148_6_gram46_run0.bind (run row5148Orientation.signs 1 0x3241)) = box5148_6_gram46_run8 := by decide +kernel

private theorem box5148_6_gram46_run : box5148_6_gram44_right.bind (run row5148Orientation.signs 9 0x324142a8a483a431432142a882a3a162a652) = box5148_6_gram46_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x324142a8a483a431432142a882a3a162a652 box5148_6_gram46_run0_eq (box5148_6_gram46_run8_eq)

def box5148_6_gram46 : Tree 12 := .close 9 0x324142a8a483a431432142a882a3a162a652
private theorem box5148_6_gram46_checked : box5148_6_gram46.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram44_right = true :=
  Tree.checkToFrom_close_eq box5148_6_gram46_run (by decide +kernel)

def box5148_6_gram44 : Tree 12 := .split 1 0x4210 2 10 (183085206186909) box5148_6_gram45 box5148_6_gram46
private theorem box5148_6_gram44_checked : box5148_6_gram44.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram44_run box5148_6_gram44_left_eq box5148_6_gram44_right_eq box5148_6_gram45_checked box5148_6_gram46_checked

def box5148_6_gram40 : Tree 12 := .split 13 0xa183806240318263b36260324381213032102130321081622130 3 10 (-51179151512125) box5148_6_gram41 box5148_6_gram44
private theorem box5148_6_gram40_checked : box5148_6_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram40_run box5148_6_gram40_left_eq box5148_6_gram40_right_eq box5148_6_gram41_checked box5148_6_gram44_checked

def box5148_6_gram32 : Tree 12 := .split 1 0xa652 2 3 (81195570100746) box5148_6_gram33 box5148_6_gram40
private theorem box5148_6_gram32_checked : box5148_6_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram32_run box5148_6_gram32_left_eq box5148_6_gram32_right_eq box5148_6_gram33_checked box5148_6_gram40_checked

def box5148_6_gram28 : Tree 12 := .split 2 0x53a7a073 2 10 (159796477886776) box5148_6_gram29 box5148_6_gram32
private theorem box5148_6_gram28_checked : box5148_6_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram28_run box5148_6_gram28_left_eq box5148_6_gram28_right_eq box5148_6_gram29_checked box5148_6_gram32_checked

def box5148_6_gram8 : Tree 12 := .split 13 0x3210213032106032326121303210326121303210326121303210 3 10 (-82294194938272) box5148_6_gram9 box5148_6_gram28
private theorem box5148_6_gram8_checked : box5148_6_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_6_gram8_run box5148_6_gram8_left_eq box5148_6_gram8_right_eq box5148_6_gram9_checked box5148_6_gram28_checked

def box5148_6_gram0 : Tree 12 := .split 5 0x326121303210a4834381 2 10 (113219021286510) box5148_6_gram1 box5148_6_gram8
private theorem box5148_6_gram0_checked : box5148_6_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_6_start = true :=
  Tree.checkToFrom_split_eq box5148_6_gram0_run box5148_6_gram0_left_eq box5148_6_gram0_right_eq box5148_6_gram1_checked box5148_6_gram8_checked

def box5148_6 : CoherenceTree 12 := .box box5148_6_gram0

theorem box5148_6_checked : box5148_6.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box5148_6_gram0)
    box5148_6_start_eq box5148_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
