module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5148Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5148 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5148_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5148Pattern row5148Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box5148_7_start : Option (Grid 12) := box5148_7_startRows.map Grid.ofRows
private theorem box5148_7_start_eq : (some (angleStart row5148Pattern row5148Cuts (206373934487043, 206743370393976))) = box5148_7_start := by decide +kernel

private def box5148_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_start.bind (run row5148Orientation.signs 4 0x32612130a4834381))).map Grid.toRows)
private def box5148_7_gram0_run0 : Option (Grid 12) := box5148_7_gram0_run0Rows.map Grid.ofRows
private theorem box5148_7_gram0_run0_eq : (box5148_7_start.bind (run row5148Orientation.signs 4 0x32612130a4834381)) = box5148_7_gram0_run0 := by decide +kernel

private theorem box5148_7_gram0_run : box5148_7_start.bind (run row5148Orientation.signs 4 0x32612130a4834381) = box5148_7_gram0_run0 :=
  box5148_7_gram0_run0_eq

private def box5148_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram0_run0 0 0 2 10 (113944985933378) false).map Grid.toRows)
private def box5148_7_gram0_left : Option (Grid 12) := box5148_7_gram0_leftRows.map Grid.ofRows
private theorem box5148_7_gram0_left_eq : splitChild? row5148Orientation.signs box5148_7_gram0_run0 0 0 2 10 (113944985933378) false = box5148_7_gram0_left := by decide +kernel

private def box5148_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram0_run0 0 0 2 10 (113944985933378) true).map Grid.toRows)
private def box5148_7_gram0_right : Option (Grid 12) := box5148_7_gram0_rightRows.map Grid.ofRows
private theorem box5148_7_gram0_right_eq : splitChild? row5148Orientation.signs box5148_7_gram0_run0 0 0 2 10 (113944985933378) true = box5148_7_gram0_right := by decide +kernel

private def box5148_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram0_left.bind (run row5148Orientation.signs 8 0xb3626032321021303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5148_7_gram1_run0 : Option (Grid 12) := box5148_7_gram1_run0Rows.map Grid.ofRows
private theorem box5148_7_gram1_run0_eq : (box5148_7_gram0_left.bind (run row5148Orientation.signs 8 0xb3626032321021303210326121303210326121303210326121303210326121303210)) = box5148_7_gram1_run0 := by decide +kernel

private def box5148_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram1_run0.bind (run row5148Orientation.signs 8 0xb36260323210213032103261213032103261))).map Grid.toRows)
private def box5148_7_gram1_run8 : Option (Grid 12) := box5148_7_gram1_run8Rows.map Grid.ofRows
private theorem box5148_7_gram1_run8_eq : (box5148_7_gram1_run0.bind (run row5148Orientation.signs 8 0xb36260323210213032103261213032103261)) = box5148_7_gram1_run8 := by decide +kernel

private def box5148_7_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram1_run8.bind (run row5148Orientation.signs 1 0xb362))).map Grid.toRows)
private def box5148_7_gram1_run16 : Option (Grid 12) := box5148_7_gram1_run16Rows.map Grid.ofRows
private theorem box5148_7_gram1_run16_eq : (box5148_7_gram1_run8.bind (run row5148Orientation.signs 1 0xb362)) = box5148_7_gram1_run16 := by decide +kernel

private theorem box5148_7_gram1_run : box5148_7_gram0_left.bind (run row5148Orientation.signs 17 0xb3626032321021303210326121303210326121303210326121303210326121303210) = box5148_7_gram1_run16 :=
  run_from_eq row5148Orientation.signs 8 9 0xb3626032321021303210326121303210326121303210326121303210326121303210 box5148_7_gram1_run0_eq (run_from_eq row5148Orientation.signs 8 1 0xb36260323210213032103261213032103261 box5148_7_gram1_run8_eq (box5148_7_gram1_run16_eq))

private def box5148_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram1_run16 0 0 3 10 (-82930053760888) false).map Grid.toRows)
private def box5148_7_gram1_left : Option (Grid 12) := box5148_7_gram1_leftRows.map Grid.ofRows
private theorem box5148_7_gram1_left_eq : splitChild? row5148Orientation.signs box5148_7_gram1_run16 0 0 3 10 (-82930053760888) false = box5148_7_gram1_left := by decide +kernel

private def box5148_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram1_run16 0 0 3 10 (-82930053760888) true).map Grid.toRows)
private def box5148_7_gram1_right : Option (Grid 12) := box5148_7_gram1_rightRows.map Grid.ofRows
private theorem box5148_7_gram1_right_eq : splitChild? row5148Orientation.signs box5148_7_gram1_run16 0 0 3 10 (-82930053760888) true = box5148_7_gram1_right := by decide +kernel

private def box5148_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram1_left.bind (run row5148Orientation.signs 8 0xa38787a3a162a38787a3a683a38787a3a387a163))).map Grid.toRows)
private def box5148_7_gram2_run0 : Option (Grid 12) := box5148_7_gram2_run0Rows.map Grid.ofRows
private theorem box5148_7_gram2_run0_eq : (box5148_7_gram1_left.bind (run row5148Orientation.signs 8 0xa38787a3a162a38787a3a683a38787a3a387a163)) = box5148_7_gram2_run0 := by decide +kernel

private def box5148_7_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram2_run0.bind (run row5148Orientation.signs 2 0xa38787a3))).map Grid.toRows)
private def box5148_7_gram2_run8 : Option (Grid 12) := box5148_7_gram2_run8Rows.map Grid.ofRows
private theorem box5148_7_gram2_run8_eq : (box5148_7_gram2_run0.bind (run row5148Orientation.signs 2 0xa38787a3)) = box5148_7_gram2_run8 := by decide +kernel

private theorem box5148_7_gram2_run : box5148_7_gram1_left.bind (run row5148Orientation.signs 10 0xa38787a3a162a38787a3a683a38787a3a387a163) = box5148_7_gram2_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xa38787a3a162a38787a3a683a38787a3a387a163 box5148_7_gram2_run0_eq (box5148_7_gram2_run8_eq)

private def box5148_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram2_run8 0 0 2 10 (67545793703079) false).map Grid.toRows)
private def box5148_7_gram2_left : Option (Grid 12) := box5148_7_gram2_leftRows.map Grid.ofRows
private theorem box5148_7_gram2_left_eq : splitChild? row5148Orientation.signs box5148_7_gram2_run8 0 0 2 10 (67545793703079) false = box5148_7_gram2_left := by decide +kernel

private def box5148_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram2_run8 0 0 2 10 (67545793703079) true).map Grid.toRows)
private def box5148_7_gram2_right : Option (Grid 12) := box5148_7_gram2_rightRows.map Grid.ofRows
private theorem box5148_7_gram2_right_eq : splitChild? row5148Orientation.signs box5148_7_gram2_run8 0 0 2 10 (67545793703079) true = box5148_7_gram2_right := by decide +kernel

private def box5148_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621))).map Grid.toRows)
private def box5148_7_gram3_run0 : Option (Grid 12) := box5148_7_gram3_run0Rows.map Grid.ofRows
private theorem box5148_7_gram3_run0_eq : (box5148_7_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621)) = box5148_7_gram3_run0 := by decide +kernel

private theorem box5148_7_gram3_run : box5148_7_gram2_left.bind (run row5148Orientation.signs 5 0xa3b2b3a2ba62ba32a621) = box5148_7_gram3_run0 :=
  box5148_7_gram3_run0_eq

def box5148_7_gram3 : Tree 12 := .close 5 0xa3b2b3a2ba62ba32a621
private theorem box5148_7_gram3_checked : box5148_7_gram3.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram3_run (by decide +kernel)

private def box5148_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram2_right.bind (run row5148Orientation.signs 2 0xa031a162))).map Grid.toRows)
private def box5148_7_gram4_run0 : Option (Grid 12) := box5148_7_gram4_run0Rows.map Grid.ofRows
private theorem box5148_7_gram4_run0_eq : (box5148_7_gram2_right.bind (run row5148Orientation.signs 2 0xa031a162)) = box5148_7_gram4_run0 := by decide +kernel

private theorem box5148_7_gram4_run : box5148_7_gram2_right.bind (run row5148Orientation.signs 2 0xa031a162) = box5148_7_gram4_run0 :=
  box5148_7_gram4_run0_eq

private def box5148_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram4_run0 0 0 2 3 (81964124983026) false).map Grid.toRows)
private def box5148_7_gram4_left : Option (Grid 12) := box5148_7_gram4_leftRows.map Grid.ofRows
private theorem box5148_7_gram4_left_eq : splitChild? row5148Orientation.signs box5148_7_gram4_run0 0 0 2 3 (81964124983026) false = box5148_7_gram4_left := by decide +kernel

private def box5148_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram4_run0 0 0 2 3 (81964124983026) true).map Grid.toRows)
private def box5148_7_gram4_right : Option (Grid 12) := box5148_7_gram4_rightRows.map Grid.ofRows
private theorem box5148_7_gram4_right_eq : splitChild? row5148Orientation.signs box5148_7_gram4_run0 0 0 2 3 (81964124983026) true = box5148_7_gram4_right := by decide +kernel

private def box5148_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram4_left.bind (run row5148Orientation.signs 6 0xb0a7b063b362a062ba326032))).map Grid.toRows)
private def box5148_7_gram5_run0 : Option (Grid 12) := box5148_7_gram5_run0Rows.map Grid.ofRows
private theorem box5148_7_gram5_run0_eq : (box5148_7_gram4_left.bind (run row5148Orientation.signs 6 0xb0a7b063b362a062ba326032)) = box5148_7_gram5_run0 := by decide +kernel

private theorem box5148_7_gram5_run : box5148_7_gram4_left.bind (run row5148Orientation.signs 6 0xb0a7b063b362a062ba326032) = box5148_7_gram5_run0 :=
  box5148_7_gram5_run0_eq

def box5148_7_gram5 : Tree 12 := .close 6 0xb0a7b063b362a062ba326032
private theorem box5148_7_gram5_checked : box5148_7_gram5.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram5_run (by decide +kernel)

private def box5148_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram4_right.bind (run row5148Orientation.signs 5 0xa32121303210a1322130))).map Grid.toRows)
private def box5148_7_gram6_run0 : Option (Grid 12) := box5148_7_gram6_run0Rows.map Grid.ofRows
private theorem box5148_7_gram6_run0_eq : (box5148_7_gram4_right.bind (run row5148Orientation.signs 5 0xa32121303210a1322130)) = box5148_7_gram6_run0 := by decide +kernel

private theorem box5148_7_gram6_run : box5148_7_gram4_right.bind (run row5148Orientation.signs 5 0xa32121303210a1322130) = box5148_7_gram6_run0 :=
  box5148_7_gram6_run0_eq

def box5148_7_gram6 : Tree 12 := .close 5 0xa32121303210a1322130
private theorem box5148_7_gram6_checked : box5148_7_gram6.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram6_run (by decide +kernel)

def box5148_7_gram4 : Tree 12 := .split 2 0xa031a162 2 3 (81964124983026) box5148_7_gram5 box5148_7_gram6
private theorem box5148_7_gram4_checked : box5148_7_gram4.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram4_run box5148_7_gram4_left_eq box5148_7_gram4_right_eq box5148_7_gram5_checked box5148_7_gram6_checked

def box5148_7_gram2 : Tree 12 := .split 10 0xa38787a3a162a38787a3a683a38787a3a387a163 2 10 (67545793703079) box5148_7_gram3 box5148_7_gram4
private theorem box5148_7_gram2_checked : box5148_7_gram2.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box5148_7_gram2_run box5148_7_gram2_left_eq box5148_7_gram2_right_eq box5148_7_gram3_checked box5148_7_gram4_checked

private def box5148_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063b362ba32603232a0a062a073a6b2ba32))).map Grid.toRows)
private def box5148_7_gram7_run0 : Option (Grid 12) := box5148_7_gram7_run0Rows.map Grid.ofRows
private theorem box5148_7_gram7_run0_eq : (box5148_7_gram1_right.bind (run row5148Orientation.signs 8 0xb0a7b0a6b063b362ba32603232a0a062a073a6b2ba32)) = box5148_7_gram7_run0 := by decide +kernel

private def box5148_7_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram7_run0.bind (run row5148Orientation.signs 3 0xb0a7b0a6b063))).map Grid.toRows)
private def box5148_7_gram7_run8 : Option (Grid 12) := box5148_7_gram7_run8Rows.map Grid.ofRows
private theorem box5148_7_gram7_run8_eq : (box5148_7_gram7_run0.bind (run row5148Orientation.signs 3 0xb0a7b0a6b063)) = box5148_7_gram7_run8 := by decide +kernel

private theorem box5148_7_gram7_run : box5148_7_gram1_right.bind (run row5148Orientation.signs 11 0xb0a7b0a6b063b362ba32603232a0a062a073a6b2ba32) = box5148_7_gram7_run8 :=
  run_from_eq row5148Orientation.signs 8 3 0xb0a7b0a6b063b362ba32603232a0a062a073a6b2ba32 box5148_7_gram7_run0_eq (box5148_7_gram7_run8_eq)

def box5148_7_gram7 : Tree 12 := .close 11 0xb0a7b0a6b063b362ba32603232a0a062a073a6b2ba32
private theorem box5148_7_gram7_checked : box5148_7_gram7.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram7_run (by decide +kernel)

def box5148_7_gram1 : Tree 12 := .split 17 0xb3626032321021303210326121303210326121303210326121303210326121303210 3 10 (-82930053760888) box5148_7_gram2 box5148_7_gram7
private theorem box5148_7_gram1_checked : box5148_7_gram1.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box5148_7_gram1_run box5148_7_gram1_left_eq box5148_7_gram1_right_eq box5148_7_gram2_checked box5148_7_gram7_checked

private def box5148_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram0_right.bind (run row5148Orientation.signs 8 0x321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5148_7_gram8_run0 : Option (Grid 12) := box5148_7_gram8_run0Rows.map Grid.ofRows
private theorem box5148_7_gram8_run0_eq : (box5148_7_gram0_right.bind (run row5148Orientation.signs 8 0x321021303210326121303210326121303210326121303210)) = box5148_7_gram8_run0 := by decide +kernel

private def box5148_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram8_run0.bind (run row5148Orientation.signs 4 0x3210213032103261))).map Grid.toRows)
private def box5148_7_gram8_run8 : Option (Grid 12) := box5148_7_gram8_run8Rows.map Grid.ofRows
private theorem box5148_7_gram8_run8_eq : (box5148_7_gram8_run0.bind (run row5148Orientation.signs 4 0x3210213032103261)) = box5148_7_gram8_run8 := by decide +kernel

private theorem box5148_7_gram8_run : box5148_7_gram0_right.bind (run row5148Orientation.signs 12 0x321021303210326121303210326121303210326121303210) = box5148_7_gram8_run8 :=
  run_from_eq row5148Orientation.signs 8 4 0x321021303210326121303210326121303210326121303210 box5148_7_gram8_run0_eq (box5148_7_gram8_run8_eq)

private def box5148_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram8_run8 0 0 3 10 (-82930053760888) false).map Grid.toRows)
private def box5148_7_gram8_left : Option (Grid 12) := box5148_7_gram8_leftRows.map Grid.ofRows
private theorem box5148_7_gram8_left_eq : splitChild? row5148Orientation.signs box5148_7_gram8_run8 0 0 3 10 (-82930053760888) false = box5148_7_gram8_left := by decide +kernel

private def box5148_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram8_run8 0 0 3 10 (-82930053760888) true).map Grid.toRows)
private def box5148_7_gram8_right : Option (Grid 12) := box5148_7_gram8_rightRows.map Grid.ofRows
private theorem box5148_7_gram8_right_eq : splitChild? row5148Orientation.signs box5148_7_gram8_run8 0 0 3 10 (-82930053760888) true = box5148_7_gram8_right := by decide +kernel

private def box5148_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram8_left.bind (run row5148Orientation.signs 4 0xa683a387a483a163))).map Grid.toRows)
private def box5148_7_gram9_run0 : Option (Grid 12) := box5148_7_gram9_run0Rows.map Grid.ofRows
private theorem box5148_7_gram9_run0_eq : (box5148_7_gram8_left.bind (run row5148Orientation.signs 4 0xa683a387a483a163)) = box5148_7_gram9_run0 := by decide +kernel

private theorem box5148_7_gram9_run : box5148_7_gram8_left.bind (run row5148Orientation.signs 4 0xa683a387a483a163) = box5148_7_gram9_run0 :=
  box5148_7_gram9_run0_eq

private def box5148_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram9_run0 0 0 2 10 (160344178163677) false).map Grid.toRows)
private def box5148_7_gram9_left : Option (Grid 12) := box5148_7_gram9_leftRows.map Grid.ofRows
private theorem box5148_7_gram9_left_eq : splitChild? row5148Orientation.signs box5148_7_gram9_run0 0 0 2 10 (160344178163677) false = box5148_7_gram9_left := by decide +kernel

private def box5148_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram9_run0 0 0 2 10 (160344178163677) true).map Grid.toRows)
private def box5148_7_gram9_right : Option (Grid 12) := box5148_7_gram9_rightRows.map Grid.ofRows
private theorem box5148_7_gram9_right_eq : splitChild? row5148Orientation.signs box5148_7_gram9_run0 0 0 2 10 (160344178163677) true = box5148_7_gram9_right := by decide +kernel

private def box5148_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram9_left.bind (run row5148Orientation.signs 1 0xa162))).map Grid.toRows)
private def box5148_7_gram10_run0 : Option (Grid 12) := box5148_7_gram10_run0Rows.map Grid.ofRows
private theorem box5148_7_gram10_run0_eq : (box5148_7_gram9_left.bind (run row5148Orientation.signs 1 0xa162)) = box5148_7_gram10_run0 := by decide +kernel

private theorem box5148_7_gram10_run : box5148_7_gram9_left.bind (run row5148Orientation.signs 1 0xa162) = box5148_7_gram10_run0 :=
  box5148_7_gram10_run0_eq

private def box5148_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram10_run0 0 0 2 3 (81964124983026) false).map Grid.toRows)
private def box5148_7_gram10_left : Option (Grid 12) := box5148_7_gram10_leftRows.map Grid.ofRows
private theorem box5148_7_gram10_left_eq : splitChild? row5148Orientation.signs box5148_7_gram10_run0 0 0 2 3 (81964124983026) false = box5148_7_gram10_left := by decide +kernel

private def box5148_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram10_run0 0 0 2 3 (81964124983026) true).map Grid.toRows)
private def box5148_7_gram10_right : Option (Grid 12) := box5148_7_gram10_rightRows.map Grid.ofRows
private theorem box5148_7_gram10_right_eq : splitChild? row5148Orientation.signs box5148_7_gram10_run0 0 0 2 3 (81964124983026) true = box5148_7_gram10_right := by decide +kernel

private def box5148_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram10_left.bind (run row5148Orientation.signs 7 0xb063a062a6326032a031ba73b362))).map Grid.toRows)
private def box5148_7_gram11_run0 : Option (Grid 12) := box5148_7_gram11_run0Rows.map Grid.ofRows
private theorem box5148_7_gram11_run0_eq : (box5148_7_gram10_left.bind (run row5148Orientation.signs 7 0xb063a062a6326032a031ba73b362)) = box5148_7_gram11_run0 := by decide +kernel

private theorem box5148_7_gram11_run : box5148_7_gram10_left.bind (run row5148Orientation.signs 7 0xb063a062a6326032a031ba73b362) = box5148_7_gram11_run0 :=
  box5148_7_gram11_run0_eq

private def box5148_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram11_run0 0 0 3 10 (-111080699513691) false).map Grid.toRows)
private def box5148_7_gram11_left : Option (Grid 12) := box5148_7_gram11_leftRows.map Grid.ofRows
private theorem box5148_7_gram11_left_eq : splitChild? row5148Orientation.signs box5148_7_gram11_run0 0 0 3 10 (-111080699513691) false = box5148_7_gram11_left := by decide +kernel

private def box5148_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram11_run0 0 0 3 10 (-111080699513691) true).map Grid.toRows)
private def box5148_7_gram11_right : Option (Grid 12) := box5148_7_gram11_rightRows.map Grid.ofRows
private theorem box5148_7_gram11_right_eq : splitChild? row5148Orientation.signs box5148_7_gram11_run0 0 0 3 10 (-111080699513691) true = box5148_7_gram11_right := by decide +kernel

private def box5148_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram11_left.bind (run row5148Orientation.signs 8 0x32b6b2a3b3a2ba70a38787a3b063b3a2a062a031ba70b3a783a7a38787a3a632a132))).map Grid.toRows)
private def box5148_7_gram12_run0 : Option (Grid 12) := box5148_7_gram12_run0Rows.map Grid.ofRows
private theorem box5148_7_gram12_run0_eq : (box5148_7_gram11_left.bind (run row5148Orientation.signs 8 0x32b6b2a3b3a2ba70a38787a3b063b3a2a062a031ba70b3a783a7a38787a3a632a132)) = box5148_7_gram12_run0 := by decide +kernel

private def box5148_7_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram12_run0.bind (run row5148Orientation.signs 8 0x32b6b2a3b3a2ba70a38787a3b063b3a2a062))).map Grid.toRows)
private def box5148_7_gram12_run8 : Option (Grid 12) := box5148_7_gram12_run8Rows.map Grid.ofRows
private theorem box5148_7_gram12_run8_eq : (box5148_7_gram12_run0.bind (run row5148Orientation.signs 8 0x32b6b2a3b3a2ba70a38787a3b063b3a2a062)) = box5148_7_gram12_run8 := by decide +kernel

private def box5148_7_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram12_run8.bind (run row5148Orientation.signs 1 0x32b6))).map Grid.toRows)
private def box5148_7_gram12_run16 : Option (Grid 12) := box5148_7_gram12_run16Rows.map Grid.ofRows
private theorem box5148_7_gram12_run16_eq : (box5148_7_gram12_run8.bind (run row5148Orientation.signs 1 0x32b6)) = box5148_7_gram12_run16 := by decide +kernel

private theorem box5148_7_gram12_run : box5148_7_gram11_left.bind (run row5148Orientation.signs 17 0x32b6b2a3b3a2ba70a38787a3b063b3a2a062a031ba70b3a783a7a38787a3a632a132) = box5148_7_gram12_run16 :=
  run_from_eq row5148Orientation.signs 8 9 0x32b6b2a3b3a2ba70a38787a3b063b3a2a062a031ba70b3a783a7a38787a3a632a132 box5148_7_gram12_run0_eq (run_from_eq row5148Orientation.signs 8 1 0x32b6b2a3b3a2ba70a38787a3b063b3a2a062 box5148_7_gram12_run8_eq (box5148_7_gram12_run16_eq))

def box5148_7_gram12 : Tree 12 := .close 17 0x32b6b2a3b3a2ba70a38787a3b063b3a2a062a031ba70b3a783a7a38787a3a632a132
private theorem box5148_7_gram12_checked : box5148_7_gram12.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram12_run (by decide +kernel)

private def box5148_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram11_right.bind (run row5148Orientation.signs 5 0xba73a3b2b3a2ba32ba70))).map Grid.toRows)
private def box5148_7_gram13_run0 : Option (Grid 12) := box5148_7_gram13_run0Rows.map Grid.ofRows
private theorem box5148_7_gram13_run0_eq : (box5148_7_gram11_right.bind (run row5148Orientation.signs 5 0xba73a3b2b3a2ba32ba70)) = box5148_7_gram13_run0 := by decide +kernel

private theorem box5148_7_gram13_run : box5148_7_gram11_right.bind (run row5148Orientation.signs 5 0xba73a3b2b3a2ba32ba70) = box5148_7_gram13_run0 :=
  box5148_7_gram13_run0_eq

def box5148_7_gram13 : Tree 12 := .close 5 0xba73a3b2b3a2ba32ba70
private theorem box5148_7_gram13_checked : box5148_7_gram13.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram13_run (by decide +kernel)

def box5148_7_gram11 : Tree 12 := .split 7 0xb063a062a6326032a031ba73b362 3 10 (-111080699513691) box5148_7_gram12 box5148_7_gram13
private theorem box5148_7_gram11_checked : box5148_7_gram11.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box5148_7_gram11_run box5148_7_gram11_left_eq box5148_7_gram11_right_eq box5148_7_gram12_checked box5148_7_gram13_checked

private def box5148_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram10_right.bind (run row5148Orientation.signs 8 0xa062a632603240314321423042a882634031432142302130321040314321723021304210321042a882634031213032102130))).map Grid.toRows)
private def box5148_7_gram14_run0 : Option (Grid 12) := box5148_7_gram14_run0Rows.map Grid.ofRows
private theorem box5148_7_gram14_run0_eq : (box5148_7_gram10_right.bind (run row5148Orientation.signs 8 0xa062a632603240314321423042a882634031432142302130321040314321723021304210321042a882634031213032102130)) = box5148_7_gram14_run0 := by decide +kernel

private def box5148_7_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram14_run0.bind (run row5148Orientation.signs 8 0xa062a632603240314321423042a88263403143214230213032104031432172302130))).map Grid.toRows)
private def box5148_7_gram14_run8 : Option (Grid 12) := box5148_7_gram14_run8Rows.map Grid.ofRows
private theorem box5148_7_gram14_run8_eq : (box5148_7_gram14_run0.bind (run row5148Orientation.signs 8 0xa062a632603240314321423042a88263403143214230213032104031432172302130)) = box5148_7_gram14_run8 := by decide +kernel

private def box5148_7_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram14_run8.bind (run row5148Orientation.signs 8 0xa062a632603240314321423042a882634031))).map Grid.toRows)
private def box5148_7_gram14_run16 : Option (Grid 12) := box5148_7_gram14_run16Rows.map Grid.ofRows
private theorem box5148_7_gram14_run16_eq : (box5148_7_gram14_run8.bind (run row5148Orientation.signs 8 0xa062a632603240314321423042a882634031)) = box5148_7_gram14_run16 := by decide +kernel

private def box5148_7_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram14_run16.bind (run row5148Orientation.signs 1 0xa062))).map Grid.toRows)
private def box5148_7_gram14_run24 : Option (Grid 12) := box5148_7_gram14_run24Rows.map Grid.ofRows
private theorem box5148_7_gram14_run24_eq : (box5148_7_gram14_run16.bind (run row5148Orientation.signs 1 0xa062)) = box5148_7_gram14_run24 := by decide +kernel

private theorem box5148_7_gram14_run : box5148_7_gram10_right.bind (run row5148Orientation.signs 25 0xa062a632603240314321423042a882634031432142302130321040314321723021304210321042a882634031213032102130) = box5148_7_gram14_run24 :=
  run_from_eq row5148Orientation.signs 8 17 0xa062a632603240314321423042a882634031432142302130321040314321723021304210321042a882634031213032102130 box5148_7_gram14_run0_eq (run_from_eq row5148Orientation.signs 8 9 0xa062a632603240314321423042a88263403143214230213032104031432172302130 box5148_7_gram14_run8_eq (run_from_eq row5148Orientation.signs 8 1 0xa062a632603240314321423042a882634031 box5148_7_gram14_run16_eq (box5148_7_gram14_run24_eq)))

private def box5148_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram14_run24 0 0 3 10 (-111080699513691) false).map Grid.toRows)
private def box5148_7_gram14_left : Option (Grid 12) := box5148_7_gram14_leftRows.map Grid.ofRows
private theorem box5148_7_gram14_left_eq : splitChild? row5148Orientation.signs box5148_7_gram14_run24 0 0 3 10 (-111080699513691) false = box5148_7_gram14_left := by decide +kernel

private def box5148_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram14_run24 0 0 3 10 (-111080699513691) true).map Grid.toRows)
private def box5148_7_gram14_right : Option (Grid 12) := box5148_7_gram14_rightRows.map Grid.ofRows
private theorem box5148_7_gram14_right_eq : splitChild? row5148Orientation.signs box5148_7_gram14_run24 0 0 3 10 (-111080699513691) true = box5148_7_gram14_right := by decide +kernel

private def box5148_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram14_left.bind (run row5148Orientation.signs 8 0x32a772a575a474a372a3a483a28382437243a43243214230a38787a37483428382434031432142a883a7a38787a3a483))).map Grid.toRows)
private def box5148_7_gram15_run0 : Option (Grid 12) := box5148_7_gram15_run0Rows.map Grid.ofRows
private theorem box5148_7_gram15_run0_eq : (box5148_7_gram14_left.bind (run row5148Orientation.signs 8 0x32a772a575a474a372a3a483a28382437243a43243214230a38787a37483428382434031432142a883a7a38787a3a483)) = box5148_7_gram15_run0 := by decide +kernel

private def box5148_7_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram15_run0.bind (run row5148Orientation.signs 8 0x32a772a575a474a372a3a483a28382437243a43243214230a38787a374834283))).map Grid.toRows)
private def box5148_7_gram15_run8 : Option (Grid 12) := box5148_7_gram15_run8Rows.map Grid.ofRows
private theorem box5148_7_gram15_run8_eq : (box5148_7_gram15_run0.bind (run row5148Orientation.signs 8 0x32a772a575a474a372a3a483a28382437243a43243214230a38787a374834283)) = box5148_7_gram15_run8 := by decide +kernel

private def box5148_7_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram15_run8.bind (run row5148Orientation.signs 8 0x32a772a575a474a372a3a483a2838243))).map Grid.toRows)
private def box5148_7_gram15_run16 : Option (Grid 12) := box5148_7_gram15_run16Rows.map Grid.ofRows
private theorem box5148_7_gram15_run16_eq : (box5148_7_gram15_run8.bind (run row5148Orientation.signs 8 0x32a772a575a474a372a3a483a2838243)) = box5148_7_gram15_run16 := by decide +kernel

private theorem box5148_7_gram15_run : box5148_7_gram14_left.bind (run row5148Orientation.signs 24 0x32a772a575a474a372a3a483a28382437243a43243214230a38787a37483428382434031432142a883a7a38787a3a483) = box5148_7_gram15_run16 :=
  run_from_eq row5148Orientation.signs 8 16 0x32a772a575a474a372a3a483a28382437243a43243214230a38787a37483428382434031432142a883a7a38787a3a483 box5148_7_gram15_run0_eq (run_from_eq row5148Orientation.signs 8 8 0x32a772a575a474a372a3a483a28382437243a43243214230a38787a374834283 box5148_7_gram15_run8_eq (box5148_7_gram15_run16_eq))

def box5148_7_gram15 : Tree 12 := .close 24 0x32a772a575a474a372a3a483a28382437243a43243214230a38787a37483428382434031432142a883a7a38787a3a483
private theorem box5148_7_gram15_checked : box5148_7_gram15.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram15_run (by decide +kernel)

private def box5148_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram14_right.bind (run row5148Orientation.signs 8 0x432042a3a4834031432142a8a483a432a4304230))).map Grid.toRows)
private def box5148_7_gram16_run0 : Option (Grid 12) := box5148_7_gram16_run0Rows.map Grid.ofRows
private theorem box5148_7_gram16_run0_eq : (box5148_7_gram14_right.bind (run row5148Orientation.signs 8 0x432042a3a4834031432142a8a483a432a4304230)) = box5148_7_gram16_run0 := by decide +kernel

private def box5148_7_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram16_run0.bind (run row5148Orientation.signs 2 0x432042a3))).map Grid.toRows)
private def box5148_7_gram16_run8 : Option (Grid 12) := box5148_7_gram16_run8Rows.map Grid.ofRows
private theorem box5148_7_gram16_run8_eq : (box5148_7_gram16_run0.bind (run row5148Orientation.signs 2 0x432042a3)) = box5148_7_gram16_run8 := by decide +kernel

private theorem box5148_7_gram16_run : box5148_7_gram14_right.bind (run row5148Orientation.signs 10 0x432042a3a4834031432142a8a483a432a4304230) = box5148_7_gram16_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x432042a3a4834031432142a8a483a432a4304230 box5148_7_gram16_run0_eq (box5148_7_gram16_run8_eq)

def box5148_7_gram16 : Tree 12 := .close 10 0x432042a3a4834031432142a8a483a432a4304230
private theorem box5148_7_gram16_checked : box5148_7_gram16.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram16_run (by decide +kernel)

def box5148_7_gram14 : Tree 12 := .split 25 0xa062a632603240314321423042a882634031432142302130321040314321723021304210321042a882634031213032102130 3 10 (-111080699513691) box5148_7_gram15 box5148_7_gram16
private theorem box5148_7_gram14_checked : box5148_7_gram14.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram14_run box5148_7_gram14_left_eq box5148_7_gram14_right_eq box5148_7_gram15_checked box5148_7_gram16_checked

def box5148_7_gram10 : Tree 12 := .split 1 0xa162 2 3 (81964124983026) box5148_7_gram11 box5148_7_gram14
private theorem box5148_7_gram10_checked : box5148_7_gram10.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box5148_7_gram10_run box5148_7_gram10_left_eq box5148_7_gram10_right_eq box5148_7_gram11_checked box5148_7_gram14_checked

private def box5148_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram9_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_7_gram17_run0 : Option (Grid 12) := box5148_7_gram17_run0Rows.map Grid.ofRows
private theorem box5148_7_gram17_run0_eq : (box5148_7_gram9_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_7_gram17_run0 := by decide +kernel

private theorem box5148_7_gram17_run : box5148_7_gram9_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_7_gram17_run0 :=
  box5148_7_gram17_run0_eq

private def box5148_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram17_run0 0 0 2 3 (81964124983026) false).map Grid.toRows)
private def box5148_7_gram17_left : Option (Grid 12) := box5148_7_gram17_leftRows.map Grid.ofRows
private theorem box5148_7_gram17_left_eq : splitChild? row5148Orientation.signs box5148_7_gram17_run0 0 0 2 3 (81964124983026) false = box5148_7_gram17_left := by decide +kernel

private def box5148_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram17_run0 0 0 2 3 (81964124983026) true).map Grid.toRows)
private def box5148_7_gram17_right : Option (Grid 12) := box5148_7_gram17_rightRows.map Grid.ofRows
private theorem box5148_7_gram17_right_eq : splitChild? row5148Orientation.signs box5148_7_gram17_run0 0 0 2 3 (81964124983026) true = box5148_7_gram17_right := by decide +kernel

private def box5148_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram17_left.bind (run row5148Orientation.signs 8 0x603232616130213085a2806260323261613021308263603232612130))).map Grid.toRows)
private def box5148_7_gram18_run0 : Option (Grid 12) := box5148_7_gram18_run0Rows.map Grid.ofRows
private theorem box5148_7_gram18_run0_eq : (box5148_7_gram17_left.bind (run row5148Orientation.signs 8 0x603232616130213085a2806260323261613021308263603232612130)) = box5148_7_gram18_run0 := by decide +kernel

private def box5148_7_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram18_run0.bind (run row5148Orientation.signs 6 0x603232616130213085a28062))).map Grid.toRows)
private def box5148_7_gram18_run8 : Option (Grid 12) := box5148_7_gram18_run8Rows.map Grid.ofRows
private theorem box5148_7_gram18_run8_eq : (box5148_7_gram18_run0.bind (run row5148Orientation.signs 6 0x603232616130213085a28062)) = box5148_7_gram18_run8 := by decide +kernel

private theorem box5148_7_gram18_run : box5148_7_gram17_left.bind (run row5148Orientation.signs 14 0x603232616130213085a2806260323261613021308263603232612130) = box5148_7_gram18_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0x603232616130213085a2806260323261613021308263603232612130 box5148_7_gram18_run0_eq (box5148_7_gram18_run8_eq)

private def box5148_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram18_run8 0 0 3 10 (-111080699513691) false).map Grid.toRows)
private def box5148_7_gram18_left : Option (Grid 12) := box5148_7_gram18_leftRows.map Grid.ofRows
private theorem box5148_7_gram18_left_eq : splitChild? row5148Orientation.signs box5148_7_gram18_run8 0 0 3 10 (-111080699513691) false = box5148_7_gram18_left := by decide +kernel

private def box5148_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram18_run8 0 0 3 10 (-111080699513691) true).map Grid.toRows)
private def box5148_7_gram18_right : Option (Grid 12) := box5148_7_gram18_rightRows.map Grid.ofRows
private theorem box5148_7_gram18_right_eq : splitChild? row5148Orientation.signs box5148_7_gram18_run8 0 0 3 10 (-111080699513691) true = box5148_7_gram18_right := by decide +kernel

private def box5148_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram18_left.bind (run row5148Orientation.signs 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a28062403143217580421042a8a38787a3a683826380635062403183a7a38787a3a48365a2a632))).map Grid.toRows)
private def box5148_7_gram19_run0 : Option (Grid 12) := box5148_7_gram19_run0Rows.map Grid.ofRows
private theorem box5148_7_gram19_run0_eq : (box5148_7_gram18_left.bind (run row5148Orientation.signs 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a28062403143217580421042a8a38787a3a683826380635062403183a7a38787a3a48365a2a632)) = box5148_7_gram19_run0 := by decide +kernel

private def box5148_7_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram19_run0.bind (run row5148Orientation.signs 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a28062403143217580421042a8a38787a3a68382638063))).map Grid.toRows)
private def box5148_7_gram19_run8 : Option (Grid 12) := box5148_7_gram19_run8Rows.map Grid.ofRows
private theorem box5148_7_gram19_run8_eq : (box5148_7_gram19_run0.bind (run row5148Orientation.signs 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a28062403143217580421042a8a38787a3a68382638063)) = box5148_7_gram19_run8 := by decide +kernel

private def box5148_7_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram19_run8.bind (run row5148Orientation.signs 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a2806240314321))).map Grid.toRows)
private def box5148_7_gram19_run16 : Option (Grid 12) := box5148_7_gram19_run16Rows.map Grid.ofRows
private theorem box5148_7_gram19_run16_eq : (box5148_7_gram19_run8.bind (run row5148Orientation.signs 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a2806240314321)) = box5148_7_gram19_run16 := by decide +kernel

private def box5148_7_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram19_run16.bind (run row5148Orientation.signs 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7))).map Grid.toRows)
private def box5148_7_gram19_run24 : Option (Grid 12) := box5148_7_gram19_run24Rows.map Grid.ofRows
private theorem box5148_7_gram19_run24_eq : (box5148_7_gram19_run16.bind (run row5148Orientation.signs 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7)) = box5148_7_gram19_run24 := by decide +kernel

private def box5148_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram19_run24.bind (run row5148Orientation.signs 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283))).map Grid.toRows)
private def box5148_7_gram19_run32 : Option (Grid 12) := box5148_7_gram19_run32Rows.map Grid.ofRows
private theorem box5148_7_gram19_run32_eq : (box5148_7_gram19_run24.bind (run row5148Orientation.signs 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283)) = box5148_7_gram19_run32 := by decide +kernel

private def box5148_7_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram19_run32.bind (run row5148Orientation.signs 8 0x523053a853a775835083804385324031))).map Grid.toRows)
private def box5148_7_gram19_run40 : Option (Grid 12) := box5148_7_gram19_run40Rows.map Grid.ofRows
private theorem box5148_7_gram19_run40_eq : (box5148_7_gram19_run32.bind (run row5148Orientation.signs 8 0x523053a853a775835083804385324031)) = box5148_7_gram19_run40 := by decide +kernel

private theorem box5148_7_gram19_run : box5148_7_gram18_left.bind (run row5148Orientation.signs 48 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a28062403143217580421042a8a38787a3a683826380635062403183a7a38787a3a48365a2a632) = box5148_7_gram19_run40 :=
  run_from_eq row5148Orientation.signs 8 40 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a28062403143217580421042a8a38787a3a683826380635062403183a7a38787a3a48365a2a632 box5148_7_gram19_run0_eq (run_from_eq row5148Orientation.signs 8 32 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a28062403143217580421042a8a38787a3a68382638063 box5148_7_gram19_run8_eq (run_from_eq row5148Orientation.signs 8 24 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a2806240314321 box5148_7_gram19_run16_eq (run_from_eq row5148Orientation.signs 8 16 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7 box5148_7_gram19_run24_eq (run_from_eq row5148Orientation.signs 8 8 0x523053a853a77583508380438532403143214230421053a7a38787a375834283 box5148_7_gram19_run32_eq (box5148_7_gram19_run40_eq)))))

def box5148_7_gram19 : Tree 12 := .close 48 0x523053a853a77583508380438532403143214230421053a7a38787a375834283408353625062403143217580421053a7a38787a3428385a265a28062403143217580421042a8a38787a3a683826380635062403183a7a38787a3a48365a2a632
private theorem box5148_7_gram19_checked : box5148_7_gram19.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram19_run (by decide +kernel)

private def box5148_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram18_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683))).map Grid.toRows)
private def box5148_7_gram20_run0 : Option (Grid 12) := box5148_7_gram20_run0Rows.map Grid.ofRows
private theorem box5148_7_gram20_run0_eq : (box5148_7_gram18_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683)) = box5148_7_gram20_run0 := by decide +kernel

private theorem box5148_7_gram20_run : box5148_7_gram18_right.bind (run row5148Orientation.signs 4 0x506265a287a3a683) = box5148_7_gram20_run0 :=
  box5148_7_gram20_run0_eq

private def box5148_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram20_run0 0 0 2 10 (183543774278826) false).map Grid.toRows)
private def box5148_7_gram20_left : Option (Grid 12) := box5148_7_gram20_leftRows.map Grid.ofRows
private theorem box5148_7_gram20_left_eq : splitChild? row5148Orientation.signs box5148_7_gram20_run0 0 0 2 10 (183543774278826) false = box5148_7_gram20_left := by decide +kernel

private def box5148_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram20_run0 0 0 2 10 (183543774278826) true).map Grid.toRows)
private def box5148_7_gram20_right : Option (Grid 12) := box5148_7_gram20_rightRows.map Grid.ofRows
private theorem box5148_7_gram20_right_eq : splitChild? row5148Orientation.signs box5148_7_gram20_run0 0 0 2 10 (183543774278826) true = box5148_7_gram20_right := by decide +kernel

private def box5148_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram20_left.bind (run row5148Orientation.signs 8 0x807587a375a3a35253a753a25362758085a265a2))).map Grid.toRows)
private def box5148_7_gram21_run0 : Option (Grid 12) := box5148_7_gram21_run0Rows.map Grid.ofRows
private theorem box5148_7_gram21_run0_eq : (box5148_7_gram20_left.bind (run row5148Orientation.signs 8 0x807587a375a3a35253a753a25362758085a265a2)) = box5148_7_gram21_run0 := by decide +kernel

private def box5148_7_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram21_run0.bind (run row5148Orientation.signs 2 0x807587a3))).map Grid.toRows)
private def box5148_7_gram21_run8 : Option (Grid 12) := box5148_7_gram21_run8Rows.map Grid.ofRows
private theorem box5148_7_gram21_run8_eq : (box5148_7_gram21_run0.bind (run row5148Orientation.signs 2 0x807587a3)) = box5148_7_gram21_run8 := by decide +kernel

private theorem box5148_7_gram21_run : box5148_7_gram20_left.bind (run row5148Orientation.signs 10 0x807587a375a3a35253a753a25362758085a265a2) = box5148_7_gram21_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0x807587a375a3a35253a753a25362758085a265a2 box5148_7_gram21_run0_eq (box5148_7_gram21_run8_eq)

def box5148_7_gram21 : Tree 12 := .close 10 0x807587a375a3a35253a753a25362758085a265a2
private theorem box5148_7_gram21_checked : box5148_7_gram21.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram21_run (by decide +kernel)

private def box5148_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram20_right.bind (run row5148Orientation.signs 8 0x532053a732a57583506353626532532053a77583506353a753625062758085a265a2a652a632))).map Grid.toRows)
private def box5148_7_gram22_run0 : Option (Grid 12) := box5148_7_gram22_run0Rows.map Grid.ofRows
private theorem box5148_7_gram22_run0_eq : (box5148_7_gram20_right.bind (run row5148Orientation.signs 8 0x532053a732a57583506353626532532053a77583506353a753625062758085a265a2a652a632)) = box5148_7_gram22_run0 := by decide +kernel

private def box5148_7_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram22_run0.bind (run row5148Orientation.signs 8 0x532053a732a57583506353626532532053a775835063))).map Grid.toRows)
private def box5148_7_gram22_run8 : Option (Grid 12) := box5148_7_gram22_run8Rows.map Grid.ofRows
private theorem box5148_7_gram22_run8_eq : (box5148_7_gram22_run0.bind (run row5148Orientation.signs 8 0x532053a732a57583506353626532532053a775835063)) = box5148_7_gram22_run8 := by decide +kernel

private def box5148_7_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram22_run8.bind (run row5148Orientation.signs 3 0x532053a732a5))).map Grid.toRows)
private def box5148_7_gram22_run16 : Option (Grid 12) := box5148_7_gram22_run16Rows.map Grid.ofRows
private theorem box5148_7_gram22_run16_eq : (box5148_7_gram22_run8.bind (run row5148Orientation.signs 3 0x532053a732a5)) = box5148_7_gram22_run16 := by decide +kernel

private theorem box5148_7_gram22_run : box5148_7_gram20_right.bind (run row5148Orientation.signs 19 0x532053a732a57583506353626532532053a77583506353a753625062758085a265a2a652a632) = box5148_7_gram22_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0x532053a732a57583506353626532532053a77583506353a753625062758085a265a2a652a632 box5148_7_gram22_run0_eq (run_from_eq row5148Orientation.signs 8 3 0x532053a732a57583506353626532532053a775835063 box5148_7_gram22_run8_eq (box5148_7_gram22_run16_eq))

def box5148_7_gram22 : Tree 12 := .close 19 0x532053a732a57583506353626532532053a77583506353a753625062758085a265a2a652a632
private theorem box5148_7_gram22_checked : box5148_7_gram22.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram22_run (by decide +kernel)

def box5148_7_gram20 : Tree 12 := .split 4 0x506265a287a3a683 2 10 (183543774278826) box5148_7_gram21 box5148_7_gram22
private theorem box5148_7_gram20_checked : box5148_7_gram20.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram20_run box5148_7_gram20_left_eq box5148_7_gram20_right_eq box5148_7_gram21_checked box5148_7_gram22_checked

def box5148_7_gram18 : Tree 12 := .split 14 0x603232616130213085a2806260323261613021308263603232612130 3 10 (-111080699513691) box5148_7_gram19 box5148_7_gram20
private theorem box5148_7_gram18_checked : box5148_7_gram18.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box5148_7_gram18_run box5148_7_gram18_left_eq box5148_7_gram18_right_eq box5148_7_gram19_checked box5148_7_gram20_checked

private def box5148_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram17_right.bind (run row5148Orientation.signs 8 0x6032403132108263816243812130321082638162613221303210826321303210213032102130))).map Grid.toRows)
private def box5148_7_gram23_run0 : Option (Grid 12) := box5148_7_gram23_run0Rows.map Grid.ofRows
private theorem box5148_7_gram23_run0_eq : (box5148_7_gram17_right.bind (run row5148Orientation.signs 8 0x6032403132108263816243812130321082638162613221303210826321303210213032102130)) = box5148_7_gram23_run0 := by decide +kernel

private def box5148_7_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram23_run0.bind (run row5148Orientation.signs 8 0x60324031321082638162438121303210826381626132))).map Grid.toRows)
private def box5148_7_gram23_run8 : Option (Grid 12) := box5148_7_gram23_run8Rows.map Grid.ofRows
private theorem box5148_7_gram23_run8_eq : (box5148_7_gram23_run0.bind (run row5148Orientation.signs 8 0x60324031321082638162438121303210826381626132)) = box5148_7_gram23_run8 := by decide +kernel

private def box5148_7_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram23_run8.bind (run row5148Orientation.signs 3 0x603240313210))).map Grid.toRows)
private def box5148_7_gram23_run16 : Option (Grid 12) := box5148_7_gram23_run16Rows.map Grid.ofRows
private theorem box5148_7_gram23_run16_eq : (box5148_7_gram23_run8.bind (run row5148Orientation.signs 3 0x603240313210)) = box5148_7_gram23_run16 := by decide +kernel

private theorem box5148_7_gram23_run : box5148_7_gram17_right.bind (run row5148Orientation.signs 19 0x6032403132108263816243812130321082638162613221303210826321303210213032102130) = box5148_7_gram23_run16 :=
  run_from_eq row5148Orientation.signs 8 11 0x6032403132108263816243812130321082638162613221303210826321303210213032102130 box5148_7_gram23_run0_eq (run_from_eq row5148Orientation.signs 8 3 0x60324031321082638162438121303210826381626132 box5148_7_gram23_run8_eq (box5148_7_gram23_run16_eq))

private def box5148_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram23_run16 0 0 3 10 (-111080699513691) false).map Grid.toRows)
private def box5148_7_gram23_left : Option (Grid 12) := box5148_7_gram23_leftRows.map Grid.ofRows
private theorem box5148_7_gram23_left_eq : splitChild? row5148Orientation.signs box5148_7_gram23_run16 0 0 3 10 (-111080699513691) false = box5148_7_gram23_left := by decide +kernel

private def box5148_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram23_run16 0 0 3 10 (-111080699513691) true).map Grid.toRows)
private def box5148_7_gram23_right : Option (Grid 12) := box5148_7_gram23_rightRows.map Grid.ofRows
private theorem box5148_7_gram23_right_eq : splitChild? row5148Orientation.signs box5148_7_gram23_run16 0 0 3 10 (-111080699513691) true = box5148_7_gram23_right := by decide +kernel

private def box5148_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram23_left.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8a38787a3a483826350624031432142a883a7a38787a382a3a48365a2a6324210))).map Grid.toRows)
private def box5148_7_gram24_run0 : Option (Grid 12) := box5148_7_gram24_run0Rows.map Grid.ofRows
private theorem box5148_7_gram24_run0_eq : (box5148_7_gram23_left.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8a38787a3a483826350624031432142a883a7a38787a382a3a48365a2a6324210)) = box5148_7_gram24_run0 := by decide +kernel

private def box5148_7_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram24_run0.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8a38787a3a483826350624031432142a8))).map Grid.toRows)
private def box5148_7_gram24_run8 : Option (Grid 12) := box5148_7_gram24_run8Rows.map Grid.ofRows
private theorem box5148_7_gram24_run8_eq : (box5148_7_gram24_run0.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8a38787a3a483826350624031432142a8)) = box5148_7_gram24_run8 := by decide +kernel

private def box5148_7_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram24_run8.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8))).map Grid.toRows)
private def box5148_7_gram24_run16 : Option (Grid 12) := box5148_7_gram24_run16Rows.map Grid.ofRows
private theorem box5148_7_gram24_run16_eq : (box5148_7_gram24_run8.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8)) = box5148_7_gram24_run16 := by decide +kernel

private def box5148_7_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram24_run16.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3))).map Grid.toRows)
private def box5148_7_gram24_run24 : Option (Grid 12) := box5148_7_gram24_run24Rows.map Grid.ofRows
private theorem box5148_7_gram24_run24_eq : (box5148_7_gram24_run16.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3)) = box5148_7_gram24_run24 := by decide +kernel

private def box5148_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram24_run24.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142))).map Grid.toRows)
private def box5148_7_gram24_run32 : Option (Grid 12) := box5148_7_gram24_run32Rows.map Grid.ofRows
private theorem box5148_7_gram24_run32_eq : (box5148_7_gram24_run24.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142)) = box5148_7_gram24_run32 := by decide +kernel

private def box5148_7_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram24_run32.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a25362806250628241403165214321))).map Grid.toRows)
private def box5148_7_gram24_run40 : Option (Grid 12) := box5148_7_gram24_run40Rows.map Grid.ofRows
private theorem box5148_7_gram24_run40_eq : (box5148_7_gram24_run32.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a043804385a25362806250628241403165214321)) = box5148_7_gram24_run40 := by decide +kernel

private def box5148_7_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram24_run40.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a0438043))).map Grid.toRows)
private def box5148_7_gram24_run48 : Option (Grid 12) := box5148_7_gram24_run48Rows.map Grid.ofRows
private theorem box5148_7_gram24_run48_eq : (box5148_7_gram24_run40.bind (run row5148Orientation.signs 8 0x5321324051305320512053a750a775834283a0837083a0438043)) = box5148_7_gram24_run48 := by decide +kernel

private def box5148_7_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram24_run48.bind (run row5148Orientation.signs 5 0x53213240513053205120))).map Grid.toRows)
private def box5148_7_gram24_run56 : Option (Grid 12) := box5148_7_gram24_run56Rows.map Grid.ofRows
private theorem box5148_7_gram24_run56_eq : (box5148_7_gram24_run48.bind (run row5148Orientation.signs 5 0x53213240513053205120)) = box5148_7_gram24_run56 := by decide +kernel

private theorem box5148_7_gram24_run : box5148_7_gram23_left.bind (run row5148Orientation.signs 61 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8a38787a3a483826350624031432142a883a7a38787a382a3a48365a2a6324210) = box5148_7_gram24_run56 :=
  run_from_eq row5148Orientation.signs 8 53 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8a38787a3a483826350624031432142a883a7a38787a382a3a48365a2a6324210 box5148_7_gram24_run0_eq (run_from_eq row5148Orientation.signs 8 45 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8a38787a3a483826350624031432142a8 box5148_7_gram24_run8_eq (run_from_eq row5148Orientation.signs 8 37 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8 box5148_7_gram24_run16_eq (run_from_eq row5148Orientation.signs 8 29 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3 box5148_7_gram24_run24_eq (run_from_eq row5148Orientation.signs 8 21 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142 box5148_7_gram24_run32_eq (run_from_eq row5148Orientation.signs 8 13 0x5321324051305320512053a750a775834283a0837083a043804385a25362806250628241403165214321 box5148_7_gram24_run40_eq (run_from_eq row5148Orientation.signs 8 5 0x5321324051305320512053a750a775834283a0837083a0438043 box5148_7_gram24_run48_eq (box5148_7_gram24_run56_eq)))))))

def box5148_7_gram24 : Tree 12 := .close 61 0x5321324051305320512053a750a775834283a0837083a043804385a253628062506282414031652143214230512053a7a38787a3428381625142a031403143217580423042a8a38787a3a483814385a2806240314321423042a8a38787a3a483826350624031432142a883a7a38787a382a3a48365a2a6324210
private theorem box5148_7_gram24_checked : box5148_7_gram24.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram24_run (by decide +kernel)

private def box5148_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram23_right.bind (run row5148Orientation.signs 2 0x87a34210))).map Grid.toRows)
private def box5148_7_gram25_run0 : Option (Grid 12) := box5148_7_gram25_run0Rows.map Grid.ofRows
private theorem box5148_7_gram25_run0_eq : (box5148_7_gram23_right.bind (run row5148Orientation.signs 2 0x87a34210)) = box5148_7_gram25_run0 := by decide +kernel

private theorem box5148_7_gram25_run : box5148_7_gram23_right.bind (run row5148Orientation.signs 2 0x87a34210) = box5148_7_gram25_run0 :=
  box5148_7_gram25_run0_eq

private def box5148_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram25_run0 0 0 2 10 (183543774278826) false).map Grid.toRows)
private def box5148_7_gram25_left : Option (Grid 12) := box5148_7_gram25_leftRows.map Grid.ofRows
private theorem box5148_7_gram25_left_eq : splitChild? row5148Orientation.signs box5148_7_gram25_run0 0 0 2 10 (183543774278826) false = box5148_7_gram25_left := by decide +kernel

private def box5148_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram25_run0 0 0 2 10 (183543774278826) true).map Grid.toRows)
private def box5148_7_gram25_right : Option (Grid 12) := box5148_7_gram25_rightRows.map Grid.ofRows
private theorem box5148_7_gram25_right_eq : splitChild? row5148Orientation.signs box5148_7_gram25_run0 0 0 2 10 (183543774278826) true = box5148_7_gram25_right := by decide +kernel

private def box5148_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram25_left.bind (run row5148Orientation.signs 8 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a432824140314321423042a8a4838143a431a031403143214230a1324031432142a8a162))).map Grid.toRows)
private def box5148_7_gram26_run0 : Option (Grid 12) := box5148_7_gram26_run0Rows.map Grid.ofRows
private theorem box5148_7_gram26_run0_eq : (box5148_7_gram25_left.bind (run row5148Orientation.signs 8 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a432824140314321423042a8a4838143a431a031403143214230a1324031432142a8a162)) = box5148_7_gram26_run0 := by decide +kernel

private def box5148_7_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram26_run0.bind (run row5148Orientation.signs 8 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a432824140314321423042a8a4838143a431a031))).map Grid.toRows)
private def box5148_7_gram26_run8 : Option (Grid 12) := box5148_7_gram26_run8Rows.map Grid.ofRows
private theorem box5148_7_gram26_run8_eq : (box5148_7_gram26_run0.bind (run row5148Orientation.signs 8 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a432824140314321423042a8a4838143a431a031)) = box5148_7_gram26_run8 := by decide +kernel

private def box5148_7_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram26_run8.bind (run row5148Orientation.signs 8 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a4328241))).map Grid.toRows)
private def box5148_7_gram26_run16 : Option (Grid 12) := box5148_7_gram26_run16Rows.map Grid.ofRows
private theorem box5148_7_gram26_run16_eq : (box5148_7_gram26_run8.bind (run row5148Orientation.signs 8 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a4328241)) = box5148_7_gram26_run16 := by decide +kernel

private def box5148_7_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram26_run16.bind (run row5148Orientation.signs 8 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321))).map Grid.toRows)
private def box5148_7_gram26_run24 : Option (Grid 12) := box5148_7_gram26_run24Rows.map Grid.ofRows
private theorem box5148_7_gram26_run24_eq : (box5148_7_gram26_run16.bind (run row5148Orientation.signs 8 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321)) = box5148_7_gram26_run24 := by decide +kernel

private def box5148_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram26_run24.bind (run row5148Orientation.signs 8 0x836283428241324143213240423042a840a8a48382438143))).map Grid.toRows)
private def box5148_7_gram26_run32 : Option (Grid 12) := box5148_7_gram26_run32Rows.map Grid.ofRows
private theorem box5148_7_gram26_run32_eq : (box5148_7_gram26_run24.bind (run row5148Orientation.signs 8 0x836283428241324143213240423042a840a8a48382438143)) = box5148_7_gram26_run32 := by decide +kernel

private def box5148_7_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram26_run32.bind (run row5148Orientation.signs 4 0x8362834282413241))).map Grid.toRows)
private def box5148_7_gram26_run40 : Option (Grid 12) := box5148_7_gram26_run40Rows.map Grid.ofRows
private theorem box5148_7_gram26_run40_eq : (box5148_7_gram26_run32.bind (run row5148Orientation.signs 4 0x8362834282413241)) = box5148_7_gram26_run40 := by decide +kernel

private theorem box5148_7_gram26_run : box5148_7_gram25_left.bind (run row5148Orientation.signs 44 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a432824140314321423042a8a4838143a431a031403143214230a1324031432142a8a162) = box5148_7_gram26_run40 :=
  run_from_eq row5148Orientation.signs 8 36 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a432824140314321423042a8a4838143a431a031403143214230a1324031432142a8a162 box5148_7_gram26_run0_eq (run_from_eq row5148Orientation.signs 8 28 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a432824140314321423042a8a4838143a431a031 box5148_7_gram26_run8_eq (run_from_eq row5148Orientation.signs 8 20 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a4328241 box5148_7_gram26_run16_eq (run_from_eq row5148Orientation.signs 8 12 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321 box5148_7_gram26_run24_eq (run_from_eq row5148Orientation.signs 8 4 0x836283428241324143213240423042a840a8a48382438143 box5148_7_gram26_run32_eq (box5148_7_gram26_run40_eq)))))

def box5148_7_gram26 : Tree 12 := .close 44 0x836283428241324143213240423042a840a8a48382438143a043804381628062a432824140314321423042a8a483824381438162a432824140314321423042a8a4838143a431a031403143214230a1324031432142a8a162
private theorem box5148_7_gram26_checked : box5148_7_gram26.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram26_run (by decide +kernel)

private def box5148_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram25_right.bind (run row5148Orientation.signs 8 0x325053a775835063653253a77583758085a3532050635062653253205063653253205063653253a7758085a253628062506282a365a2a652a632))).map Grid.toRows)
private def box5148_7_gram27_run0 : Option (Grid 12) := box5148_7_gram27_run0Rows.map Grid.ofRows
private theorem box5148_7_gram27_run0_eq : (box5148_7_gram25_right.bind (run row5148Orientation.signs 8 0x325053a775835063653253a77583758085a3532050635062653253205063653253205063653253a7758085a253628062506282a365a2a652a632)) = box5148_7_gram27_run0 := by decide +kernel

private def box5148_7_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram27_run0.bind (run row5148Orientation.signs 8 0x325053a775835063653253a77583758085a3532050635062653253205063653253205063653253a77580))).map Grid.toRows)
private def box5148_7_gram27_run8 : Option (Grid 12) := box5148_7_gram27_run8Rows.map Grid.ofRows
private theorem box5148_7_gram27_run8_eq : (box5148_7_gram27_run0.bind (run row5148Orientation.signs 8 0x325053a775835063653253a77583758085a3532050635062653253205063653253205063653253a77580)) = box5148_7_gram27_run8 := by decide +kernel

private def box5148_7_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram27_run8.bind (run row5148Orientation.signs 8 0x325053a775835063653253a77583758085a35320506350626532))).map Grid.toRows)
private def box5148_7_gram27_run16 : Option (Grid 12) := box5148_7_gram27_run16Rows.map Grid.ofRows
private theorem box5148_7_gram27_run16_eq : (box5148_7_gram27_run8.bind (run row5148Orientation.signs 8 0x325053a775835063653253a77583758085a35320506350626532)) = box5148_7_gram27_run16 := by decide +kernel

private def box5148_7_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram27_run16.bind (run row5148Orientation.signs 5 0x325053a7758350636532))).map Grid.toRows)
private def box5148_7_gram27_run24 : Option (Grid 12) := box5148_7_gram27_run24Rows.map Grid.ofRows
private theorem box5148_7_gram27_run24_eq : (box5148_7_gram27_run16.bind (run row5148Orientation.signs 5 0x325053a7758350636532)) = box5148_7_gram27_run24 := by decide +kernel

private theorem box5148_7_gram27_run : box5148_7_gram25_right.bind (run row5148Orientation.signs 29 0x325053a775835063653253a77583758085a3532050635062653253205063653253205063653253a7758085a253628062506282a365a2a652a632) = box5148_7_gram27_run24 :=
  run_from_eq row5148Orientation.signs 8 21 0x325053a775835063653253a77583758085a3532050635062653253205063653253205063653253a7758085a253628062506282a365a2a652a632 box5148_7_gram27_run0_eq (run_from_eq row5148Orientation.signs 8 13 0x325053a775835063653253a77583758085a3532050635062653253205063653253205063653253a77580 box5148_7_gram27_run8_eq (run_from_eq row5148Orientation.signs 8 5 0x325053a775835063653253a77583758085a35320506350626532 box5148_7_gram27_run16_eq (box5148_7_gram27_run24_eq)))

def box5148_7_gram27 : Tree 12 := .close 29 0x325053a775835063653253a77583758085a3532050635062653253205063653253205063653253a7758085a253628062506282a365a2a652a632
private theorem box5148_7_gram27_checked : box5148_7_gram27.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram27_run (by decide +kernel)

def box5148_7_gram25 : Tree 12 := .split 2 0x87a34210 2 10 (183543774278826) box5148_7_gram26 box5148_7_gram27
private theorem box5148_7_gram25_checked : box5148_7_gram25.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram23_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram25_run box5148_7_gram25_left_eq box5148_7_gram25_right_eq box5148_7_gram26_checked box5148_7_gram27_checked

def box5148_7_gram23 : Tree 12 := .split 19 0x6032403132108263816243812130321082638162613221303210826321303210213032102130 3 10 (-111080699513691) box5148_7_gram24 box5148_7_gram25
private theorem box5148_7_gram23_checked : box5148_7_gram23.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram23_run box5148_7_gram23_left_eq box5148_7_gram23_right_eq box5148_7_gram24_checked box5148_7_gram25_checked

def box5148_7_gram17 : Tree 12 := .split 1 0xa652 2 3 (81964124983026) box5148_7_gram18 box5148_7_gram23
private theorem box5148_7_gram17_checked : box5148_7_gram17.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram17_run box5148_7_gram17_left_eq box5148_7_gram17_right_eq box5148_7_gram18_checked box5148_7_gram23_checked

def box5148_7_gram9 : Tree 12 := .split 4 0xa683a387a483a163 2 10 (160344178163677) box5148_7_gram10 box5148_7_gram17
private theorem box5148_7_gram9_checked : box5148_7_gram9.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box5148_7_gram9_run box5148_7_gram9_left_eq box5148_7_gram9_right_eq box5148_7_gram10_checked box5148_7_gram17_checked

private def box5148_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073))).map Grid.toRows)
private def box5148_7_gram28_run0 : Option (Grid 12) := box5148_7_gram28_run0Rows.map Grid.ofRows
private theorem box5148_7_gram28_run0_eq : (box5148_7_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073)) = box5148_7_gram28_run0 := by decide +kernel

private theorem box5148_7_gram28_run : box5148_7_gram8_right.bind (run row5148Orientation.signs 2 0x53a7a073) = box5148_7_gram28_run0 :=
  box5148_7_gram28_run0_eq

private def box5148_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram28_run0 0 0 2 10 (160344178163677) false).map Grid.toRows)
private def box5148_7_gram28_left : Option (Grid 12) := box5148_7_gram28_leftRows.map Grid.ofRows
private theorem box5148_7_gram28_left_eq : splitChild? row5148Orientation.signs box5148_7_gram28_run0 0 0 2 10 (160344178163677) false = box5148_7_gram28_left := by decide +kernel

private def box5148_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram28_run0 0 0 2 10 (160344178163677) true).map Grid.toRows)
private def box5148_7_gram28_right : Option (Grid 12) := box5148_7_gram28_rightRows.map Grid.ofRows
private theorem box5148_7_gram28_right_eq : splitChild? row5148Orientation.signs box5148_7_gram28_run0 0 0 2 10 (160344178163677) true = box5148_7_gram28_right := by decide +kernel

private theorem box5148_7_gram29_run : box5148_7_gram28_left.bind (run row5148Orientation.signs 0 0x0) = box5148_7_gram28_left :=
  run_from_zero row5148Orientation.signs 0 box5148_7_gram28_left

private def box5148_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram28_left 0 0 2 3 (81964124983026) false).map Grid.toRows)
private def box5148_7_gram29_left : Option (Grid 12) := box5148_7_gram29_leftRows.map Grid.ofRows
private theorem box5148_7_gram29_left_eq : splitChild? row5148Orientation.signs box5148_7_gram28_left 0 0 2 3 (81964124983026) false = box5148_7_gram29_left := by decide +kernel

private def box5148_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram28_left 0 0 2 3 (81964124983026) true).map Grid.toRows)
private def box5148_7_gram29_right : Option (Grid 12) := box5148_7_gram29_rightRows.map Grid.ofRows
private theorem box5148_7_gram29_right_eq : splitChild? row5148Orientation.signs box5148_7_gram28_left 0 0 2 3 (81964124983026) true = box5148_7_gram29_right := by decide +kernel

private def box5148_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram29_left.bind (run row5148Orientation.signs 3 0x32a882a38263))).map Grid.toRows)
private def box5148_7_gram30_run0 : Option (Grid 12) := box5148_7_gram30_run0Rows.map Grid.ofRows
private theorem box5148_7_gram30_run0_eq : (box5148_7_gram29_left.bind (run row5148Orientation.signs 3 0x32a882a38263)) = box5148_7_gram30_run0 := by decide +kernel

private theorem box5148_7_gram30_run : box5148_7_gram29_left.bind (run row5148Orientation.signs 3 0x32a882a38263) = box5148_7_gram30_run0 :=
  box5148_7_gram30_run0_eq

def box5148_7_gram30 : Tree 12 := .close 3 0x32a882a38263
private theorem box5148_7_gram30_checked : box5148_7_gram30.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram30_run (by decide +kernel)

private def box5148_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram29_right.bind (run row5148Orientation.signs 8 0xba60a630b0a7b063ba32a03260323210b362a06221303210a6b2ba3260322130))).map Grid.toRows)
private def box5148_7_gram31_run0 : Option (Grid 12) := box5148_7_gram31_run0Rows.map Grid.ofRows
private theorem box5148_7_gram31_run0_eq : (box5148_7_gram29_right.bind (run row5148Orientation.signs 8 0xba60a630b0a7b063ba32a03260323210b362a06221303210a6b2ba3260322130)) = box5148_7_gram31_run0 := by decide +kernel

private def box5148_7_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram31_run0.bind (run row5148Orientation.signs 8 0xba60a630b0a7b063ba32a03260323210))).map Grid.toRows)
private def box5148_7_gram31_run8 : Option (Grid 12) := box5148_7_gram31_run8Rows.map Grid.ofRows
private theorem box5148_7_gram31_run8_eq : (box5148_7_gram31_run0.bind (run row5148Orientation.signs 8 0xba60a630b0a7b063ba32a03260323210)) = box5148_7_gram31_run8 := by decide +kernel

private theorem box5148_7_gram31_run : box5148_7_gram29_right.bind (run row5148Orientation.signs 16 0xba60a630b0a7b063ba32a03260323210b362a06221303210a6b2ba3260322130) = box5148_7_gram31_run8 :=
  run_from_eq row5148Orientation.signs 8 8 0xba60a630b0a7b063ba32a03260323210b362a06221303210a6b2ba3260322130 box5148_7_gram31_run0_eq (box5148_7_gram31_run8_eq)

def box5148_7_gram31 : Tree 12 := .close 16 0xba60a630b0a7b063ba32a03260323210b362a06221303210a6b2ba3260322130
private theorem box5148_7_gram31_checked : box5148_7_gram31.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram31_run (by decide +kernel)

def box5148_7_gram29 : Tree 12 := .split 0 0x0 2 3 (81964124983026) box5148_7_gram30 box5148_7_gram31
private theorem box5148_7_gram29_checked : box5148_7_gram29.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box5148_7_gram29_run box5148_7_gram29_left_eq box5148_7_gram29_right_eq box5148_7_gram30_checked box5148_7_gram31_checked

private def box5148_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram28_right.bind (run row5148Orientation.signs 1 0xa652))).map Grid.toRows)
private def box5148_7_gram32_run0 : Option (Grid 12) := box5148_7_gram32_run0Rows.map Grid.ofRows
private theorem box5148_7_gram32_run0_eq : (box5148_7_gram28_right.bind (run row5148Orientation.signs 1 0xa652)) = box5148_7_gram32_run0 := by decide +kernel

private theorem box5148_7_gram32_run : box5148_7_gram28_right.bind (run row5148Orientation.signs 1 0xa652) = box5148_7_gram32_run0 :=
  box5148_7_gram32_run0_eq

private def box5148_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram32_run0 0 0 2 3 (81964124983026) false).map Grid.toRows)
private def box5148_7_gram32_left : Option (Grid 12) := box5148_7_gram32_leftRows.map Grid.ofRows
private theorem box5148_7_gram32_left_eq : splitChild? row5148Orientation.signs box5148_7_gram32_run0 0 0 2 3 (81964124983026) false = box5148_7_gram32_left := by decide +kernel

private def box5148_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram32_run0 0 0 2 3 (81964124983026) true).map Grid.toRows)
private def box5148_7_gram32_right : Option (Grid 12) := box5148_7_gram32_rightRows.map Grid.ofRows
private theorem box5148_7_gram32_right_eq : splitChild? row5148Orientation.signs box5148_7_gram32_run0 0 0 2 3 (81964124983026) true = box5148_7_gram32_right := by decide +kernel

private def box5148_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram32_left.bind (run row5148Orientation.signs 8 0x326161302130b06385a280626032326121308263b362))).map Grid.toRows)
private def box5148_7_gram33_run0 : Option (Grid 12) := box5148_7_gram33_run0Rows.map Grid.ofRows
private theorem box5148_7_gram33_run0_eq : (box5148_7_gram32_left.bind (run row5148Orientation.signs 8 0x326161302130b06385a280626032326121308263b362)) = box5148_7_gram33_run0 := by decide +kernel

private def box5148_7_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram33_run0.bind (run row5148Orientation.signs 3 0x326161302130))).map Grid.toRows)
private def box5148_7_gram33_run8 : Option (Grid 12) := box5148_7_gram33_run8Rows.map Grid.ofRows
private theorem box5148_7_gram33_run8_eq : (box5148_7_gram33_run0.bind (run row5148Orientation.signs 3 0x326161302130)) = box5148_7_gram33_run8 := by decide +kernel

private theorem box5148_7_gram33_run : box5148_7_gram32_left.bind (run row5148Orientation.signs 11 0x326161302130b06385a280626032326121308263b362) = box5148_7_gram33_run8 :=
  run_from_eq row5148Orientation.signs 8 3 0x326161302130b06385a280626032326121308263b362 box5148_7_gram33_run0_eq (box5148_7_gram33_run8_eq)

private def box5148_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram33_run8 0 0 3 10 (-52038327616834) false).map Grid.toRows)
private def box5148_7_gram33_left : Option (Grid 12) := box5148_7_gram33_leftRows.map Grid.ofRows
private theorem box5148_7_gram33_left_eq : splitChild? row5148Orientation.signs box5148_7_gram33_run8 0 0 3 10 (-52038327616834) false = box5148_7_gram33_left := by decide +kernel

private def box5148_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram33_run8 0 0 3 10 (-52038327616834) true).map Grid.toRows)
private def box5148_7_gram33_right : Option (Grid 12) := box5148_7_gram33_rightRows.map Grid.ofRows
private theorem box5148_7_gram33_right_eq : splitChild? row5148Orientation.signs box5148_7_gram33_run8 0 0 3 10 (-52038327616834) true = box5148_7_gram33_right := by decide +kernel

private theorem box5148_7_gram34_run : box5148_7_gram33_left.bind (run row5148Orientation.signs 0 0x0) = box5148_7_gram33_left :=
  run_from_zero row5148Orientation.signs 0 box5148_7_gram33_left

private def box5148_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram33_left 0 0 2 10 (183543774278826) false).map Grid.toRows)
private def box5148_7_gram34_left : Option (Grid 12) := box5148_7_gram34_leftRows.map Grid.ofRows
private theorem box5148_7_gram34_left_eq : splitChild? row5148Orientation.signs box5148_7_gram33_left 0 0 2 10 (183543774278826) false = box5148_7_gram34_left := by decide +kernel

private def box5148_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram33_left 0 0 2 10 (183543774278826) true).map Grid.toRows)
private def box5148_7_gram34_right : Option (Grid 12) := box5148_7_gram34_rightRows.map Grid.ofRows
private theorem box5148_7_gram34_right_eq : splitChild? row5148Orientation.signs box5148_7_gram33_left 0 0 2 10 (183543774278826) true = box5148_7_gram34_right := by decide +kernel

private def box5148_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram34_left.bind (run row5148Orientation.signs 8 0xb832b8a0a0b7b3a7328682a3a062ba32a632))).map Grid.toRows)
private def box5148_7_gram35_run0 : Option (Grid 12) := box5148_7_gram35_run0Rows.map Grid.ofRows
private theorem box5148_7_gram35_run0_eq : (box5148_7_gram34_left.bind (run row5148Orientation.signs 8 0xb832b8a0a0b7b3a7328682a3a062ba32a632)) = box5148_7_gram35_run0 := by decide +kernel

private def box5148_7_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram35_run0.bind (run row5148Orientation.signs 1 0xb832))).map Grid.toRows)
private def box5148_7_gram35_run8 : Option (Grid 12) := box5148_7_gram35_run8Rows.map Grid.ofRows
private theorem box5148_7_gram35_run8_eq : (box5148_7_gram35_run0.bind (run row5148Orientation.signs 1 0xb832)) = box5148_7_gram35_run8 := by decide +kernel

private theorem box5148_7_gram35_run : box5148_7_gram34_left.bind (run row5148Orientation.signs 9 0xb832b8a0a0b7b3a7328682a3a062ba32a632) = box5148_7_gram35_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0xb832b8a0a0b7b3a7328682a3a062ba32a632 box5148_7_gram35_run0_eq (box5148_7_gram35_run8_eq)

def box5148_7_gram35 : Tree 12 := .close 9 0xb832b8a0a0b7b3a7328682a3a062ba32a632
private theorem box5148_7_gram35_checked : box5148_7_gram35.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram35_run (by decide +kernel)

private def box5148_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram34_right.bind (run row5148Orientation.signs 7 0xa53253a775a353a2536265a2a652))).map Grid.toRows)
private def box5148_7_gram36_run0 : Option (Grid 12) := box5148_7_gram36_run0Rows.map Grid.ofRows
private theorem box5148_7_gram36_run0_eq : (box5148_7_gram34_right.bind (run row5148Orientation.signs 7 0xa53253a775a353a2536265a2a652)) = box5148_7_gram36_run0 := by decide +kernel

private theorem box5148_7_gram36_run : box5148_7_gram34_right.bind (run row5148Orientation.signs 7 0xa53253a775a353a2536265a2a652) = box5148_7_gram36_run0 :=
  box5148_7_gram36_run0_eq

def box5148_7_gram36 : Tree 12 := .close 7 0xa53253a775a353a2536265a2a652
private theorem box5148_7_gram36_checked : box5148_7_gram36.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram36_run (by decide +kernel)

def box5148_7_gram34 : Tree 12 := .split 0 0x0 2 10 (183543774278826) box5148_7_gram35 box5148_7_gram36
private theorem box5148_7_gram34_checked : box5148_7_gram34.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box5148_7_gram34_run box5148_7_gram34_left_eq box5148_7_gram34_right_eq box5148_7_gram35_checked box5148_7_gram36_checked

private def box5148_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram33_right.bind (run row5148Orientation.signs 4 0x5320506265a253a7))).map Grid.toRows)
private def box5148_7_gram37_run0 : Option (Grid 12) := box5148_7_gram37_run0Rows.map Grid.ofRows
private theorem box5148_7_gram37_run0_eq : (box5148_7_gram33_right.bind (run row5148Orientation.signs 4 0x5320506265a253a7)) = box5148_7_gram37_run0 := by decide +kernel

private theorem box5148_7_gram37_run : box5148_7_gram33_right.bind (run row5148Orientation.signs 4 0x5320506265a253a7) = box5148_7_gram37_run0 :=
  box5148_7_gram37_run0_eq

private def box5148_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram37_run0 0 0 2 10 (183543774278826) false).map Grid.toRows)
private def box5148_7_gram37_left : Option (Grid 12) := box5148_7_gram37_leftRows.map Grid.ofRows
private theorem box5148_7_gram37_left_eq : splitChild? row5148Orientation.signs box5148_7_gram37_run0 0 0 2 10 (183543774278826) false = box5148_7_gram37_left := by decide +kernel

private def box5148_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram37_run0 0 0 2 10 (183543774278826) true).map Grid.toRows)
private def box5148_7_gram37_right : Option (Grid 12) := box5148_7_gram37_rightRows.map Grid.ofRows
private theorem box5148_7_gram37_right_eq : splitChild? row5148Orientation.signs box5148_7_gram37_run0 0 0 2 10 (183543774278826) true = box5148_7_gram37_right := by decide +kernel

private def box5148_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram37_left.bind (run row5148Orientation.signs 1 0x82a3))).map Grid.toRows)
private def box5148_7_gram38_run0 : Option (Grid 12) := box5148_7_gram38_run0Rows.map Grid.ofRows
private theorem box5148_7_gram38_run0_eq : (box5148_7_gram37_left.bind (run row5148Orientation.signs 1 0x82a3)) = box5148_7_gram38_run0 := by decide +kernel

private theorem box5148_7_gram38_run : box5148_7_gram37_left.bind (run row5148Orientation.signs 1 0x82a3) = box5148_7_gram38_run0 :=
  box5148_7_gram38_run0_eq

def box5148_7_gram38 : Tree 12 := .close 1 0x82a3
private theorem box5148_7_gram38_checked : box5148_7_gram38.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram38_run (by decide +kernel)

private def box5148_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram37_right.bind (run row5148Orientation.signs 5 0x8362835285a382a353a2))).map Grid.toRows)
private def box5148_7_gram39_run0 : Option (Grid 12) := box5148_7_gram39_run0Rows.map Grid.ofRows
private theorem box5148_7_gram39_run0_eq : (box5148_7_gram37_right.bind (run row5148Orientation.signs 5 0x8362835285a382a353a2)) = box5148_7_gram39_run0 := by decide +kernel

private theorem box5148_7_gram39_run : box5148_7_gram37_right.bind (run row5148Orientation.signs 5 0x8362835285a382a353a2) = box5148_7_gram39_run0 :=
  box5148_7_gram39_run0_eq

def box5148_7_gram39 : Tree 12 := .close 5 0x8362835285a382a353a2
private theorem box5148_7_gram39_checked : box5148_7_gram39.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram39_run (by decide +kernel)

def box5148_7_gram37 : Tree 12 := .split 4 0x5320506265a253a7 2 10 (183543774278826) box5148_7_gram38 box5148_7_gram39
private theorem box5148_7_gram37_checked : box5148_7_gram37.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram37_run box5148_7_gram37_left_eq box5148_7_gram37_right_eq box5148_7_gram38_checked box5148_7_gram39_checked

def box5148_7_gram33 : Tree 12 := .split 11 0x326161302130b06385a280626032326121308263b362 3 10 (-52038327616834) box5148_7_gram34 box5148_7_gram37
private theorem box5148_7_gram33_checked : box5148_7_gram33.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box5148_7_gram33_run box5148_7_gram33_left_eq box5148_7_gram33_right_eq box5148_7_gram34_checked box5148_7_gram37_checked

private def box5148_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram32_right.bind (run row5148Orientation.signs 8 0xa18340318263b36260324381321081628062213053203210826350626032213032102130))).map Grid.toRows)
private def box5148_7_gram40_run0 : Option (Grid 12) := box5148_7_gram40_run0Rows.map Grid.ofRows
private theorem box5148_7_gram40_run0_eq : (box5148_7_gram32_right.bind (run row5148Orientation.signs 8 0xa18340318263b36260324381321081628062213053203210826350626032213032102130)) = box5148_7_gram40_run0 := by decide +kernel

private def box5148_7_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram40_run0.bind (run row5148Orientation.signs 8 0xa18340318263b362603243813210816280622130))).map Grid.toRows)
private def box5148_7_gram40_run8 : Option (Grid 12) := box5148_7_gram40_run8Rows.map Grid.ofRows
private theorem box5148_7_gram40_run8_eq : (box5148_7_gram40_run0.bind (run row5148Orientation.signs 8 0xa18340318263b362603243813210816280622130)) = box5148_7_gram40_run8 := by decide +kernel

private def box5148_7_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram40_run8.bind (run row5148Orientation.signs 2 0xa1834031))).map Grid.toRows)
private def box5148_7_gram40_run16 : Option (Grid 12) := box5148_7_gram40_run16Rows.map Grid.ofRows
private theorem box5148_7_gram40_run16_eq : (box5148_7_gram40_run8.bind (run row5148Orientation.signs 2 0xa1834031)) = box5148_7_gram40_run16 := by decide +kernel

private theorem box5148_7_gram40_run : box5148_7_gram32_right.bind (run row5148Orientation.signs 18 0xa18340318263b36260324381321081628062213053203210826350626032213032102130) = box5148_7_gram40_run16 :=
  run_from_eq row5148Orientation.signs 8 10 0xa18340318263b36260324381321081628062213053203210826350626032213032102130 box5148_7_gram40_run0_eq (run_from_eq row5148Orientation.signs 8 2 0xa18340318263b362603243813210816280622130 box5148_7_gram40_run8_eq (box5148_7_gram40_run16_eq))

private def box5148_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram40_run16 0 0 3 10 (-52038327616834) false).map Grid.toRows)
private def box5148_7_gram40_left : Option (Grid 12) := box5148_7_gram40_leftRows.map Grid.ofRows
private theorem box5148_7_gram40_left_eq : splitChild? row5148Orientation.signs box5148_7_gram40_run16 0 0 3 10 (-52038327616834) false = box5148_7_gram40_left := by decide +kernel

private def box5148_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram40_run16 0 0 3 10 (-52038327616834) true).map Grid.toRows)
private def box5148_7_gram40_right : Option (Grid 12) := box5148_7_gram40_rightRows.map Grid.ofRows
private theorem box5148_7_gram40_right_eq : splitChild? row5148Orientation.signs box5148_7_gram40_run16 0 0 3 10 (-52038327616834) true = box5148_7_gram40_right := by decide +kernel

private def box5148_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram40_left.bind (run row5148Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box5148_7_gram41_run0 : Option (Grid 12) := box5148_7_gram41_run0Rows.map Grid.ofRows
private theorem box5148_7_gram41_run0_eq : (box5148_7_gram40_left.bind (run row5148Orientation.signs 1 0x87a3)) = box5148_7_gram41_run0 := by decide +kernel

private theorem box5148_7_gram41_run : box5148_7_gram40_left.bind (run row5148Orientation.signs 1 0x87a3) = box5148_7_gram41_run0 :=
  box5148_7_gram41_run0_eq

private def box5148_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram41_run0 0 0 2 10 (183543774278826) false).map Grid.toRows)
private def box5148_7_gram41_left : Option (Grid 12) := box5148_7_gram41_leftRows.map Grid.ofRows
private theorem box5148_7_gram41_left_eq : splitChild? row5148Orientation.signs box5148_7_gram41_run0 0 0 2 10 (183543774278826) false = box5148_7_gram41_left := by decide +kernel

private def box5148_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram41_run0 0 0 2 10 (183543774278826) true).map Grid.toRows)
private def box5148_7_gram41_right : Option (Grid 12) := box5148_7_gram41_rightRows.map Grid.ofRows
private theorem box5148_7_gram41_right_eq : splitChild? row5148Orientation.signs box5148_7_gram41_run0 0 0 2 10 (183543774278826) true = box5148_7_gram41_right := by decide +kernel

private def box5148_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram41_left.bind (run row5148Orientation.signs 8 0xba60a630a0b7b0a7b063ba32a032b3a7a062ba32))).map Grid.toRows)
private def box5148_7_gram42_run0 : Option (Grid 12) := box5148_7_gram42_run0Rows.map Grid.ofRows
private theorem box5148_7_gram42_run0_eq : (box5148_7_gram41_left.bind (run row5148Orientation.signs 8 0xba60a630a0b7b0a7b063ba32a032b3a7a062ba32)) = box5148_7_gram42_run0 := by decide +kernel

private def box5148_7_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram42_run0.bind (run row5148Orientation.signs 2 0xba60a630))).map Grid.toRows)
private def box5148_7_gram42_run8 : Option (Grid 12) := box5148_7_gram42_run8Rows.map Grid.ofRows
private theorem box5148_7_gram42_run8_eq : (box5148_7_gram42_run0.bind (run row5148Orientation.signs 2 0xba60a630)) = box5148_7_gram42_run8 := by decide +kernel

private theorem box5148_7_gram42_run : box5148_7_gram41_left.bind (run row5148Orientation.signs 10 0xba60a630a0b7b0a7b063ba32a032b3a7a062ba32) = box5148_7_gram42_run8 :=
  run_from_eq row5148Orientation.signs 8 2 0xba60a630a0b7b0a7b063ba32a032b3a7a062ba32 box5148_7_gram42_run0_eq (box5148_7_gram42_run8_eq)

def box5148_7_gram42 : Tree 12 := .close 10 0xba60a630a0b7b0a7b063ba32a032b3a7a062ba32
private theorem box5148_7_gram42_checked : box5148_7_gram42.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram42_run (by decide +kernel)

private def box5148_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram41_right.bind (run row5148Orientation.signs 8 0xa53253a77583a35253a7758085a353a25362506285a265a2a652a632))).map Grid.toRows)
private def box5148_7_gram43_run0 : Option (Grid 12) := box5148_7_gram43_run0Rows.map Grid.ofRows
private theorem box5148_7_gram43_run0_eq : (box5148_7_gram41_right.bind (run row5148Orientation.signs 8 0xa53253a77583a35253a7758085a353a25362506285a265a2a652a632)) = box5148_7_gram43_run0 := by decide +kernel

private def box5148_7_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram43_run0.bind (run row5148Orientation.signs 6 0xa53253a77583a35253a77580))).map Grid.toRows)
private def box5148_7_gram43_run8 : Option (Grid 12) := box5148_7_gram43_run8Rows.map Grid.ofRows
private theorem box5148_7_gram43_run8_eq : (box5148_7_gram43_run0.bind (run row5148Orientation.signs 6 0xa53253a77583a35253a77580)) = box5148_7_gram43_run8 := by decide +kernel

private theorem box5148_7_gram43_run : box5148_7_gram41_right.bind (run row5148Orientation.signs 14 0xa53253a77583a35253a7758085a353a25362506285a265a2a652a632) = box5148_7_gram43_run8 :=
  run_from_eq row5148Orientation.signs 8 6 0xa53253a77583a35253a7758085a353a25362506285a265a2a652a632 box5148_7_gram43_run0_eq (box5148_7_gram43_run8_eq)

def box5148_7_gram43 : Tree 12 := .close 14 0xa53253a77583a35253a7758085a353a25362506285a265a2a652a632
private theorem box5148_7_gram43_checked : box5148_7_gram43.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram43_run (by decide +kernel)

def box5148_7_gram41 : Tree 12 := .split 1 0x87a3 2 10 (183543774278826) box5148_7_gram42 box5148_7_gram43
private theorem box5148_7_gram41_checked : box5148_7_gram41.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box5148_7_gram41_run box5148_7_gram41_left_eq box5148_7_gram41_right_eq box5148_7_gram42_checked box5148_7_gram43_checked

private def box5148_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram40_right.bind (run row5148Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5148_7_gram44_run0 : Option (Grid 12) := box5148_7_gram44_run0Rows.map Grid.ofRows
private theorem box5148_7_gram44_run0_eq : (box5148_7_gram40_right.bind (run row5148Orientation.signs 1 0x4210)) = box5148_7_gram44_run0 := by decide +kernel

private theorem box5148_7_gram44_run : box5148_7_gram40_right.bind (run row5148Orientation.signs 1 0x4210) = box5148_7_gram44_run0 :=
  box5148_7_gram44_run0_eq

private def box5148_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram44_run0 0 0 2 10 (183543774278826) false).map Grid.toRows)
private def box5148_7_gram44_left : Option (Grid 12) := box5148_7_gram44_leftRows.map Grid.ofRows
private theorem box5148_7_gram44_left_eq : splitChild? row5148Orientation.signs box5148_7_gram44_run0 0 0 2 10 (183543774278826) false = box5148_7_gram44_left := by decide +kernel

private def box5148_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5148Orientation.signs box5148_7_gram44_run0 0 0 2 10 (183543774278826) true).map Grid.toRows)
private def box5148_7_gram44_right : Option (Grid 12) := box5148_7_gram44_rightRows.map Grid.ofRows
private theorem box5148_7_gram44_right_eq : splitChild? row5148Orientation.signs box5148_7_gram44_run0 0 0 2 10 (183543774278826) true = box5148_7_gram44_right := by decide +kernel

private def box5148_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram44_left.bind (run row5148Orientation.signs 8 0x817287628162713261327231762172a575a382a371a353a2a162))).map Grid.toRows)
private def box5148_7_gram45_run0 : Option (Grid 12) := box5148_7_gram45_run0Rows.map Grid.ofRows
private theorem box5148_7_gram45_run0_eq : (box5148_7_gram44_left.bind (run row5148Orientation.signs 8 0x817287628162713261327231762172a575a382a371a353a2a162)) = box5148_7_gram45_run0 := by decide +kernel

private def box5148_7_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram45_run0.bind (run row5148Orientation.signs 5 0x81728762816271326132))).map Grid.toRows)
private def box5148_7_gram45_run8 : Option (Grid 12) := box5148_7_gram45_run8Rows.map Grid.ofRows
private theorem box5148_7_gram45_run8_eq : (box5148_7_gram45_run0.bind (run row5148Orientation.signs 5 0x81728762816271326132)) = box5148_7_gram45_run8 := by decide +kernel

private theorem box5148_7_gram45_run : box5148_7_gram44_left.bind (run row5148Orientation.signs 13 0x817287628162713261327231762172a575a382a371a353a2a162) = box5148_7_gram45_run8 :=
  run_from_eq row5148Orientation.signs 8 5 0x817287628162713261327231762172a575a382a371a353a2a162 box5148_7_gram45_run0_eq (box5148_7_gram45_run8_eq)

def box5148_7_gram45 : Tree 12 := .close 13 0x817287628162713261327231762172a575a382a371a353a2a162
private theorem box5148_7_gram45_checked : box5148_7_gram45.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box5148_7_gram45_run (by decide +kernel)

private def box5148_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram44_right.bind (run row5148Orientation.signs 8 0x324142a8a483a431432142a882a3a162a652))).map Grid.toRows)
private def box5148_7_gram46_run0 : Option (Grid 12) := box5148_7_gram46_run0Rows.map Grid.ofRows
private theorem box5148_7_gram46_run0_eq : (box5148_7_gram44_right.bind (run row5148Orientation.signs 8 0x324142a8a483a431432142a882a3a162a652)) = box5148_7_gram46_run0 := by decide +kernel

private def box5148_7_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5148_7_gram46_run0.bind (run row5148Orientation.signs 1 0x3241))).map Grid.toRows)
private def box5148_7_gram46_run8 : Option (Grid 12) := box5148_7_gram46_run8Rows.map Grid.ofRows
private theorem box5148_7_gram46_run8_eq : (box5148_7_gram46_run0.bind (run row5148Orientation.signs 1 0x3241)) = box5148_7_gram46_run8 := by decide +kernel

private theorem box5148_7_gram46_run : box5148_7_gram44_right.bind (run row5148Orientation.signs 9 0x324142a8a483a431432142a882a3a162a652) = box5148_7_gram46_run8 :=
  run_from_eq row5148Orientation.signs 8 1 0x324142a8a483a431432142a882a3a162a652 box5148_7_gram46_run0_eq (box5148_7_gram46_run8_eq)

def box5148_7_gram46 : Tree 12 := .close 9 0x324142a8a483a431432142a882a3a162a652
private theorem box5148_7_gram46_checked : box5148_7_gram46.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box5148_7_gram46_run (by decide +kernel)

def box5148_7_gram44 : Tree 12 := .split 1 0x4210 2 10 (183543774278826) box5148_7_gram45 box5148_7_gram46
private theorem box5148_7_gram44_checked : box5148_7_gram44.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram44_run box5148_7_gram44_left_eq box5148_7_gram44_right_eq box5148_7_gram45_checked box5148_7_gram46_checked

def box5148_7_gram40 : Tree 12 := .split 18 0xa18340318263b36260324381321081628062213053203210826350626032213032102130 3 10 (-52038327616834) box5148_7_gram41 box5148_7_gram44
private theorem box5148_7_gram40_checked : box5148_7_gram40.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram40_run box5148_7_gram40_left_eq box5148_7_gram40_right_eq box5148_7_gram41_checked box5148_7_gram44_checked

def box5148_7_gram32 : Tree 12 := .split 1 0xa652 2 3 (81964124983026) box5148_7_gram33 box5148_7_gram40
private theorem box5148_7_gram32_checked : box5148_7_gram32.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram32_run box5148_7_gram32_left_eq box5148_7_gram32_right_eq box5148_7_gram33_checked box5148_7_gram40_checked

def box5148_7_gram28 : Tree 12 := .split 2 0x53a7a073 2 10 (160344178163677) box5148_7_gram29 box5148_7_gram32
private theorem box5148_7_gram28_checked : box5148_7_gram28.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram28_run box5148_7_gram28_left_eq box5148_7_gram28_right_eq box5148_7_gram29_checked box5148_7_gram32_checked

def box5148_7_gram8 : Tree 12 := .split 12 0x321021303210326121303210326121303210326121303210 3 10 (-82930053760888) box5148_7_gram9 box5148_7_gram28
private theorem box5148_7_gram8_checked : box5148_7_gram8.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box5148_7_gram8_run box5148_7_gram8_left_eq box5148_7_gram8_right_eq box5148_7_gram9_checked box5148_7_gram28_checked

def box5148_7_gram0 : Tree 12 := .split 4 0x32612130a4834381 2 10 (113944985933378) box5148_7_gram1 box5148_7_gram8
private theorem box5148_7_gram0_checked : box5148_7_gram0.checkToFrom row5148Orientation.signs (fun _ => false) box5148_7_start = true :=
  Tree.checkToFrom_split_eq box5148_7_gram0_run box5148_7_gram0_left_eq box5148_7_gram0_right_eq box5148_7_gram1_checked box5148_7_gram8_checked

def box5148_7 : CoherenceTree 12 := .box box5148_7_gram0

theorem box5148_7_checked : box5148_7.withAngles row5148Pattern row5148Orientation.signs row5148Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5148Pattern) (s := row5148Orientation.signs) (cuts := row5148Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box5148_7_gram0)
    box5148_7_start_eq box5148_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
