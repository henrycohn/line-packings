module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11104_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11104_1_start : Option (Grid 12) := box11104_1_startRows.map Grid.ofRows
private theorem box11104_1_start_eq : (some (angleStart row11104Pattern row11104Cuts (204157319045446, 204526754952379))) = box11104_1_start := by decide +kernel

private def box11104_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_start.bind (run row11104Orientation.signs 4 0x321091a7a197a7b9))).map Grid.toRows)
private def box11104_1_gram0_run0 : Option (Grid 12) := box11104_1_gram0_run0Rows.map Grid.ofRows
private theorem box11104_1_gram0_run0_eq : (box11104_1_start.bind (run row11104Orientation.signs 4 0x321091a7a197a7b9)) = box11104_1_gram0_run0 := by decide +kernel

private theorem box11104_1_gram0_run : box11104_1_start.bind (run row11104Orientation.signs 4 0x321091a7a197a7b9) = box11104_1_gram0_run0 :=
  box11104_1_gram0_run0_eq

private def box11104_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram0_run0 0 0 3 6 (109603744591009) false).map Grid.toRows)
private def box11104_1_gram0_left : Option (Grid 12) := box11104_1_gram0_leftRows.map Grid.ofRows
private theorem box11104_1_gram0_left_eq : splitChild? row11104Orientation.signs box11104_1_gram0_run0 0 0 3 6 (109603744591009) false = box11104_1_gram0_left := by decide +kernel

private def box11104_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram0_run0 0 0 3 6 (109603744591009) true).map Grid.toRows)
private def box11104_1_gram0_right : Option (Grid 12) := box11104_1_gram0_rightRows.map Grid.ofRows
private theorem box11104_1_gram0_right_eq : splitChild? row11104Orientation.signs box11104_1_gram0_run0 0 0 3 6 (109603744591009) true = box11104_1_gram0_right := by decide +kernel

private theorem box11104_1_gram1_run : box11104_1_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_1_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_1_gram0_left

private def box11104_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram0_left 0 0 3 4 (99146760894470) false).map Grid.toRows)
private def box11104_1_gram1_left : Option (Grid 12) := box11104_1_gram1_leftRows.map Grid.ofRows
private theorem box11104_1_gram1_left_eq : splitChild? row11104Orientation.signs box11104_1_gram0_left 0 0 3 4 (99146760894470) false = box11104_1_gram1_left := by decide +kernel

private def box11104_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram0_left 0 0 3 4 (99146760894470) true).map Grid.toRows)
private def box11104_1_gram1_right : Option (Grid 12) := box11104_1_gram1_rightRows.map Grid.ofRows
private theorem box11104_1_gram1_right_eq : splitChild? row11104Orientation.signs box11104_1_gram0_left 0 0 3 4 (99146760894470) true = box11104_1_gram1_right := by decide +kernel

private theorem box11104_1_gram2_run : box11104_1_gram1_left.bind (run row11104Orientation.signs 0 0x0) = box11104_1_gram1_left :=
  run_from_zero row11104Orientation.signs 0 box11104_1_gram1_left

private def box11104_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram1_left 0 0 3 6 (62142239410324) false).map Grid.toRows)
private def box11104_1_gram2_left : Option (Grid 12) := box11104_1_gram2_leftRows.map Grid.ofRows
private theorem box11104_1_gram2_left_eq : splitChild? row11104Orientation.signs box11104_1_gram1_left 0 0 3 6 (62142239410324) false = box11104_1_gram2_left := by decide +kernel

private def box11104_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram1_left 0 0 3 6 (62142239410324) true).map Grid.toRows)
private def box11104_1_gram2_right : Option (Grid 12) := box11104_1_gram2_rightRows.map Grid.ofRows
private theorem box11104_1_gram2_right_eq : splitChild? row11104Orientation.signs box11104_1_gram1_left 0 0 3 6 (62142239410324) true = box11104_1_gram2_right := by decide +kernel

private theorem box11104_1_gram3_run : box11104_1_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_1_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_1_gram2_left

private def box11104_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram2_left 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11104_1_gram3_left : Option (Grid 12) := box11104_1_gram3_leftRows.map Grid.ofRows
private theorem box11104_1_gram3_left_eq : splitChild? row11104Orientation.signs box11104_1_gram2_left 0 0 3 4 (56913747562055) false = box11104_1_gram3_left := by decide +kernel

private def box11104_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram2_left 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11104_1_gram3_right : Option (Grid 12) := box11104_1_gram3_rightRows.map Grid.ofRows
private theorem box11104_1_gram3_right_eq : splitChild? row11104Orientation.signs box11104_1_gram2_left 0 0 3 4 (56913747562055) true = box11104_1_gram3_right := by decide +kernel

private def box11104_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram3_left.bind (run row11104Orientation.signs 4 0x3240214081434031))).map Grid.toRows)
private def box11104_1_gram4_run0 : Option (Grid 12) := box11104_1_gram4_run0Rows.map Grid.ofRows
private theorem box11104_1_gram4_run0_eq : (box11104_1_gram3_left.bind (run row11104Orientation.signs 4 0x3240214081434031)) = box11104_1_gram4_run0 := by decide +kernel

private theorem box11104_1_gram4_run : box11104_1_gram3_left.bind (run row11104Orientation.signs 4 0x3240214081434031) = box11104_1_gram4_run0 :=
  box11104_1_gram4_run0_eq

private def box11104_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram4_run0 0 0 3 6 (38411486819982) false).map Grid.toRows)
private def box11104_1_gram4_left : Option (Grid 12) := box11104_1_gram4_leftRows.map Grid.ofRows
private theorem box11104_1_gram4_left_eq : splitChild? row11104Orientation.signs box11104_1_gram4_run0 0 0 3 6 (38411486819982) false = box11104_1_gram4_left := by decide +kernel

private def box11104_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram4_run0 0 0 3 6 (38411486819982) true).map Grid.toRows)
private def box11104_1_gram4_right : Option (Grid 12) := box11104_1_gram4_rightRows.map Grid.ofRows
private theorem box11104_1_gram4_right_eq : splitChild? row11104Orientation.signs box11104_1_gram4_run0 0 0 3 6 (38411486819982) true = box11104_1_gram4_right := by decide +kernel

private def box11104_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram4_left.bind (run row11104Orientation.signs 14 0x108551a4a15454636532321051a45463516321636532213032102163))).map Grid.toRows)
private def box11104_1_gram5_run0 : Option (Grid 12) := box11104_1_gram5_run0Rows.map Grid.ofRows
private theorem box11104_1_gram5_run0_eq : (box11104_1_gram4_left.bind (run row11104Orientation.signs 14 0x108551a4a15454636532321051a45463516321636532213032102163)) = box11104_1_gram5_run0 := by decide +kernel

private theorem box11104_1_gram5_run : box11104_1_gram4_left.bind (run row11104Orientation.signs 14 0x108551a4a15454636532321051a45463516321636532213032102163) = box11104_1_gram5_run0 :=
  box11104_1_gram5_run0_eq

def box11104_1_gram5 : Tree 12 := .close 14 0x108551a4a15454636532321051a45463516321636532213032102163
private theorem box11104_1_gram5_checked : box11104_1_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11104_1_gram5_run (by decide +kernel)

private def box11104_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram4_right.bind (run row11104Orientation.signs 32 0x54967263426321632130321095a77563216375612130321075ba51a4b58454632163653221303210216321303210216321303210516321632130321021637562653221303210726321636543))).map Grid.toRows)
private def box11104_1_gram6_run0 : Option (Grid 12) := box11104_1_gram6_run0Rows.map Grid.ofRows
private theorem box11104_1_gram6_run0_eq : (box11104_1_gram4_right.bind (run row11104Orientation.signs 32 0x54967263426321632130321095a77563216375612130321075ba51a4b58454632163653221303210216321303210216321303210516321632130321021637562653221303210726321636543)) = box11104_1_gram6_run0 := by decide +kernel

private def box11104_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram6_run0.bind (run row11104Orientation.signs 6 0x549672634263216321303210))).map Grid.toRows)
private def box11104_1_gram6_run32 : Option (Grid 12) := box11104_1_gram6_run32Rows.map Grid.ofRows
private theorem box11104_1_gram6_run32_eq : (box11104_1_gram6_run0.bind (run row11104Orientation.signs 6 0x549672634263216321303210)) = box11104_1_gram6_run32 := by decide +kernel

private theorem box11104_1_gram6_run : box11104_1_gram4_right.bind (run row11104Orientation.signs 38 0x54967263426321632130321095a77563216375612130321075ba51a4b58454632163653221303210216321303210216321303210516321632130321021637562653221303210726321636543) = box11104_1_gram6_run32 :=
  run_from_eq row11104Orientation.signs 32 6 0x54967263426321632130321095a77563216375612130321075ba51a4b58454632163653221303210216321303210216321303210516321632130321021637562653221303210726321636543 box11104_1_gram6_run0_eq (box11104_1_gram6_run32_eq)

private def box11104_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram6_run32 0 0 3 4 (35797240895847) false).map Grid.toRows)
private def box11104_1_gram6_left : Option (Grid 12) := box11104_1_gram6_leftRows.map Grid.ofRows
private theorem box11104_1_gram6_left_eq : splitChild? row11104Orientation.signs box11104_1_gram6_run32 0 0 3 4 (35797240895847) false = box11104_1_gram6_left := by decide +kernel

private def box11104_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram6_run32 0 0 3 4 (35797240895847) true).map Grid.toRows)
private def box11104_1_gram6_right : Option (Grid 12) := box11104_1_gram6_rightRows.map Grid.ofRows
private theorem box11104_1_gram6_right_eq : splitChild? row11104Orientation.signs box11104_1_gram6_run32 0 0 3 4 (35797240895847) true = box11104_1_gram6_right := by decide +kernel

private def box11104_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram6_left.bind (run row11104Orientation.signs 4 0x108551a454638143))).map Grid.toRows)
private def box11104_1_gram7_run0 : Option (Grid 12) := box11104_1_gram7_run0Rows.map Grid.ofRows
private theorem box11104_1_gram7_run0_eq : (box11104_1_gram6_left.bind (run row11104Orientation.signs 4 0x108551a454638143)) = box11104_1_gram7_run0 := by decide +kernel

private theorem box11104_1_gram7_run : box11104_1_gram6_left.bind (run row11104Orientation.signs 4 0x108551a454638143) = box11104_1_gram7_run0 :=
  box11104_1_gram7_run0_eq

def box11104_1_gram7 : Tree 12 := .close 4 0x108551a454638143
private theorem box11104_1_gram7_checked : box11104_1_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box11104_1_gram7_run (by decide +kernel)

private def box11104_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram6_right.bind (run row11104Orientation.signs 15 0xa731a375a17575a451a4a764a364756374635463a65365327432a3413210))).map Grid.toRows)
private def box11104_1_gram8_run0 : Option (Grid 12) := box11104_1_gram8_run0Rows.map Grid.ofRows
private theorem box11104_1_gram8_run0_eq : (box11104_1_gram6_right.bind (run row11104Orientation.signs 15 0xa731a375a17575a451a4a764a364756374635463a65365327432a3413210)) = box11104_1_gram8_run0 := by decide +kernel

private theorem box11104_1_gram8_run : box11104_1_gram6_right.bind (run row11104Orientation.signs 15 0xa731a375a17575a451a4a764a364756374635463a65365327432a3413210) = box11104_1_gram8_run0 :=
  box11104_1_gram8_run0_eq

def box11104_1_gram8 : Tree 12 := .close 15 0xa731a375a17575a451a4a764a364756374635463a65365327432a3413210
private theorem box11104_1_gram8_checked : box11104_1_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram8_run (by decide +kernel)

def box11104_1_gram6 : Tree 12 := .split 38 0x54967263426321632130321095a77563216375612130321075ba51a4b58454632163653221303210216321303210216321303210516321632130321021637562653221303210726321636543 3 4 (35797240895847) box11104_1_gram7 box11104_1_gram8
private theorem box11104_1_gram6_checked : box11104_1_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_1_gram6_run box11104_1_gram6_left_eq box11104_1_gram6_right_eq box11104_1_gram7_checked box11104_1_gram8_checked

def box11104_1_gram4 : Tree 12 := .split 4 0x3240214081434031 3 6 (38411486819982) box11104_1_gram5 box11104_1_gram6
private theorem box11104_1_gram4_checked : box11104_1_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_1_gram4_run box11104_1_gram4_left_eq box11104_1_gram4_right_eq box11104_1_gram5_checked box11104_1_gram6_checked

private def box11104_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram3_right.bind (run row11104Orientation.signs 16 0xa372a342a73272612130a36472a3a653a253a376a265a65365323240a3414031))).map Grid.toRows)
private def box11104_1_gram9_run0 : Option (Grid 12) := box11104_1_gram9_run0Rows.map Grid.ofRows
private theorem box11104_1_gram9_run0_eq : (box11104_1_gram3_right.bind (run row11104Orientation.signs 16 0xa372a342a73272612130a36472a3a653a253a376a265a65365323240a3414031)) = box11104_1_gram9_run0 := by decide +kernel

private theorem box11104_1_gram9_run : box11104_1_gram3_right.bind (run row11104Orientation.signs 16 0xa372a342a73272612130a36472a3a653a253a376a265a65365323240a3414031) = box11104_1_gram9_run0 :=
  box11104_1_gram9_run0_eq

def box11104_1_gram9 : Tree 12 := .close 16 0xa372a342a73272612130a36472a3a653a253a376a265a65365323240a3414031
private theorem box11104_1_gram9_checked : box11104_1_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram9_run (by decide +kernel)

def box11104_1_gram3 : Tree 12 := .split 0 0x0 3 4 (56913747562055) box11104_1_gram4 box11104_1_gram9
private theorem box11104_1_gram3_checked : box11104_1_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_1_gram3_run box11104_1_gram3_left_eq box11104_1_gram3_right_eq box11104_1_gram4_checked box11104_1_gram9_checked

private theorem box11104_1_gram10_run : box11104_1_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_1_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_1_gram2_right

private def box11104_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram2_right 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11104_1_gram10_left : Option (Grid 12) := box11104_1_gram10_leftRows.map Grid.ofRows
private theorem box11104_1_gram10_left_eq : splitChild? row11104Orientation.signs box11104_1_gram2_right 0 0 3 4 (56913747562055) false = box11104_1_gram10_left := by decide +kernel

private def box11104_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram2_right 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11104_1_gram10_right : Option (Grid 12) := box11104_1_gram10_rightRows.map Grid.ofRows
private theorem box11104_1_gram10_right_eq : splitChild? row11104Orientation.signs box11104_1_gram2_right 0 0 3 4 (56913747562055) true = box11104_1_gram10_right := by decide +kernel

private def box11104_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram10_left.bind (run row11104Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11104_1_gram11_run0 : Option (Grid 12) := box11104_1_gram11_run0Rows.map Grid.ofRows
private theorem box11104_1_gram11_run0_eq : (box11104_1_gram10_left.bind (run row11104Orientation.signs 2 0x32404031)) = box11104_1_gram11_run0 := by decide +kernel

private theorem box11104_1_gram11_run : box11104_1_gram10_left.bind (run row11104Orientation.signs 2 0x32404031) = box11104_1_gram11_run0 :=
  box11104_1_gram11_run0_eq

private def box11104_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram11_run0 0 0 3 6 (85872992000666) false).map Grid.toRows)
private def box11104_1_gram11_left : Option (Grid 12) := box11104_1_gram11_leftRows.map Grid.ofRows
private theorem box11104_1_gram11_left_eq : splitChild? row11104Orientation.signs box11104_1_gram11_run0 0 0 3 6 (85872992000666) false = box11104_1_gram11_left := by decide +kernel

private def box11104_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram11_run0 0 0 3 6 (85872992000666) true).map Grid.toRows)
private def box11104_1_gram11_right : Option (Grid 12) := box11104_1_gram11_rightRows.map Grid.ofRows
private theorem box11104_1_gram11_right_eq : splitChild? row11104Orientation.signs box11104_1_gram11_run0 0 0 3 6 (85872992000666) true = box11104_1_gram11_right := by decide +kernel

private def box11104_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram11_left.bind (run row11104Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11104_1_gram12_run0 : Option (Grid 12) := box11104_1_gram12_run0Rows.map Grid.ofRows
private theorem box11104_1_gram12_run0_eq : (box11104_1_gram11_left.bind (run row11104Orientation.signs 1 0x7263)) = box11104_1_gram12_run0 := by decide +kernel

private theorem box11104_1_gram12_run : box11104_1_gram11_left.bind (run row11104Orientation.signs 1 0x7263) = box11104_1_gram12_run0 :=
  box11104_1_gram12_run0_eq

private def box11104_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram12_run0 0 0 3 4 (35797240895847) false).map Grid.toRows)
private def box11104_1_gram12_left : Option (Grid 12) := box11104_1_gram12_leftRows.map Grid.ofRows
private theorem box11104_1_gram12_left_eq : splitChild? row11104Orientation.signs box11104_1_gram12_run0 0 0 3 4 (35797240895847) false = box11104_1_gram12_left := by decide +kernel

private def box11104_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram12_run0 0 0 3 4 (35797240895847) true).map Grid.toRows)
private def box11104_1_gram12_right : Option (Grid 12) := box11104_1_gram12_rightRows.map Grid.ofRows
private theorem box11104_1_gram12_right_eq : splitChild? row11104Orientation.signs box11104_1_gram12_run0 0 0 3 4 (35797240895847) true = box11104_1_gram12_right := by decide +kernel

private def box11104_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram12_left.bind (run row11104Orientation.signs 11 0x7432756151a472637562653232405483516365434031))).map Grid.toRows)
private def box11104_1_gram13_run0 : Option (Grid 12) := box11104_1_gram13_run0Rows.map Grid.ofRows
private theorem box11104_1_gram13_run0_eq : (box11104_1_gram12_left.bind (run row11104Orientation.signs 11 0x7432756151a472637562653232405483516365434031)) = box11104_1_gram13_run0 := by decide +kernel

private theorem box11104_1_gram13_run : box11104_1_gram12_left.bind (run row11104Orientation.signs 11 0x7432756151a472637562653232405483516365434031) = box11104_1_gram13_run0 :=
  box11104_1_gram13_run0_eq

private def box11104_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram13_run0 0 0 3 6 (74007615705495) false).map Grid.toRows)
private def box11104_1_gram13_left : Option (Grid 12) := box11104_1_gram13_leftRows.map Grid.ofRows
private theorem box11104_1_gram13_left_eq : splitChild? row11104Orientation.signs box11104_1_gram13_run0 0 0 3 6 (74007615705495) false = box11104_1_gram13_left := by decide +kernel

private def box11104_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram13_run0 0 0 3 6 (74007615705495) true).map Grid.toRows)
private def box11104_1_gram13_right : Option (Grid 12) := box11104_1_gram13_rightRows.map Grid.ofRows
private theorem box11104_1_gram13_right_eq : splitChild? row11104Orientation.signs box11104_1_gram13_run0 0 0 3 6 (74007615705495) true = box11104_1_gram13_right := by decide +kernel

private def box11104_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram13_left.bind (run row11104Orientation.signs 7 0x637575a4a7647563746354636532))).map Grid.toRows)
private def box11104_1_gram14_run0 : Option (Grid 12) := box11104_1_gram14_run0Rows.map Grid.ofRows
private theorem box11104_1_gram14_run0_eq : (box11104_1_gram13_left.bind (run row11104Orientation.signs 7 0x637575a4a7647563746354636532)) = box11104_1_gram14_run0 := by decide +kernel

private theorem box11104_1_gram14_run : box11104_1_gram13_left.bind (run row11104Orientation.signs 7 0x637575a4a7647563746354636532) = box11104_1_gram14_run0 :=
  box11104_1_gram14_run0_eq

def box11104_1_gram14 : Tree 12 := .close 7 0x637575a4a7647563746354636532
private theorem box11104_1_gram14_checked : box11104_1_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box11104_1_gram14_run (by decide +kernel)

private def box11104_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram13_right.bind (run row11104Orientation.signs 7 0x637575a4a7647563746354636532))).map Grid.toRows)
private def box11104_1_gram15_run0 : Option (Grid 12) := box11104_1_gram15_run0Rows.map Grid.ofRows
private theorem box11104_1_gram15_run0_eq : (box11104_1_gram13_right.bind (run row11104Orientation.signs 7 0x637575a4a7647563746354636532)) = box11104_1_gram15_run0 := by decide +kernel

private theorem box11104_1_gram15_run : box11104_1_gram13_right.bind (run row11104Orientation.signs 7 0x637575a4a7647563746354636532) = box11104_1_gram15_run0 :=
  box11104_1_gram15_run0_eq

def box11104_1_gram15 : Tree 12 := .close 7 0x637575a4a7647563746354636532
private theorem box11104_1_gram15_checked : box11104_1_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram15_run (by decide +kernel)

def box11104_1_gram13 : Tree 12 := .split 11 0x7432756151a472637562653232405483516365434031 3 6 (74007615705495) box11104_1_gram14 box11104_1_gram15
private theorem box11104_1_gram13_checked : box11104_1_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box11104_1_gram13_run box11104_1_gram13_left_eq box11104_1_gram13_right_eq box11104_1_gram14_checked box11104_1_gram15_checked

private def box11104_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram12_right.bind (run row11104Orientation.signs 10 0xa7647463a65365323240743070636043a3414031))).map Grid.toRows)
private def box11104_1_gram16_run0 : Option (Grid 12) := box11104_1_gram16_run0Rows.map Grid.ofRows
private theorem box11104_1_gram16_run0_eq : (box11104_1_gram12_right.bind (run row11104Orientation.signs 10 0xa7647463a65365323240743070636043a3414031)) = box11104_1_gram16_run0 := by decide +kernel

private theorem box11104_1_gram16_run : box11104_1_gram12_right.bind (run row11104Orientation.signs 10 0xa7647463a65365323240743070636043a3414031) = box11104_1_gram16_run0 :=
  box11104_1_gram16_run0_eq

def box11104_1_gram16 : Tree 12 := .close 10 0xa7647463a65365323240743070636043a3414031
private theorem box11104_1_gram16_checked : box11104_1_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram12_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram16_run (by decide +kernel)

def box11104_1_gram12 : Tree 12 := .split 1 0x7263 3 4 (35797240895847) box11104_1_gram13 box11104_1_gram16
private theorem box11104_1_gram12_checked : box11104_1_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box11104_1_gram12_run box11104_1_gram12_left_eq box11104_1_gram12_right_eq box11104_1_gram13_checked box11104_1_gram16_checked

private def box11104_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram11_right.bind (run row11104Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11104_1_gram17_run0 : Option (Grid 12) := box11104_1_gram17_run0Rows.map Grid.ofRows
private theorem box11104_1_gram17_run0_eq : (box11104_1_gram11_right.bind (run row11104Orientation.signs 1 0x7263)) = box11104_1_gram17_run0 := by decide +kernel

private theorem box11104_1_gram17_run : box11104_1_gram11_right.bind (run row11104Orientation.signs 1 0x7263) = box11104_1_gram17_run0 :=
  box11104_1_gram17_run0_eq

private def box11104_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram17_run0 0 0 3 4 (35797240895847) false).map Grid.toRows)
private def box11104_1_gram17_left : Option (Grid 12) := box11104_1_gram17_leftRows.map Grid.ofRows
private theorem box11104_1_gram17_left_eq : splitChild? row11104Orientation.signs box11104_1_gram17_run0 0 0 3 4 (35797240895847) false = box11104_1_gram17_left := by decide +kernel

private def box11104_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram17_run0 0 0 3 4 (35797240895847) true).map Grid.toRows)
private def box11104_1_gram17_right : Option (Grid 12) := box11104_1_gram17_rightRows.map Grid.ofRows
private theorem box11104_1_gram17_right_eq : splitChild? row11104Orientation.signs box11104_1_gram17_run0 0 0 3 4 (35797240895847) true = box11104_1_gram17_right := by decide +kernel

private def box11104_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram17_left.bind (run row11104Orientation.signs 22 0x32612130327672a5637575a4a25454a37563a2437562653254323240a376a6745483746365437432a3414031))).map Grid.toRows)
private def box11104_1_gram18_run0 : Option (Grid 12) := box11104_1_gram18_run0Rows.map Grid.ofRows
private theorem box11104_1_gram18_run0_eq : (box11104_1_gram17_left.bind (run row11104Orientation.signs 22 0x32612130327672a5637575a4a25454a37563a2437562653254323240a376a6745483746365437432a3414031)) = box11104_1_gram18_run0 := by decide +kernel

private theorem box11104_1_gram18_run : box11104_1_gram17_left.bind (run row11104Orientation.signs 22 0x32612130327672a5637575a4a25454a37563a2437562653254323240a376a6745483746365437432a3414031) = box11104_1_gram18_run0 :=
  box11104_1_gram18_run0_eq

def box11104_1_gram18 : Tree 12 := .close 22 0x32612130327672a5637575a4a25454a37563a2437562653254323240a376a6745483746365437432a3414031
private theorem box11104_1_gram18_checked : box11104_1_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box11104_1_gram18_run (by decide +kernel)

private def box11104_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram17_right.bind (run row11104Orientation.signs 7 0xa2737263a253a2433240a3414031))).map Grid.toRows)
private def box11104_1_gram19_run0 : Option (Grid 12) := box11104_1_gram19_run0Rows.map Grid.ofRows
private theorem box11104_1_gram19_run0_eq : (box11104_1_gram17_right.bind (run row11104Orientation.signs 7 0xa2737263a253a2433240a3414031)) = box11104_1_gram19_run0 := by decide +kernel

private theorem box11104_1_gram19_run : box11104_1_gram17_right.bind (run row11104Orientation.signs 7 0xa2737263a253a2433240a3414031) = box11104_1_gram19_run0 :=
  box11104_1_gram19_run0_eq

def box11104_1_gram19 : Tree 12 := .close 7 0xa2737263a253a2433240a3414031
private theorem box11104_1_gram19_checked : box11104_1_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram19_run (by decide +kernel)

def box11104_1_gram17 : Tree 12 := .split 1 0x7263 3 4 (35797240895847) box11104_1_gram18 box11104_1_gram19
private theorem box11104_1_gram17_checked : box11104_1_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box11104_1_gram17_run box11104_1_gram17_left_eq box11104_1_gram17_right_eq box11104_1_gram18_checked box11104_1_gram19_checked

def box11104_1_gram11 : Tree 12 := .split 2 0x32404031 3 6 (85872992000666) box11104_1_gram12 box11104_1_gram17
private theorem box11104_1_gram11_checked : box11104_1_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box11104_1_gram11_run box11104_1_gram11_left_eq box11104_1_gram11_right_eq box11104_1_gram12_checked box11104_1_gram17_checked

private def box11104_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram10_right.bind (run row11104Orientation.signs 9 0x6432324042a5a273726354323240a3414031))).map Grid.toRows)
private def box11104_1_gram20_run0 : Option (Grid 12) := box11104_1_gram20_run0Rows.map Grid.ofRows
private theorem box11104_1_gram20_run0_eq : (box11104_1_gram10_right.bind (run row11104Orientation.signs 9 0x6432324042a5a273726354323240a3414031)) = box11104_1_gram20_run0 := by decide +kernel

private theorem box11104_1_gram20_run : box11104_1_gram10_right.bind (run row11104Orientation.signs 9 0x6432324042a5a273726354323240a3414031) = box11104_1_gram20_run0 :=
  box11104_1_gram20_run0_eq

def box11104_1_gram20 : Tree 12 := .close 9 0x6432324042a5a273726354323240a3414031
private theorem box11104_1_gram20_checked : box11104_1_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram20_run (by decide +kernel)

def box11104_1_gram10 : Tree 12 := .split 0 0x0 3 4 (56913747562055) box11104_1_gram11 box11104_1_gram20
private theorem box11104_1_gram10_checked : box11104_1_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_1_gram10_run box11104_1_gram10_left_eq box11104_1_gram10_right_eq box11104_1_gram11_checked box11104_1_gram20_checked

def box11104_1_gram2 : Tree 12 := .split 0 0x0 3 6 (62142239410324) box11104_1_gram3 box11104_1_gram10
private theorem box11104_1_gram2_checked : box11104_1_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_1_gram2_run box11104_1_gram2_left_eq box11104_1_gram2_right_eq box11104_1_gram3_checked box11104_1_gram10_checked

private def box11104_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram1_right.bind (run row11104Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11104_1_gram21_run0 : Option (Grid 12) := box11104_1_gram21_run0Rows.map Grid.ofRows
private theorem box11104_1_gram21_run0_eq : (box11104_1_gram1_right.bind (run row11104Orientation.signs 1 0x3041)) = box11104_1_gram21_run0 := by decide +kernel

private theorem box11104_1_gram21_run : box11104_1_gram1_right.bind (run row11104Orientation.signs 1 0x3041) = box11104_1_gram21_run0 :=
  box11104_1_gram21_run0_eq

def box11104_1_gram21 : Tree 12 := .close 1 0x3041
private theorem box11104_1_gram21_checked : box11104_1_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram21_run (by decide +kernel)

def box11104_1_gram1 : Tree 12 := .split 0 0x0 3 4 (99146760894470) box11104_1_gram2 box11104_1_gram21
private theorem box11104_1_gram1_checked : box11104_1_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_1_gram1_run box11104_1_gram1_left_eq box11104_1_gram1_right_eq box11104_1_gram2_checked box11104_1_gram21_checked

private theorem box11104_1_gram22_run : box11104_1_gram0_right.bind (run row11104Orientation.signs 0 0x0) = box11104_1_gram0_right :=
  run_from_zero row11104Orientation.signs 0 box11104_1_gram0_right

private def box11104_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram0_right 0 0 3 4 (73321252201997) false).map Grid.toRows)
private def box11104_1_gram22_left : Option (Grid 12) := box11104_1_gram22_leftRows.map Grid.ofRows
private theorem box11104_1_gram22_left_eq : splitChild? row11104Orientation.signs box11104_1_gram0_right 0 0 3 4 (73321252201997) false = box11104_1_gram22_left := by decide +kernel

private def box11104_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram0_right 0 0 3 4 (73321252201997) true).map Grid.toRows)
private def box11104_1_gram22_right : Option (Grid 12) := box11104_1_gram22_rightRows.map Grid.ofRows
private theorem box11104_1_gram22_right_eq : splitChild? row11104Orientation.signs box11104_1_gram0_right 0 0 3 4 (73321252201997) true = box11104_1_gram22_right := by decide +kernel

private theorem box11104_1_gram23_run : box11104_1_gram22_left.bind (run row11104Orientation.signs 0 0x0) = box11104_1_gram22_left :=
  run_from_zero row11104Orientation.signs 0 box11104_1_gram22_left

private def box11104_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram22_left 0 0 3 6 (144888829183748) false).map Grid.toRows)
private def box11104_1_gram23_left : Option (Grid 12) := box11104_1_gram23_leftRows.map Grid.ofRows
private theorem box11104_1_gram23_left_eq : splitChild? row11104Orientation.signs box11104_1_gram22_left 0 0 3 6 (144888829183748) false = box11104_1_gram23_left := by decide +kernel

private def box11104_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram22_left 0 0 3 6 (144888829183748) true).map Grid.toRows)
private def box11104_1_gram23_right : Option (Grid 12) := box11104_1_gram23_rightRows.map Grid.ofRows
private theorem box11104_1_gram23_right_eq : splitChild? row11104Orientation.signs box11104_1_gram22_left 0 0 3 6 (144888829183748) true = box11104_1_gram23_right := by decide +kernel

private theorem box11104_1_gram24_run : box11104_1_gram23_left.bind (run row11104Orientation.signs 0 0x0) = box11104_1_gram23_left :=
  run_from_zero row11104Orientation.signs 0 box11104_1_gram23_left

private def box11104_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram23_left 0 0 3 4 (44000993215818) false).map Grid.toRows)
private def box11104_1_gram24_left : Option (Grid 12) := box11104_1_gram24_leftRows.map Grid.ofRows
private theorem box11104_1_gram24_left_eq : splitChild? row11104Orientation.signs box11104_1_gram23_left 0 0 3 4 (44000993215818) false = box11104_1_gram24_left := by decide +kernel

private def box11104_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram23_left 0 0 3 4 (44000993215818) true).map Grid.toRows)
private def box11104_1_gram24_right : Option (Grid 12) := box11104_1_gram24_rightRows.map Grid.ofRows
private theorem box11104_1_gram24_right_eq : splitChild? row11104Orientation.signs box11104_1_gram23_left 0 0 3 4 (44000993215818) true = box11104_1_gram24_right := by decide +kernel

private def box11104_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram24_left.bind (run row11104Orientation.signs 9 0x743272633240b398936432646543a3414031))).map Grid.toRows)
private def box11104_1_gram25_run0 : Option (Grid 12) := box11104_1_gram25_run0Rows.map Grid.ofRows
private theorem box11104_1_gram25_run0_eq : (box11104_1_gram24_left.bind (run row11104Orientation.signs 9 0x743272633240b398936432646543a3414031)) = box11104_1_gram25_run0 := by decide +kernel

private theorem box11104_1_gram25_run : box11104_1_gram24_left.bind (run row11104Orientation.signs 9 0x743272633240b398936432646543a3414031) = box11104_1_gram25_run0 :=
  box11104_1_gram25_run0_eq

private def box11104_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram25_run0 0 0 3 6 (127246286887378) false).map Grid.toRows)
private def box11104_1_gram25_left : Option (Grid 12) := box11104_1_gram25_leftRows.map Grid.ofRows
private theorem box11104_1_gram25_left_eq : splitChild? row11104Orientation.signs box11104_1_gram25_run0 0 0 3 6 (127246286887378) false = box11104_1_gram25_left := by decide +kernel

private def box11104_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_1_gram25_run0 0 0 3 6 (127246286887378) true).map Grid.toRows)
private def box11104_1_gram25_right : Option (Grid 12) := box11104_1_gram25_rightRows.map Grid.ofRows
private theorem box11104_1_gram25_right_eq : splitChild? row11104Orientation.signs box11104_1_gram25_run0 0 0 3 6 (127246286887378) true = box11104_1_gram25_right := by decide +kernel

private def box11104_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram25_left.bind (run row11104Orientation.signs 32 0x32b7b386b376b2763276b6a5b2a572a5a25454a3b573657375637263a643a2436532b6a9b5a8a376327672a575a4a25454a3a763a843a643a243a397a376a674b67375637463546375626532))).map Grid.toRows)
private def box11104_1_gram26_run0 : Option (Grid 12) := box11104_1_gram26_run0Rows.map Grid.ofRows
private theorem box11104_1_gram26_run0_eq : (box11104_1_gram25_left.bind (run row11104Orientation.signs 32 0x32b7b386b376b2763276b6a5b2a572a5a25454a3b573657375637263a643a2436532b6a9b5a8a376327672a575a4a25454a3a763a843a643a243a397a376a674b67375637463546375626532)) = box11104_1_gram26_run0 := by decide +kernel

private def box11104_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram26_run0.bind (run row11104Orientation.signs 6 0x32b7b386b376b2763276b6a5))).map Grid.toRows)
private def box11104_1_gram26_run32 : Option (Grid 12) := box11104_1_gram26_run32Rows.map Grid.ofRows
private theorem box11104_1_gram26_run32_eq : (box11104_1_gram26_run0.bind (run row11104Orientation.signs 6 0x32b7b386b376b2763276b6a5)) = box11104_1_gram26_run32 := by decide +kernel

private theorem box11104_1_gram26_run : box11104_1_gram25_left.bind (run row11104Orientation.signs 38 0x32b7b386b376b2763276b6a5b2a572a5a25454a3b573657375637263a643a2436532b6a9b5a8a376327672a575a4a25454a3a763a843a643a243a397a376a674b67375637463546375626532) = box11104_1_gram26_run32 :=
  run_from_eq row11104Orientation.signs 32 6 0x32b7b386b376b2763276b6a5b2a572a5a25454a3b573657375637263a643a2436532b6a9b5a8a376327672a575a4a25454a3a763a843a643a243a397a376a674b67375637463546375626532 box11104_1_gram26_run0_eq (box11104_1_gram26_run32_eq)

def box11104_1_gram26 : Tree 12 := .close 38 0x32b7b386b376b2763276b6a5b2a572a5a25454a3b573657375637263a643a2436532b6a9b5a8a376327672a575a4a25454a3a763a843a643a243a397a376a674b67375637463546375626532
private theorem box11104_1_gram26_checked : box11104_1_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box11104_1_gram26_run (by decide +kernel)

private def box11104_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram25_right.bind (run row11104Orientation.signs 9 0xb376b365b673b6536532b398b39793643264))).map Grid.toRows)
private def box11104_1_gram27_run0 : Option (Grid 12) := box11104_1_gram27_run0Rows.map Grid.ofRows
private theorem box11104_1_gram27_run0_eq : (box11104_1_gram25_right.bind (run row11104Orientation.signs 9 0xb376b365b673b6536532b398b39793643264)) = box11104_1_gram27_run0 := by decide +kernel

private theorem box11104_1_gram27_run : box11104_1_gram25_right.bind (run row11104Orientation.signs 9 0xb376b365b673b6536532b398b39793643264) = box11104_1_gram27_run0 :=
  box11104_1_gram27_run0_eq

def box11104_1_gram27 : Tree 12 := .close 9 0xb376b365b673b6536532b398b39793643264
private theorem box11104_1_gram27_checked : box11104_1_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram27_run (by decide +kernel)

def box11104_1_gram25 : Tree 12 := .split 9 0x743272633240b398936432646543a3414031 3 6 (127246286887378) box11104_1_gram26 box11104_1_gram27
private theorem box11104_1_gram25_checked : box11104_1_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box11104_1_gram25_run box11104_1_gram25_left_eq box11104_1_gram25_right_eq box11104_1_gram26_checked box11104_1_gram27_checked

private def box11104_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram24_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_1_gram28_run0 : Option (Grid 12) := box11104_1_gram28_run0Rows.map Grid.ofRows
private theorem box11104_1_gram28_run0_eq : (box11104_1_gram24_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_1_gram28_run0 := by decide +kernel

private theorem box11104_1_gram28_run : box11104_1_gram24_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_1_gram28_run0 :=
  box11104_1_gram28_run0_eq

def box11104_1_gram28 : Tree 12 := .close 3 0x432032644031
private theorem box11104_1_gram28_checked : box11104_1_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram28_run (by decide +kernel)

def box11104_1_gram24 : Tree 12 := .split 0 0x0 3 4 (44000993215818) box11104_1_gram25 box11104_1_gram28
private theorem box11104_1_gram24_checked : box11104_1_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box11104_1_gram24_run box11104_1_gram24_left_eq box11104_1_gram24_right_eq box11104_1_gram25_checked box11104_1_gram28_checked

private def box11104_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram23_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364))).map Grid.toRows)
private def box11104_1_gram29_run0 : Option (Grid 12) := box11104_1_gram29_run0Rows.map Grid.ofRows
private theorem box11104_1_gram29_run0_eq : (box11104_1_gram23_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364)) = box11104_1_gram29_run0 := by decide +kernel

private theorem box11104_1_gram29_run : box11104_1_gram23_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364) = box11104_1_gram29_run0 :=
  box11104_1_gram29_run0_eq

def box11104_1_gram29 : Tree 12 := .close 4 0x946393b8b3979364
private theorem box11104_1_gram29_checked : box11104_1_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram29_run (by decide +kernel)

def box11104_1_gram23 : Tree 12 := .split 0 0x0 3 6 (144888829183748) box11104_1_gram24 box11104_1_gram29
private theorem box11104_1_gram23_checked : box11104_1_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box11104_1_gram23_run box11104_1_gram23_left_eq box11104_1_gram23_right_eq box11104_1_gram24_checked box11104_1_gram29_checked

private def box11104_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_1_gram22_right.bind (run row11104Orientation.signs 2 0x94639341))).map Grid.toRows)
private def box11104_1_gram30_run0 : Option (Grid 12) := box11104_1_gram30_run0Rows.map Grid.ofRows
private theorem box11104_1_gram30_run0_eq : (box11104_1_gram22_right.bind (run row11104Orientation.signs 2 0x94639341)) = box11104_1_gram30_run0 := by decide +kernel

private theorem box11104_1_gram30_run : box11104_1_gram22_right.bind (run row11104Orientation.signs 2 0x94639341) = box11104_1_gram30_run0 :=
  box11104_1_gram30_run0_eq

def box11104_1_gram30 : Tree 12 := .close 2 0x94639341
private theorem box11104_1_gram30_checked : box11104_1_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box11104_1_gram30_run (by decide +kernel)

def box11104_1_gram22 : Tree 12 := .split 0 0x0 3 4 (73321252201997) box11104_1_gram23 box11104_1_gram30
private theorem box11104_1_gram22_checked : box11104_1_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_1_gram22_run box11104_1_gram22_left_eq box11104_1_gram22_right_eq box11104_1_gram23_checked box11104_1_gram30_checked

def box11104_1_gram0 : Tree 12 := .split 4 0x321091a7a197a7b9 3 6 (109603744591009) box11104_1_gram1 box11104_1_gram22
private theorem box11104_1_gram0_checked : box11104_1_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_1_start = true :=
  Tree.checkToFrom_split_eq box11104_1_gram0_run box11104_1_gram0_left_eq box11104_1_gram0_right_eq box11104_1_gram1_checked box11104_1_gram22_checked

def box11104_1 : CoherenceTree 12 := .box box11104_1_gram0

theorem box11104_1_checked : box11104_1.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11104_1_gram0)
    box11104_1_start_eq box11104_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
