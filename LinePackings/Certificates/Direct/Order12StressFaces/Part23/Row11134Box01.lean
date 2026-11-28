module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11134_1_start : Option (Grid 12) := box11134_1_startRows.map Grid.ofRows
private theorem box11134_1_start_eq : (some (angleStart row11134Pattern row11134Cuts (204157319045446, 204526754952379))) = box11134_1_start := by decide +kernel

private def box11134_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_1_start.bind (run row11134Orientation.signs 6 0xb398321093b8b398214093b8))).map Grid.toRows)
private def box11134_1_gram0_run0 : Option (Grid 12) := box11134_1_gram0_run0Rows.map Grid.ofRows
private theorem box11134_1_gram0_run0_eq : (box11134_1_start.bind (run row11134Orientation.signs 6 0xb398321093b8b398214093b8)) = box11134_1_gram0_run0 := by decide +kernel

private theorem box11134_1_gram0_run : box11134_1_start.bind (run row11134Orientation.signs 6 0xb398321093b8b398214093b8) = box11134_1_gram0_run0 :=
  box11134_1_gram0_run0_eq

private def box11134_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_1_gram0_run0 0 0 3 6 (109603744591009) false).map Grid.toRows)
private def box11134_1_gram0_left : Option (Grid 12) := box11134_1_gram0_leftRows.map Grid.ofRows
private theorem box11134_1_gram0_left_eq : splitChild? row11134Orientation.signs box11134_1_gram0_run0 0 0 3 6 (109603744591009) false = box11134_1_gram0_left := by decide +kernel

private def box11134_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_1_gram0_run0 0 0 3 6 (109603744591009) true).map Grid.toRows)
private def box11134_1_gram0_right : Option (Grid 12) := box11134_1_gram0_rightRows.map Grid.ofRows
private theorem box11134_1_gram0_right_eq : splitChild? row11134Orientation.signs box11134_1_gram0_run0 0 0 3 6 (109603744591009) true = box11134_1_gram0_right := by decide +kernel

private theorem box11134_1_gram1_run : box11134_1_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_1_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_1_gram0_left

private def box11134_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_1_gram0_left 0 0 3 4 (99146760894470) false).map Grid.toRows)
private def box11134_1_gram1_left : Option (Grid 12) := box11134_1_gram1_leftRows.map Grid.ofRows
private theorem box11134_1_gram1_left_eq : splitChild? row11134Orientation.signs box11134_1_gram0_left 0 0 3 4 (99146760894470) false = box11134_1_gram1_left := by decide +kernel

private def box11134_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_1_gram0_left 0 0 3 4 (99146760894470) true).map Grid.toRows)
private def box11134_1_gram1_right : Option (Grid 12) := box11134_1_gram1_rightRows.map Grid.ofRows
private theorem box11134_1_gram1_right_eq : splitChild? row11134Orientation.signs box11134_1_gram0_left 0 0 3 4 (99146760894470) true = box11134_1_gram1_right := by decide +kernel

private def box11134_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_1_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11134_1_gram2_run0 : Option (Grid 12) := box11134_1_gram2_run0Rows.map Grid.ofRows
private theorem box11134_1_gram2_run0_eq : (box11134_1_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031)) = box11134_1_gram2_run0 := by decide +kernel

private theorem box11134_1_gram2_run : box11134_1_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031) = box11134_1_gram2_run0 :=
  box11134_1_gram2_run0_eq

private def box11134_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_1_gram2_run0 0 0 3 6 (62142239410324) false).map Grid.toRows)
private def box11134_1_gram2_left : Option (Grid 12) := box11134_1_gram2_leftRows.map Grid.ofRows
private theorem box11134_1_gram2_left_eq : splitChild? row11134Orientation.signs box11134_1_gram2_run0 0 0 3 6 (62142239410324) false = box11134_1_gram2_left := by decide +kernel

private def box11134_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_1_gram2_run0 0 0 3 6 (62142239410324) true).map Grid.toRows)
private def box11134_1_gram2_right : Option (Grid 12) := box11134_1_gram2_rightRows.map Grid.ofRows
private theorem box11134_1_gram2_right_eq : splitChild? row11134Orientation.signs box11134_1_gram2_run0 0 0 3 6 (62142239410324) true = box11134_1_gram2_right := by decide +kernel

private def box11134_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_1_gram2_left.bind (run row11134Orientation.signs 9 0x63b993b8b643b3423260b398936460326031))).map Grid.toRows)
private def box11134_1_gram3_run0 : Option (Grid 12) := box11134_1_gram3_run0Rows.map Grid.ofRows
private theorem box11134_1_gram3_run0_eq : (box11134_1_gram2_left.bind (run row11134Orientation.signs 9 0x63b993b8b643b3423260b398936460326031)) = box11134_1_gram3_run0 := by decide +kernel

private theorem box11134_1_gram3_run : box11134_1_gram2_left.bind (run row11134Orientation.signs 9 0x63b993b8b643b3423260b398936460326031) = box11134_1_gram3_run0 :=
  box11134_1_gram3_run0_eq

def box11134_1_gram3 : Tree 12 := .close 9 0x63b993b8b643b3423260b398936460326031
private theorem box11134_1_gram3_checked : box11134_1_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box11134_1_gram3_run (by decide +kernel)

private theorem box11134_1_gram4_run : box11134_1_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_1_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_1_gram2_right

private def box11134_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_1_gram2_right 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11134_1_gram4_left : Option (Grid 12) := box11134_1_gram4_leftRows.map Grid.ofRows
private theorem box11134_1_gram4_left_eq : splitChild? row11134Orientation.signs box11134_1_gram2_right 0 0 3 4 (56913747562055) false = box11134_1_gram4_left := by decide +kernel

private def box11134_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_1_gram2_right 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11134_1_gram4_right : Option (Grid 12) := box11134_1_gram4_rightRows.map Grid.ofRows
private theorem box11134_1_gram4_right_eq : splitChild? row11134Orientation.signs box11134_1_gram2_right 0 0 3 4 (56913747562055) true = box11134_1_gram4_right := by decide +kernel

private def box11134_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_1_gram4_left.bind (run row11134Orientation.signs 5 0x946393b8b3989364b342))).map Grid.toRows)
private def box11134_1_gram5_run0 : Option (Grid 12) := box11134_1_gram5_run0Rows.map Grid.ofRows
private theorem box11134_1_gram5_run0_eq : (box11134_1_gram4_left.bind (run row11134Orientation.signs 5 0x946393b8b3989364b342)) = box11134_1_gram5_run0 := by decide +kernel

private theorem box11134_1_gram5_run : box11134_1_gram4_left.bind (run row11134Orientation.signs 5 0x946393b8b3989364b342) = box11134_1_gram5_run0 :=
  box11134_1_gram5_run0_eq

def box11134_1_gram5 : Tree 12 := .close 5 0x946393b8b3989364b342
private theorem box11134_1_gram5_checked : box11134_1_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box11134_1_gram5_run (by decide +kernel)

private def box11134_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_1_gram4_right.bind (run row11134Orientation.signs 14 0x64323241428082402130842082b992644263b2439243b34232404031))).map Grid.toRows)
private def box11134_1_gram6_run0 : Option (Grid 12) := box11134_1_gram6_run0Rows.map Grid.ofRows
private theorem box11134_1_gram6_run0_eq : (box11134_1_gram4_right.bind (run row11134Orientation.signs 14 0x64323241428082402130842082b992644263b2439243b34232404031)) = box11134_1_gram6_run0 := by decide +kernel

private theorem box11134_1_gram6_run : box11134_1_gram4_right.bind (run row11134Orientation.signs 14 0x64323241428082402130842082b992644263b2439243b34232404031) = box11134_1_gram6_run0 :=
  box11134_1_gram6_run0_eq

def box11134_1_gram6 : Tree 12 := .close 14 0x64323241428082402130842082b992644263b2439243b34232404031
private theorem box11134_1_gram6_checked : box11134_1_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box11134_1_gram6_run (by decide +kernel)

def box11134_1_gram4 : Tree 12 := .split 0 0x0 3 4 (56913747562055) box11134_1_gram5 box11134_1_gram6
private theorem box11134_1_gram4_checked : box11134_1_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_1_gram4_run box11134_1_gram4_left_eq box11134_1_gram4_right_eq box11134_1_gram5_checked box11134_1_gram6_checked

def box11134_1_gram2 : Tree 12 := .split 3 0x321021404031 3 6 (62142239410324) box11134_1_gram3 box11134_1_gram4
private theorem box11134_1_gram2_checked : box11134_1_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_1_gram2_run box11134_1_gram2_left_eq box11134_1_gram2_right_eq box11134_1_gram3_checked box11134_1_gram4_checked

private def box11134_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_1_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_1_gram7_run0 : Option (Grid 12) := box11134_1_gram7_run0Rows.map Grid.ofRows
private theorem box11134_1_gram7_run0_eq : (box11134_1_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_1_gram7_run0 := by decide +kernel

private theorem box11134_1_gram7_run : box11134_1_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_1_gram7_run0 :=
  box11134_1_gram7_run0_eq

def box11134_1_gram7 : Tree 12 := .close 1 0x3041
private theorem box11134_1_gram7_checked : box11134_1_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_1_gram7_run (by decide +kernel)

def box11134_1_gram1 : Tree 12 := .split 0 0x0 3 4 (99146760894470) box11134_1_gram2 box11134_1_gram7
private theorem box11134_1_gram1_checked : box11134_1_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_1_gram1_run box11134_1_gram1_left_eq box11134_1_gram1_right_eq box11134_1_gram2_checked box11134_1_gram7_checked

private theorem box11134_1_gram8_run : box11134_1_gram0_right.bind (run row11134Orientation.signs 0 0x0) = box11134_1_gram0_right :=
  run_from_zero row11134Orientation.signs 0 box11134_1_gram0_right

private def box11134_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_1_gram0_right 0 0 3 4 (73321252201997) false).map Grid.toRows)
private def box11134_1_gram8_left : Option (Grid 12) := box11134_1_gram8_leftRows.map Grid.ofRows
private theorem box11134_1_gram8_left_eq : splitChild? row11134Orientation.signs box11134_1_gram0_right 0 0 3 4 (73321252201997) false = box11134_1_gram8_left := by decide +kernel

private def box11134_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_1_gram0_right 0 0 3 4 (73321252201997) true).map Grid.toRows)
private def box11134_1_gram8_right : Option (Grid 12) := box11134_1_gram8_rightRows.map Grid.ofRows
private theorem box11134_1_gram8_right_eq : splitChild? row11134Orientation.signs box11134_1_gram0_right 0 0 3 4 (73321252201997) true = box11134_1_gram8_right := by decide +kernel

private def box11134_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_1_gram8_left.bind (run row11134Orientation.signs 25 0xb2a5ba43b243a243b342432121303210b398a39732b4213093b8b39832b4b34293b8b398b24393b8b398b342324093b84031))).map Grid.toRows)
private def box11134_1_gram9_run0 : Option (Grid 12) := box11134_1_gram9_run0Rows.map Grid.ofRows
private theorem box11134_1_gram9_run0_eq : (box11134_1_gram8_left.bind (run row11134Orientation.signs 25 0xb2a5ba43b243a243b342432121303210b398a39732b4213093b8b39832b4b34293b8b398b24393b8b398b342324093b84031)) = box11134_1_gram9_run0 := by decide +kernel

private theorem box11134_1_gram9_run : box11134_1_gram8_left.bind (run row11134Orientation.signs 25 0xb2a5ba43b243a243b342432121303210b398a39732b4213093b8b39832b4b34293b8b398b24393b8b398b342324093b84031) = box11134_1_gram9_run0 :=
  box11134_1_gram9_run0_eq

def box11134_1_gram9 : Tree 12 := .close 25 0xb2a5ba43b243a243b342432121303210b398a39732b4213093b8b39832b4b34293b8b398b24393b8b398b342324093b84031
private theorem box11134_1_gram9_checked : box11134_1_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box11134_1_gram9_run (by decide +kernel)

private def box11134_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_1_gram8_right.bind (run row11134Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11134_1_gram10_run0 : Option (Grid 12) := box11134_1_gram10_run0Rows.map Grid.ofRows
private theorem box11134_1_gram10_run0_eq : (box11134_1_gram8_right.bind (run row11134Orientation.signs 3 0x432032644031)) = box11134_1_gram10_run0 := by decide +kernel

private theorem box11134_1_gram10_run : box11134_1_gram8_right.bind (run row11134Orientation.signs 3 0x432032644031) = box11134_1_gram10_run0 :=
  box11134_1_gram10_run0_eq

def box11134_1_gram10 : Tree 12 := .close 3 0x432032644031
private theorem box11134_1_gram10_checked : box11134_1_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box11134_1_gram10_run (by decide +kernel)

def box11134_1_gram8 : Tree 12 := .split 0 0x0 3 4 (73321252201997) box11134_1_gram9 box11134_1_gram10
private theorem box11134_1_gram8_checked : box11134_1_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_1_gram8_run box11134_1_gram8_left_eq box11134_1_gram8_right_eq box11134_1_gram9_checked box11134_1_gram10_checked

def box11134_1_gram0 : Tree 12 := .split 6 0xb398321093b8b398214093b8 3 6 (109603744591009) box11134_1_gram1 box11134_1_gram8
private theorem box11134_1_gram0_checked : box11134_1_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_1_start = true :=
  Tree.checkToFrom_split_eq box11134_1_gram0_run box11134_1_gram0_left_eq box11134_1_gram0_right_eq box11134_1_gram1_checked box11134_1_gram8_checked

def box11134_1 : CoherenceTree 12 := .box box11134_1_gram0

theorem box11134_1_checked : box11134_1.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11134_1_gram0)
    box11134_1_start_eq box11134_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
