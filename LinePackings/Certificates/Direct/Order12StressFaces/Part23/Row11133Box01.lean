module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11133_1_start : Option (Grid 12) := box11133_1_startRows.map Grid.ofRows
private theorem box11133_1_start_eq : (some (angleStart row11133Pattern row11133Cuts (204157319045446, 204526754952379))) = box11133_1_start := by decide +kernel

private def box11133_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_start.bind (run row11133Orientation.signs 9 0xb2a5a2b5b2a5a2b5b2a53210a2b5b2a52140))).map Grid.toRows)
private def box11133_1_gram0_run0 : Option (Grid 12) := box11133_1_gram0_run0Rows.map Grid.ofRows
private theorem box11133_1_gram0_run0_eq : (box11133_1_start.bind (run row11133Orientation.signs 9 0xb2a5a2b5b2a5a2b5b2a53210a2b5b2a52140)) = box11133_1_gram0_run0 := by decide +kernel

private theorem box11133_1_gram0_run : box11133_1_start.bind (run row11133Orientation.signs 9 0xb2a5a2b5b2a5a2b5b2a53210a2b5b2a52140) = box11133_1_gram0_run0 :=
  box11133_1_gram0_run0_eq

private def box11133_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram0_run0 0 0 3 6 (109603744591009) false).map Grid.toRows)
private def box11133_1_gram0_left : Option (Grid 12) := box11133_1_gram0_leftRows.map Grid.ofRows
private theorem box11133_1_gram0_left_eq : splitChild? row11133Orientation.signs box11133_1_gram0_run0 0 0 3 6 (109603744591009) false = box11133_1_gram0_left := by decide +kernel

private def box11133_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram0_run0 0 0 3 6 (109603744591009) true).map Grid.toRows)
private def box11133_1_gram0_right : Option (Grid 12) := box11133_1_gram0_rightRows.map Grid.ofRows
private theorem box11133_1_gram0_right_eq : splitChild? row11133Orientation.signs box11133_1_gram0_run0 0 0 3 6 (109603744591009) true = box11133_1_gram0_right := by decide +kernel

private theorem box11133_1_gram1_run : box11133_1_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_1_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_1_gram0_left

private def box11133_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram0_left 0 0 3 4 (99146760894470) false).map Grid.toRows)
private def box11133_1_gram1_left : Option (Grid 12) := box11133_1_gram1_leftRows.map Grid.ofRows
private theorem box11133_1_gram1_left_eq : splitChild? row11133Orientation.signs box11133_1_gram0_left 0 0 3 4 (99146760894470) false = box11133_1_gram1_left := by decide +kernel

private def box11133_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram0_left 0 0 3 4 (99146760894470) true).map Grid.toRows)
private def box11133_1_gram1_right : Option (Grid 12) := box11133_1_gram1_rightRows.map Grid.ofRows
private theorem box11133_1_gram1_right_eq : splitChild? row11133Orientation.signs box11133_1_gram0_left 0 0 3 4 (99146760894470) true = box11133_1_gram1_right := by decide +kernel

private theorem box11133_1_gram2_run : box11133_1_gram1_left.bind (run row11133Orientation.signs 0 0x0) = box11133_1_gram1_left :=
  run_from_zero row11133Orientation.signs 0 box11133_1_gram1_left

private def box11133_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram1_left 0 0 3 6 (62142239410324) false).map Grid.toRows)
private def box11133_1_gram2_left : Option (Grid 12) := box11133_1_gram2_leftRows.map Grid.ofRows
private theorem box11133_1_gram2_left_eq : splitChild? row11133Orientation.signs box11133_1_gram1_left 0 0 3 6 (62142239410324) false = box11133_1_gram2_left := by decide +kernel

private def box11133_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram1_left 0 0 3 6 (62142239410324) true).map Grid.toRows)
private def box11133_1_gram2_right : Option (Grid 12) := box11133_1_gram2_rightRows.map Grid.ofRows
private theorem box11133_1_gram2_right_eq : splitChild? row11133Orientation.signs box11133_1_gram1_left 0 0 3 6 (62142239410324) true = box11133_1_gram2_right := by decide +kernel

private def box11133_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram2_left.bind (run row11133Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11133_1_gram3_run0 : Option (Grid 12) := box11133_1_gram3_run0Rows.map Grid.ofRows
private theorem box11133_1_gram3_run0_eq : (box11133_1_gram2_left.bind (run row11133Orientation.signs 1 0x6031)) = box11133_1_gram3_run0 := by decide +kernel

private theorem box11133_1_gram3_run : box11133_1_gram2_left.bind (run row11133Orientation.signs 1 0x6031) = box11133_1_gram3_run0 :=
  box11133_1_gram3_run0_eq

private def box11133_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram3_run0 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11133_1_gram3_left : Option (Grid 12) := box11133_1_gram3_leftRows.map Grid.ofRows
private theorem box11133_1_gram3_left_eq : splitChild? row11133Orientation.signs box11133_1_gram3_run0 0 0 3 4 (56913747562055) false = box11133_1_gram3_left := by decide +kernel

private def box11133_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram3_run0 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11133_1_gram3_right : Option (Grid 12) := box11133_1_gram3_rightRows.map Grid.ofRows
private theorem box11133_1_gram3_right_eq : splitChild? row11133Orientation.signs box11133_1_gram3_run0 0 0 3 4 (56913747562055) true = box11133_1_gram3_right := by decide +kernel

private def box11133_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram3_left.bind (run row11133Orientation.signs 21 0xb964b983b64343b29362b642b342b432326192412130632032b4b2a5a2b5b24391433240b39893644031))).map Grid.toRows)
private def box11133_1_gram4_run0 : Option (Grid 12) := box11133_1_gram4_run0Rows.map Grid.ofRows
private theorem box11133_1_gram4_run0_eq : (box11133_1_gram3_left.bind (run row11133Orientation.signs 21 0xb964b983b64343b29362b642b342b432326192412130632032b4b2a5a2b5b24391433240b39893644031)) = box11133_1_gram4_run0 := by decide +kernel

private theorem box11133_1_gram4_run : box11133_1_gram3_left.bind (run row11133Orientation.signs 21 0xb964b983b64343b29362b642b342b432326192412130632032b4b2a5a2b5b24391433240b39893644031) = box11133_1_gram4_run0 :=
  box11133_1_gram4_run0_eq

def box11133_1_gram4 : Tree 12 := .close 21 0xb964b983b64343b29362b642b342b432326192412130632032b4b2a5a2b5b24391433240b39893644031
private theorem box11133_1_gram4_checked : box11133_1_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box11133_1_gram4_run (by decide +kernel)

private def box11133_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram3_right.bind (run row11133Orientation.signs 11 0x439884b0b043b042b243b043b3423240b39893644031))).map Grid.toRows)
private def box11133_1_gram5_run0 : Option (Grid 12) := box11133_1_gram5_run0Rows.map Grid.ofRows
private theorem box11133_1_gram5_run0_eq : (box11133_1_gram3_right.bind (run row11133Orientation.signs 11 0x439884b0b043b042b243b043b3423240b39893644031)) = box11133_1_gram5_run0 := by decide +kernel

private theorem box11133_1_gram5_run : box11133_1_gram3_right.bind (run row11133Orientation.signs 11 0x439884b0b043b042b243b043b3423240b39893644031) = box11133_1_gram5_run0 :=
  box11133_1_gram5_run0_eq

def box11133_1_gram5 : Tree 12 := .close 11 0x439884b0b043b042b243b043b3423240b39893644031
private theorem box11133_1_gram5_checked : box11133_1_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box11133_1_gram5_run (by decide +kernel)

def box11133_1_gram3 : Tree 12 := .split 1 0x6031 3 4 (56913747562055) box11133_1_gram4 box11133_1_gram5
private theorem box11133_1_gram3_checked : box11133_1_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_1_gram3_run box11133_1_gram3_left_eq box11133_1_gram3_right_eq box11133_1_gram4_checked box11133_1_gram5_checked

private theorem box11133_1_gram6_run : box11133_1_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_1_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_1_gram2_right

private def box11133_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram2_right 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11133_1_gram6_left : Option (Grid 12) := box11133_1_gram6_leftRows.map Grid.ofRows
private theorem box11133_1_gram6_left_eq : splitChild? row11133Orientation.signs box11133_1_gram2_right 0 0 3 4 (56913747562055) false = box11133_1_gram6_left := by decide +kernel

private def box11133_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram2_right 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11133_1_gram6_right : Option (Grid 12) := box11133_1_gram6_rightRows.map Grid.ofRows
private theorem box11133_1_gram6_right_eq : splitChild? row11133Orientation.signs box11133_1_gram2_right 0 0 3 4 (56913747562055) true = box11133_1_gram6_right := by decide +kernel

private def box11133_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram6_left.bind (run row11133Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11133_1_gram7_run0 : Option (Grid 12) := box11133_1_gram7_run0Rows.map Grid.ofRows
private theorem box11133_1_gram7_run0_eq : (box11133_1_gram6_left.bind (run row11133Orientation.signs 2 0x32404031)) = box11133_1_gram7_run0 := by decide +kernel

private theorem box11133_1_gram7_run : box11133_1_gram6_left.bind (run row11133Orientation.signs 2 0x32404031) = box11133_1_gram7_run0 :=
  box11133_1_gram7_run0_eq

private def box11133_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram7_run0 0 0 3 6 (85872992000666) false).map Grid.toRows)
private def box11133_1_gram7_left : Option (Grid 12) := box11133_1_gram7_leftRows.map Grid.ofRows
private theorem box11133_1_gram7_left_eq : splitChild? row11133Orientation.signs box11133_1_gram7_run0 0 0 3 6 (85872992000666) false = box11133_1_gram7_left := by decide +kernel

private def box11133_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram7_run0 0 0 3 6 (85872992000666) true).map Grid.toRows)
private def box11133_1_gram7_right : Option (Grid 12) := box11133_1_gram7_rightRows.map Grid.ofRows
private theorem box11133_1_gram7_right_eq : splitChild? row11133Orientation.signs box11133_1_gram7_run0 0 0 3 6 (85872992000666) true = box11133_1_gram7_right := by decide +kernel

private theorem box11133_1_gram8_run : box11133_1_gram7_left.bind (run row11133Orientation.signs 0 0x0) = box11133_1_gram7_left :=
  run_from_zero row11133Orientation.signs 0 box11133_1_gram7_left

private def box11133_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram7_left 0 0 3 4 (35797240895847) false).map Grid.toRows)
private def box11133_1_gram8_left : Option (Grid 12) := box11133_1_gram8_leftRows.map Grid.ofRows
private theorem box11133_1_gram8_left_eq : splitChild? row11133Orientation.signs box11133_1_gram7_left 0 0 3 4 (35797240895847) false = box11133_1_gram8_left := by decide +kernel

private def box11133_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram7_left 0 0 3 4 (35797240895847) true).map Grid.toRows)
private def box11133_1_gram8_right : Option (Grid 12) := box11133_1_gram8_rightRows.map Grid.ofRows
private theorem box11133_1_gram8_right_eq : splitChild? row11133Orientation.signs box11133_1_gram7_left 0 0 3 4 (35797240895847) true = box11133_1_gram8_right := by decide +kernel

private def box11133_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram8_left.bind (run row11133Orientation.signs 7 0xb3848493b3423240b39893644031))).map Grid.toRows)
private def box11133_1_gram9_run0 : Option (Grid 12) := box11133_1_gram9_run0Rows.map Grid.ofRows
private theorem box11133_1_gram9_run0_eq : (box11133_1_gram8_left.bind (run row11133Orientation.signs 7 0xb3848493b3423240b39893644031)) = box11133_1_gram9_run0 := by decide +kernel

private theorem box11133_1_gram9_run : box11133_1_gram8_left.bind (run row11133Orientation.signs 7 0xb3848493b3423240b39893644031) = box11133_1_gram9_run0 :=
  box11133_1_gram9_run0_eq

def box11133_1_gram9 : Tree 12 := .close 7 0xb3848493b3423240b39893644031
private theorem box11133_1_gram9_checked : box11133_1_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box11133_1_gram9_run (by decide +kernel)

private def box11133_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram8_right.bind (run row11133Orientation.signs 11 0xb0848493b043b342b04232409364b043b34240313240))).map Grid.toRows)
private def box11133_1_gram10_run0 : Option (Grid 12) := box11133_1_gram10_run0Rows.map Grid.ofRows
private theorem box11133_1_gram10_run0_eq : (box11133_1_gram8_right.bind (run row11133Orientation.signs 11 0xb0848493b043b342b04232409364b043b34240313240)) = box11133_1_gram10_run0 := by decide +kernel

private theorem box11133_1_gram10_run : box11133_1_gram8_right.bind (run row11133Orientation.signs 11 0xb0848493b043b342b04232409364b043b34240313240) = box11133_1_gram10_run0 :=
  box11133_1_gram10_run0_eq

def box11133_1_gram10 : Tree 12 := .close 11 0xb0848493b043b342b04232409364b043b34240313240
private theorem box11133_1_gram10_checked : box11133_1_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box11133_1_gram10_run (by decide +kernel)

def box11133_1_gram8 : Tree 12 := .split 0 0x0 3 4 (35797240895847) box11133_1_gram9 box11133_1_gram10
private theorem box11133_1_gram8_checked : box11133_1_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box11133_1_gram8_run box11133_1_gram8_left_eq box11133_1_gram8_right_eq box11133_1_gram9_checked box11133_1_gram10_checked

private theorem box11133_1_gram11_run : box11133_1_gram7_right.bind (run row11133Orientation.signs 0 0x0) = box11133_1_gram7_right :=
  run_from_zero row11133Orientation.signs 0 box11133_1_gram7_right

private def box11133_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram7_right 0 0 3 4 (35797240895847) false).map Grid.toRows)
private def box11133_1_gram11_left : Option (Grid 12) := box11133_1_gram11_leftRows.map Grid.ofRows
private theorem box11133_1_gram11_left_eq : splitChild? row11133Orientation.signs box11133_1_gram7_right 0 0 3 4 (35797240895847) false = box11133_1_gram11_left := by decide +kernel

private def box11133_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram7_right 0 0 3 4 (35797240895847) true).map Grid.toRows)
private def box11133_1_gram11_right : Option (Grid 12) := box11133_1_gram11_rightRows.map Grid.ofRows
private theorem box11133_1_gram11_right_eq : splitChild? row11133Orientation.signs box11133_1_gram7_right 0 0 3 4 (35797240895847) true = box11133_1_gram11_right := by decide +kernel

private def box11133_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram11_left.bind (run row11133Orientation.signs 10 0xb432b398b2a5b943b3423240a2b59364b2434031))).map Grid.toRows)
private def box11133_1_gram12_run0 : Option (Grid 12) := box11133_1_gram12_run0Rows.map Grid.ofRows
private theorem box11133_1_gram12_run0_eq : (box11133_1_gram11_left.bind (run row11133Orientation.signs 10 0xb432b398b2a5b943b3423240a2b59364b2434031)) = box11133_1_gram12_run0 := by decide +kernel

private theorem box11133_1_gram12_run : box11133_1_gram11_left.bind (run row11133Orientation.signs 10 0xb432b398b2a5b943b3423240a2b59364b2434031) = box11133_1_gram12_run0 :=
  box11133_1_gram12_run0_eq

def box11133_1_gram12 : Tree 12 := .close 10 0xb432b398b2a5b943b3423240a2b59364b2434031
private theorem box11133_1_gram12_checked : box11133_1_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box11133_1_gram12_run (by decide +kernel)

private def box11133_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram11_right.bind (run row11133Orientation.signs 11 0x32a7a2b5b2a57263b243a3423240a2b5b24340313240))).map Grid.toRows)
private def box11133_1_gram13_run0 : Option (Grid 12) := box11133_1_gram13_run0Rows.map Grid.ofRows
private theorem box11133_1_gram13_run0_eq : (box11133_1_gram11_right.bind (run row11133Orientation.signs 11 0x32a7a2b5b2a57263b243a3423240a2b5b24340313240)) = box11133_1_gram13_run0 := by decide +kernel

private theorem box11133_1_gram13_run : box11133_1_gram11_right.bind (run row11133Orientation.signs 11 0x32a7a2b5b2a57263b243a3423240a2b5b24340313240) = box11133_1_gram13_run0 :=
  box11133_1_gram13_run0_eq

def box11133_1_gram13 : Tree 12 := .close 11 0x32a7a2b5b2a57263b243a3423240a2b5b24340313240
private theorem box11133_1_gram13_checked : box11133_1_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box11133_1_gram13_run (by decide +kernel)

def box11133_1_gram11 : Tree 12 := .split 0 0x0 3 4 (35797240895847) box11133_1_gram12 box11133_1_gram13
private theorem box11133_1_gram11_checked : box11133_1_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box11133_1_gram11_run box11133_1_gram11_left_eq box11133_1_gram11_right_eq box11133_1_gram12_checked box11133_1_gram13_checked

def box11133_1_gram7 : Tree 12 := .split 2 0x32404031 3 6 (85872992000666) box11133_1_gram8 box11133_1_gram11
private theorem box11133_1_gram7_checked : box11133_1_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box11133_1_gram7_run box11133_1_gram7_left_eq box11133_1_gram7_right_eq box11133_1_gram8_checked box11133_1_gram11_checked

private def box11133_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram6_right.bind (run row11133Orientation.signs 25 0xb2a5b2a3a293a3b2a392a37293b8b398b9a7a2b5b2a59362b742b342a3427432a2b5926472634263b2439243324093644031))).map Grid.toRows)
private def box11133_1_gram14_run0 : Option (Grid 12) := box11133_1_gram14_run0Rows.map Grid.ofRows
private theorem box11133_1_gram14_run0_eq : (box11133_1_gram6_right.bind (run row11133Orientation.signs 25 0xb2a5b2a3a293a3b2a392a37293b8b398b9a7a2b5b2a59362b742b342a3427432a2b5926472634263b2439243324093644031)) = box11133_1_gram14_run0 := by decide +kernel

private theorem box11133_1_gram14_run : box11133_1_gram6_right.bind (run row11133Orientation.signs 25 0xb2a5b2a3a293a3b2a392a37293b8b398b9a7a2b5b2a59362b742b342a3427432a2b5926472634263b2439243324093644031) = box11133_1_gram14_run0 :=
  box11133_1_gram14_run0_eq

def box11133_1_gram14 : Tree 12 := .close 25 0xb2a5b2a3a293a3b2a392a37293b8b398b9a7a2b5b2a59362b742b342a3427432a2b5926472634263b2439243324093644031
private theorem box11133_1_gram14_checked : box11133_1_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box11133_1_gram14_run (by decide +kernel)

def box11133_1_gram6 : Tree 12 := .split 0 0x0 3 4 (56913747562055) box11133_1_gram7 box11133_1_gram14
private theorem box11133_1_gram6_checked : box11133_1_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_1_gram6_run box11133_1_gram6_left_eq box11133_1_gram6_right_eq box11133_1_gram7_checked box11133_1_gram14_checked

def box11133_1_gram2 : Tree 12 := .split 0 0x0 3 6 (62142239410324) box11133_1_gram3 box11133_1_gram6
private theorem box11133_1_gram2_checked : box11133_1_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_1_gram2_run box11133_1_gram2_left_eq box11133_1_gram2_right_eq box11133_1_gram3_checked box11133_1_gram6_checked

private def box11133_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_1_gram15_run0 : Option (Grid 12) := box11133_1_gram15_run0Rows.map Grid.ofRows
private theorem box11133_1_gram15_run0_eq : (box11133_1_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_1_gram15_run0 := by decide +kernel

private theorem box11133_1_gram15_run : box11133_1_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_1_gram15_run0 :=
  box11133_1_gram15_run0_eq

def box11133_1_gram15 : Tree 12 := .close 1 0x3041
private theorem box11133_1_gram15_checked : box11133_1_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_1_gram15_run (by decide +kernel)

def box11133_1_gram1 : Tree 12 := .split 0 0x0 3 4 (99146760894470) box11133_1_gram2 box11133_1_gram15
private theorem box11133_1_gram1_checked : box11133_1_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_1_gram1_run box11133_1_gram1_left_eq box11133_1_gram1_right_eq box11133_1_gram2_checked box11133_1_gram15_checked

private def box11133_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram0_right.bind (run row11133Orientation.signs 1 0xa643))).map Grid.toRows)
private def box11133_1_gram16_run0 : Option (Grid 12) := box11133_1_gram16_run0Rows.map Grid.ofRows
private theorem box11133_1_gram16_run0_eq : (box11133_1_gram0_right.bind (run row11133Orientation.signs 1 0xa643)) = box11133_1_gram16_run0 := by decide +kernel

private theorem box11133_1_gram16_run : box11133_1_gram0_right.bind (run row11133Orientation.signs 1 0xa643) = box11133_1_gram16_run0 :=
  box11133_1_gram16_run0_eq

private def box11133_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram16_run0 0 0 3 4 (73321252201997) false).map Grid.toRows)
private def box11133_1_gram16_left : Option (Grid 12) := box11133_1_gram16_leftRows.map Grid.ofRows
private theorem box11133_1_gram16_left_eq : splitChild? row11133Orientation.signs box11133_1_gram16_run0 0 0 3 4 (73321252201997) false = box11133_1_gram16_left := by decide +kernel

private def box11133_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram16_run0 0 0 3 4 (73321252201997) true).map Grid.toRows)
private def box11133_1_gram16_right : Option (Grid 12) := box11133_1_gram16_rightRows.map Grid.ofRows
private theorem box11133_1_gram16_right_eq : splitChild? row11133Orientation.signs box11133_1_gram16_run0 0 0 3 4 (73321252201997) true = box11133_1_gram16_right := by decide +kernel

private def box11133_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram16_left.bind (run row11133Orientation.signs 3 0xb34232404031))).map Grid.toRows)
private def box11133_1_gram17_run0 : Option (Grid 12) := box11133_1_gram17_run0Rows.map Grid.ofRows
private theorem box11133_1_gram17_run0_eq : (box11133_1_gram16_left.bind (run row11133Orientation.signs 3 0xb34232404031)) = box11133_1_gram17_run0 := by decide +kernel

private theorem box11133_1_gram17_run : box11133_1_gram16_left.bind (run row11133Orientation.signs 3 0xb34232404031) = box11133_1_gram17_run0 :=
  box11133_1_gram17_run0_eq

private def box11133_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram17_run0 0 0 3 6 (146000885043815) false).map Grid.toRows)
private def box11133_1_gram17_left : Option (Grid 12) := box11133_1_gram17_leftRows.map Grid.ofRows
private theorem box11133_1_gram17_left_eq : splitChild? row11133Orientation.signs box11133_1_gram17_run0 0 0 3 6 (146000885043815) false = box11133_1_gram17_left := by decide +kernel

private def box11133_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram17_run0 0 0 3 6 (146000885043815) true).map Grid.toRows)
private def box11133_1_gram17_right : Option (Grid 12) := box11133_1_gram17_rightRows.map Grid.ofRows
private theorem box11133_1_gram17_right_eq : splitChild? row11133Orientation.signs box11133_1_gram17_run0 0 0 3 6 (146000885043815) true = box11133_1_gram17_right := by decide +kernel

private def box11133_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram17_left.bind (run row11133Orientation.signs 2 0xa3768163))).map Grid.toRows)
private def box11133_1_gram18_run0 : Option (Grid 12) := box11133_1_gram18_run0Rows.map Grid.ofRows
private theorem box11133_1_gram18_run0_eq : (box11133_1_gram17_left.bind (run row11133Orientation.signs 2 0xa3768163)) = box11133_1_gram18_run0 := by decide +kernel

private theorem box11133_1_gram18_run : box11133_1_gram17_left.bind (run row11133Orientation.signs 2 0xa3768163) = box11133_1_gram18_run0 :=
  box11133_1_gram18_run0_eq

private def box11133_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram18_run0 0 0 3 4 (44000993215818) false).map Grid.toRows)
private def box11133_1_gram18_left : Option (Grid 12) := box11133_1_gram18_leftRows.map Grid.ofRows
private theorem box11133_1_gram18_left_eq : splitChild? row11133Orientation.signs box11133_1_gram18_run0 0 0 3 4 (44000993215818) false = box11133_1_gram18_left := by decide +kernel

private def box11133_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_1_gram18_run0 0 0 3 4 (44000993215818) true).map Grid.toRows)
private def box11133_1_gram18_right : Option (Grid 12) := box11133_1_gram18_rightRows.map Grid.ofRows
private theorem box11133_1_gram18_right_eq : splitChild? row11133Orientation.signs box11133_1_gram18_run0 0 0 3 4 (44000993215818) true = box11133_1_gram18_right := by decide +kernel

private def box11133_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram18_left.bind (run row11133Orientation.signs 32 0x754374a254a27432543272612130532053ba72a932a993b8b39893a7a397a2b5b2a5b964a964a673a643b243504354a2b342a342b621213053ba93b8b398b9a7b6a793a7a397a2b5b2a532b4a964b183a673b643a643b143b742b342a342a2b5b2a57432a2b57263b2433240a397936432644031))).map Grid.toRows)
private def box11133_1_gram19_run0 : Option (Grid 12) := box11133_1_gram19_run0Rows.map Grid.ofRows
private theorem box11133_1_gram19_run0_eq : (box11133_1_gram18_left.bind (run row11133Orientation.signs 32 0x754374a254a27432543272612130532053ba72a932a993b8b39893a7a397a2b5b2a5b964a964a673a643b243504354a2b342a342b621213053ba93b8b398b9a7b6a793a7a397a2b5b2a532b4a964b183a673b643a643b143b742b342a342a2b5b2a57432a2b57263b2433240a397936432644031)) = box11133_1_gram19_run0 := by decide +kernel

private def box11133_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram19_run0.bind (run row11133Orientation.signs 26 0x754374a254a27432543272612130532053ba72a932a993b8b39893a7a397a2b5b2a5b964a964a673a643b243504354a2b342a342))).map Grid.toRows)
private def box11133_1_gram19_run32 : Option (Grid 12) := box11133_1_gram19_run32Rows.map Grid.ofRows
private theorem box11133_1_gram19_run32_eq : (box11133_1_gram19_run0.bind (run row11133Orientation.signs 26 0x754374a254a27432543272612130532053ba72a932a993b8b39893a7a397a2b5b2a5b964a964a673a643b243504354a2b342a342)) = box11133_1_gram19_run32 := by decide +kernel

private theorem box11133_1_gram19_run : box11133_1_gram18_left.bind (run row11133Orientation.signs 58 0x754374a254a27432543272612130532053ba72a932a993b8b39893a7a397a2b5b2a5b964a964a673a643b243504354a2b342a342b621213053ba93b8b398b9a7b6a793a7a397a2b5b2a532b4a964b183a673b643a643b143b742b342a342a2b5b2a57432a2b57263b2433240a397936432644031) = box11133_1_gram19_run32 :=
  run_from_eq row11133Orientation.signs 32 26 0x754374a254a27432543272612130532053ba72a932a993b8b39893a7a397a2b5b2a5b964a964a673a643b243504354a2b342a342b621213053ba93b8b398b9a7b6a793a7a397a2b5b2a532b4a964b183a673b643a643b143b742b342a342a2b5b2a57432a2b57263b2433240a397936432644031 box11133_1_gram19_run0_eq (box11133_1_gram19_run32_eq)

def box11133_1_gram19 : Tree 12 := .close 58 0x754374a254a27432543272612130532053ba72a932a993b8b39893a7a397a2b5b2a5b964a964a673a643b243504354a2b342a342b621213053ba93b8b398b9a7b6a793a7a397a2b5b2a532b4a964b183a673b643a643b143b742b342a342a2b5b2a57432a2b57263b2433240a397936432644031
private theorem box11133_1_gram19_checked : box11133_1_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box11133_1_gram19_run (by decide +kernel)

private def box11133_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram18_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_1_gram20_run0 : Option (Grid 12) := box11133_1_gram20_run0Rows.map Grid.ofRows
private theorem box11133_1_gram20_run0_eq : (box11133_1_gram18_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_1_gram20_run0 := by decide +kernel

private theorem box11133_1_gram20_run : box11133_1_gram18_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_1_gram20_run0 :=
  box11133_1_gram20_run0_eq

def box11133_1_gram20 : Tree 12 := .close 3 0x432032644031
private theorem box11133_1_gram20_checked : box11133_1_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram18_right = true :=
  Tree.checkToFrom_close_eq box11133_1_gram20_run (by decide +kernel)

def box11133_1_gram18 : Tree 12 := .split 2 0xa3768163 3 4 (44000993215818) box11133_1_gram19 box11133_1_gram20
private theorem box11133_1_gram18_checked : box11133_1_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box11133_1_gram18_run box11133_1_gram18_left_eq box11133_1_gram18_right_eq box11133_1_gram19_checked box11133_1_gram20_checked

private def box11133_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram17_right.bind (run row11133Orientation.signs 19 0x52bab2a7a2b5b2a5a2434362b742b2717261324142302130a39793643264b183816343623261))).map Grid.toRows)
private def box11133_1_gram21_run0 : Option (Grid 12) := box11133_1_gram21_run0Rows.map Grid.ofRows
private theorem box11133_1_gram21_run0_eq : (box11133_1_gram17_right.bind (run row11133Orientation.signs 19 0x52bab2a7a2b5b2a5a2434362b742b2717261324142302130a39793643264b183816343623261)) = box11133_1_gram21_run0 := by decide +kernel

private theorem box11133_1_gram21_run : box11133_1_gram17_right.bind (run row11133Orientation.signs 19 0x52bab2a7a2b5b2a5a2434362b742b2717261324142302130a39793643264b183816343623261) = box11133_1_gram21_run0 :=
  box11133_1_gram21_run0_eq

def box11133_1_gram21 : Tree 12 := .close 19 0x52bab2a7a2b5b2a5a2434362b742b2717261324142302130a39793643264b183816343623261
private theorem box11133_1_gram21_checked : box11133_1_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box11133_1_gram21_run (by decide +kernel)

def box11133_1_gram17 : Tree 12 := .split 3 0xb34232404031 3 6 (146000885043815) box11133_1_gram18 box11133_1_gram21
private theorem box11133_1_gram17_checked : box11133_1_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box11133_1_gram17_run box11133_1_gram17_left_eq box11133_1_gram17_right_eq box11133_1_gram18_checked box11133_1_gram21_checked

private def box11133_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_1_gram16_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_1_gram22_run0 : Option (Grid 12) := box11133_1_gram22_run0Rows.map Grid.ofRows
private theorem box11133_1_gram22_run0_eq : (box11133_1_gram16_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_1_gram22_run0 := by decide +kernel

private theorem box11133_1_gram22_run : box11133_1_gram16_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_1_gram22_run0 :=
  box11133_1_gram22_run0_eq

def box11133_1_gram22 : Tree 12 := .close 3 0x432032644031
private theorem box11133_1_gram22_checked : box11133_1_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box11133_1_gram22_run (by decide +kernel)

def box11133_1_gram16 : Tree 12 := .split 1 0xa643 3 4 (73321252201997) box11133_1_gram17 box11133_1_gram22
private theorem box11133_1_gram16_checked : box11133_1_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_1_gram16_run box11133_1_gram16_left_eq box11133_1_gram16_right_eq box11133_1_gram17_checked box11133_1_gram22_checked

def box11133_1_gram0 : Tree 12 := .split 9 0xb2a5a2b5b2a5a2b5b2a53210a2b5b2a52140 3 6 (109603744591009) box11133_1_gram1 box11133_1_gram16
private theorem box11133_1_gram0_checked : box11133_1_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_1_start = true :=
  Tree.checkToFrom_split_eq box11133_1_gram0_run box11133_1_gram0_left_eq box11133_1_gram0_right_eq box11133_1_gram1_checked box11133_1_gram16_checked

def box11133_1 : CoherenceTree 12 := .box box11133_1_gram0

theorem box11133_1_checked : box11133_1.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11133_1_gram0)
    box11133_1_start_eq box11133_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
