module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11133_2_start : Option (Grid 12) := box11133_2_startRows.map Grid.ofRows
private theorem box11133_2_start_eq : (some (angleStart row11133Pattern row11133Cuts (204526754952379, 204896190859312))) = box11133_2_start := by decide +kernel

private def box11133_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_start.bind (run row11133Orientation.signs 7 0xb2a5a2b5b2a5a2b53210214095a7))).map Grid.toRows)
private def box11133_2_gram0_run0 : Option (Grid 12) := box11133_2_gram0_run0Rows.map Grid.ofRows
private theorem box11133_2_gram0_run0_eq : (box11133_2_start.bind (run row11133Orientation.signs 7 0xb2a5a2b5b2a5a2b53210214095a7)) = box11133_2_gram0_run0 := by decide +kernel

private theorem box11133_2_gram0_run : box11133_2_start.bind (run row11133Orientation.signs 7 0xb2a5a2b5b2a5a2b53210214095a7) = box11133_2_gram0_run0 :=
  box11133_2_gram0_run0_eq

private def box11133_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram0_run0 0 0 3 6 (110324860391599) false).map Grid.toRows)
private def box11133_2_gram0_left : Option (Grid 12) := box11133_2_gram0_leftRows.map Grid.ofRows
private theorem box11133_2_gram0_left_eq : splitChild? row11133Orientation.signs box11133_2_gram0_run0 0 0 3 6 (110324860391599) false = box11133_2_gram0_left := by decide +kernel

private def box11133_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram0_run0 0 0 3 6 (110324860391599) true).map Grid.toRows)
private def box11133_2_gram0_right : Option (Grid 12) := box11133_2_gram0_rightRows.map Grid.ofRows
private theorem box11133_2_gram0_right_eq : splitChild? row11133Orientation.signs box11133_2_gram0_run0 0 0 3 6 (110324860391599) true = box11133_2_gram0_right := by decide +kernel

private theorem box11133_2_gram1_run : box11133_2_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_2_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_2_gram0_left

private def box11133_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram0_left 0 0 3 4 (99661251729819) false).map Grid.toRows)
private def box11133_2_gram1_left : Option (Grid 12) := box11133_2_gram1_leftRows.map Grid.ofRows
private theorem box11133_2_gram1_left_eq : splitChild? row11133Orientation.signs box11133_2_gram0_left 0 0 3 4 (99661251729819) false = box11133_2_gram1_left := by decide +kernel

private def box11133_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram0_left 0 0 3 4 (99661251729819) true).map Grid.toRows)
private def box11133_2_gram1_right : Option (Grid 12) := box11133_2_gram1_rightRows.map Grid.ofRows
private theorem box11133_2_gram1_right_eq : splitChild? row11133Orientation.signs box11133_2_gram0_left 0 0 3 4 (99661251729819) true = box11133_2_gram1_right := by decide +kernel

private theorem box11133_2_gram2_run : box11133_2_gram1_left.bind (run row11133Orientation.signs 0 0x0) = box11133_2_gram1_left :=
  run_from_zero row11133Orientation.signs 0 box11133_2_gram1_left

private def box11133_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram1_left 0 0 3 6 (63039195157742) false).map Grid.toRows)
private def box11133_2_gram2_left : Option (Grid 12) := box11133_2_gram2_leftRows.map Grid.ofRows
private theorem box11133_2_gram2_left_eq : splitChild? row11133Orientation.signs box11133_2_gram1_left 0 0 3 6 (63039195157742) false = box11133_2_gram2_left := by decide +kernel

private def box11133_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram1_left 0 0 3 6 (63039195157742) true).map Grid.toRows)
private def box11133_2_gram2_right : Option (Grid 12) := box11133_2_gram2_rightRows.map Grid.ofRows
private theorem box11133_2_gram2_right_eq : splitChild? row11133Orientation.signs box11133_2_gram1_left 0 0 3 6 (63039195157742) true = box11133_2_gram2_right := by decide +kernel

private def box11133_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram2_left.bind (run row11133Orientation.signs 2 0x70636031))).map Grid.toRows)
private def box11133_2_gram3_run0 : Option (Grid 12) := box11133_2_gram3_run0Rows.map Grid.ofRows
private theorem box11133_2_gram3_run0_eq : (box11133_2_gram2_left.bind (run row11133Orientation.signs 2 0x70636031)) = box11133_2_gram3_run0 := by decide +kernel

private theorem box11133_2_gram3_run : box11133_2_gram2_left.bind (run row11133Orientation.signs 2 0x70636031) = box11133_2_gram3_run0 :=
  box11133_2_gram3_run0_eq

private def box11133_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram3_run0 0 0 3 4 (57707390826852) false).map Grid.toRows)
private def box11133_2_gram3_left : Option (Grid 12) := box11133_2_gram3_leftRows.map Grid.ofRows
private theorem box11133_2_gram3_left_eq : splitChild? row11133Orientation.signs box11133_2_gram3_run0 0 0 3 4 (57707390826852) false = box11133_2_gram3_left := by decide +kernel

private def box11133_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram3_run0 0 0 3 4 (57707390826852) true).map Grid.toRows)
private def box11133_2_gram3_right : Option (Grid 12) := box11133_2_gram3_rightRows.map Grid.ofRows
private theorem box11133_2_gram3_right_eq : splitChild? row11133Orientation.signs box11133_2_gram3_run0 0 0 3 4 (57707390826852) true = box11133_2_gram3_right := by decide +kernel

private def box11133_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram3_left.bind (run row11133Orientation.signs 19 0x439884b3b34232612130321032b421632130b2a532b4a2b5b2a5a2b5b2433240b39893644031))).map Grid.toRows)
private def box11133_2_gram4_run0 : Option (Grid 12) := box11133_2_gram4_run0Rows.map Grid.ofRows
private theorem box11133_2_gram4_run0_eq : (box11133_2_gram3_left.bind (run row11133Orientation.signs 19 0x439884b3b34232612130321032b421632130b2a532b4a2b5b2a5a2b5b2433240b39893644031)) = box11133_2_gram4_run0 := by decide +kernel

private theorem box11133_2_gram4_run : box11133_2_gram3_left.bind (run row11133Orientation.signs 19 0x439884b3b34232612130321032b421632130b2a532b4a2b5b2a5a2b5b2433240b39893644031) = box11133_2_gram4_run0 :=
  box11133_2_gram4_run0_eq

def box11133_2_gram4 : Tree 12 := .close 19 0x439884b3b34232612130321032b421632130b2a532b4a2b5b2a5a2b5b2433240b39893644031
private theorem box11133_2_gram4_checked : box11133_2_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box11133_2_gram4_run (by decide +kernel)

private def box11133_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram3_right.bind (run row11133Orientation.signs 15 0x946393b8b398b9a7b742b342b2a572612130a2b5b2433240743093644031))).map Grid.toRows)
private def box11133_2_gram5_run0 : Option (Grid 12) := box11133_2_gram5_run0Rows.map Grid.ofRows
private theorem box11133_2_gram5_run0_eq : (box11133_2_gram3_right.bind (run row11133Orientation.signs 15 0x946393b8b398b9a7b742b342b2a572612130a2b5b2433240743093644031)) = box11133_2_gram5_run0 := by decide +kernel

private theorem box11133_2_gram5_run : box11133_2_gram3_right.bind (run row11133Orientation.signs 15 0x946393b8b398b9a7b742b342b2a572612130a2b5b2433240743093644031) = box11133_2_gram5_run0 :=
  box11133_2_gram5_run0_eq

def box11133_2_gram5 : Tree 12 := .close 15 0x946393b8b398b9a7b742b342b2a572612130a2b5b2433240743093644031
private theorem box11133_2_gram5_checked : box11133_2_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box11133_2_gram5_run (by decide +kernel)

def box11133_2_gram3 : Tree 12 := .split 2 0x70636031 3 4 (57707390826852) box11133_2_gram4 box11133_2_gram5
private theorem box11133_2_gram3_checked : box11133_2_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_2_gram3_run box11133_2_gram3_left_eq box11133_2_gram3_right_eq box11133_2_gram4_checked box11133_2_gram5_checked

private def box11133_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram2_right.bind (run row11133Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11133_2_gram6_run0 : Option (Grid 12) := box11133_2_gram6_run0Rows.map Grid.ofRows
private theorem box11133_2_gram6_run0_eq : (box11133_2_gram2_right.bind (run row11133Orientation.signs 1 0x7263)) = box11133_2_gram6_run0 := by decide +kernel

private theorem box11133_2_gram6_run : box11133_2_gram2_right.bind (run row11133Orientation.signs 1 0x7263) = box11133_2_gram6_run0 :=
  box11133_2_gram6_run0_eq

private def box11133_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram6_run0 0 0 3 4 (57707390826852) false).map Grid.toRows)
private def box11133_2_gram6_left : Option (Grid 12) := box11133_2_gram6_leftRows.map Grid.ofRows
private theorem box11133_2_gram6_left_eq : splitChild? row11133Orientation.signs box11133_2_gram6_run0 0 0 3 4 (57707390826852) false = box11133_2_gram6_left := by decide +kernel

private def box11133_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram6_run0 0 0 3 4 (57707390826852) true).map Grid.toRows)
private def box11133_2_gram6_right : Option (Grid 12) := box11133_2_gram6_rightRows.map Grid.ofRows
private theorem box11133_2_gram6_right_eq : splitChild? row11133Orientation.signs box11133_2_gram6_run0 0 0 3 4 (57707390826852) true = box11133_2_gram6_right := by decide +kernel

private def box11133_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram6_left.bind (run row11133Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11133_2_gram7_run0 : Option (Grid 12) := box11133_2_gram7_run0Rows.map Grid.ofRows
private theorem box11133_2_gram7_run0_eq : (box11133_2_gram6_left.bind (run row11133Orientation.signs 1 0x4031)) = box11133_2_gram7_run0 := by decide +kernel

private theorem box11133_2_gram7_run : box11133_2_gram6_left.bind (run row11133Orientation.signs 1 0x4031) = box11133_2_gram7_run0 :=
  box11133_2_gram7_run0_eq

private def box11133_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram7_run0 0 0 3 6 (86682027774670) false).map Grid.toRows)
private def box11133_2_gram7_left : Option (Grid 12) := box11133_2_gram7_leftRows.map Grid.ofRows
private theorem box11133_2_gram7_left_eq : splitChild? row11133Orientation.signs box11133_2_gram7_run0 0 0 3 6 (86682027774670) false = box11133_2_gram7_left := by decide +kernel

private def box11133_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram7_run0 0 0 3 6 (86682027774670) true).map Grid.toRows)
private def box11133_2_gram7_right : Option (Grid 12) := box11133_2_gram7_rightRows.map Grid.ofRows
private theorem box11133_2_gram7_right_eq : splitChild? row11133Orientation.signs box11133_2_gram7_run0 0 0 3 6 (86682027774670) true = box11133_2_gram7_right := by decide +kernel

private theorem box11133_2_gram8_run : box11133_2_gram7_left.bind (run row11133Orientation.signs 0 0x0) = box11133_2_gram7_left :=
  run_from_zero row11133Orientation.signs 0 box11133_2_gram7_left

private def box11133_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram7_left 0 0 3 4 (36730460375369) false).map Grid.toRows)
private def box11133_2_gram8_left : Option (Grid 12) := box11133_2_gram8_leftRows.map Grid.ofRows
private theorem box11133_2_gram8_left_eq : splitChild? row11133Orientation.signs box11133_2_gram7_left 0 0 3 4 (36730460375369) false = box11133_2_gram8_left := by decide +kernel

private def box11133_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram7_left 0 0 3 4 (36730460375369) true).map Grid.toRows)
private def box11133_2_gram8_right : Option (Grid 12) := box11133_2_gram8_rightRows.map Grid.ofRows
private theorem box11133_2_gram8_right_eq : splitChild? row11133Orientation.signs box11133_2_gram7_left 0 0 3 4 (36730460375369) true = box11133_2_gram8_right := by decide +kernel

private def box11133_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram8_left.bind (run row11133Orientation.signs 7 0x43b88493b3423240b39893644031))).map Grid.toRows)
private def box11133_2_gram9_run0 : Option (Grid 12) := box11133_2_gram9_run0Rows.map Grid.ofRows
private theorem box11133_2_gram9_run0_eq : (box11133_2_gram8_left.bind (run row11133Orientation.signs 7 0x43b88493b3423240b39893644031)) = box11133_2_gram9_run0 := by decide +kernel

private theorem box11133_2_gram9_run : box11133_2_gram8_left.bind (run row11133Orientation.signs 7 0x43b88493b3423240b39893644031) = box11133_2_gram9_run0 :=
  box11133_2_gram9_run0_eq

def box11133_2_gram9 : Tree 12 := .close 7 0x43b88493b3423240b39893644031
private theorem box11133_2_gram9_checked : box11133_2_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box11133_2_gram9_run (by decide +kernel)

private def box11133_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram8_right.bind (run row11133Orientation.signs 11 0xb0848493b043b342b04232409364b043b34240313240))).map Grid.toRows)
private def box11133_2_gram10_run0 : Option (Grid 12) := box11133_2_gram10_run0Rows.map Grid.ofRows
private theorem box11133_2_gram10_run0_eq : (box11133_2_gram8_right.bind (run row11133Orientation.signs 11 0xb0848493b043b342b04232409364b043b34240313240)) = box11133_2_gram10_run0 := by decide +kernel

private theorem box11133_2_gram10_run : box11133_2_gram8_right.bind (run row11133Orientation.signs 11 0xb0848493b043b342b04232409364b043b34240313240) = box11133_2_gram10_run0 :=
  box11133_2_gram10_run0_eq

def box11133_2_gram10 : Tree 12 := .close 11 0xb0848493b043b342b04232409364b043b34240313240
private theorem box11133_2_gram10_checked : box11133_2_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box11133_2_gram10_run (by decide +kernel)

def box11133_2_gram8 : Tree 12 := .split 0 0x0 3 4 (36730460375369) box11133_2_gram9 box11133_2_gram10
private theorem box11133_2_gram8_checked : box11133_2_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box11133_2_gram8_run box11133_2_gram8_left_eq box11133_2_gram8_right_eq box11133_2_gram9_checked box11133_2_gram10_checked

private theorem box11133_2_gram11_run : box11133_2_gram7_right.bind (run row11133Orientation.signs 0 0x0) = box11133_2_gram7_right :=
  run_from_zero row11133Orientation.signs 0 box11133_2_gram7_right

private def box11133_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram7_right 0 0 3 4 (36730460375369) false).map Grid.toRows)
private def box11133_2_gram11_left : Option (Grid 12) := box11133_2_gram11_leftRows.map Grid.ofRows
private theorem box11133_2_gram11_left_eq : splitChild? row11133Orientation.signs box11133_2_gram7_right 0 0 3 4 (36730460375369) false = box11133_2_gram11_left := by decide +kernel

private def box11133_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram7_right 0 0 3 4 (36730460375369) true).map Grid.toRows)
private def box11133_2_gram11_right : Option (Grid 12) := box11133_2_gram11_rightRows.map Grid.ofRows
private theorem box11133_2_gram11_right_eq : splitChild? row11133Orientation.signs box11133_2_gram7_right 0 0 3 4 (36730460375369) true = box11133_2_gram11_right := by decide +kernel

private def box11133_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram11_left.bind (run row11133Orientation.signs 9 0xb983b94393b8b398b943b342324093644031))).map Grid.toRows)
private def box11133_2_gram12_run0 : Option (Grid 12) := box11133_2_gram12_run0Rows.map Grid.ofRows
private theorem box11133_2_gram12_run0_eq : (box11133_2_gram11_left.bind (run row11133Orientation.signs 9 0xb983b94393b8b398b943b342324093644031)) = box11133_2_gram12_run0 := by decide +kernel

private theorem box11133_2_gram12_run : box11133_2_gram11_left.bind (run row11133Orientation.signs 9 0xb983b94393b8b398b943b342324093644031) = box11133_2_gram12_run0 :=
  box11133_2_gram12_run0_eq

def box11133_2_gram12 : Tree 12 := .close 9 0xb983b94393b8b398b943b342324093644031
private theorem box11133_2_gram12_checked : box11133_2_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box11133_2_gram12_run (by decide +kernel)

private def box11133_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram11_right.bind (run row11133Orientation.signs 12 0x42a7a2b5b2a574637263b243743232407430a2b572634031))).map Grid.toRows)
private def box11133_2_gram13_run0 : Option (Grid 12) := box11133_2_gram13_run0Rows.map Grid.ofRows
private theorem box11133_2_gram13_run0_eq : (box11133_2_gram11_right.bind (run row11133Orientation.signs 12 0x42a7a2b5b2a574637263b243743232407430a2b572634031)) = box11133_2_gram13_run0 := by decide +kernel

private theorem box11133_2_gram13_run : box11133_2_gram11_right.bind (run row11133Orientation.signs 12 0x42a7a2b5b2a574637263b243743232407430a2b572634031) = box11133_2_gram13_run0 :=
  box11133_2_gram13_run0_eq

def box11133_2_gram13 : Tree 12 := .close 12 0x42a7a2b5b2a574637263b243743232407430a2b572634031
private theorem box11133_2_gram13_checked : box11133_2_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box11133_2_gram13_run (by decide +kernel)

def box11133_2_gram11 : Tree 12 := .split 0 0x0 3 4 (36730460375369) box11133_2_gram12 box11133_2_gram13
private theorem box11133_2_gram11_checked : box11133_2_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box11133_2_gram11_run box11133_2_gram11_left_eq box11133_2_gram11_right_eq box11133_2_gram12_checked box11133_2_gram13_checked

def box11133_2_gram7 : Tree 12 := .split 1 0x4031 3 6 (86682027774670) box11133_2_gram8 box11133_2_gram11
private theorem box11133_2_gram7_checked : box11133_2_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box11133_2_gram7_run box11133_2_gram7_left_eq box11133_2_gram7_right_eq box11133_2_gram8_checked box11133_2_gram11_checked

private def box11133_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram6_right.bind (run row11133Orientation.signs 32 0x32a993b8b398b9a7a397a2b5b2a5b983b2439362b742b342a3423240743093b8b398b9a7a2b5b2a5926472634263b2439362b742b34274327032726132407430a2b5926472634263b24392432143703272613240214093644031))).map Grid.toRows)
private def box11133_2_gram14_run0 : Option (Grid 12) := box11133_2_gram14_run0Rows.map Grid.ofRows
private theorem box11133_2_gram14_run0_eq : (box11133_2_gram6_right.bind (run row11133Orientation.signs 32 0x32a993b8b398b9a7a397a2b5b2a5b983b2439362b742b342a3423240743093b8b398b9a7a2b5b2a5926472634263b2439362b742b34274327032726132407430a2b5926472634263b24392432143703272613240214093644031)) = box11133_2_gram14_run0 := by decide +kernel

private def box11133_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram14_run0.bind (run row11133Orientation.signs 13 0x32a993b8b398b9a7a397a2b5b2a5b983b2439362b742b342a342))).map Grid.toRows)
private def box11133_2_gram14_run32 : Option (Grid 12) := box11133_2_gram14_run32Rows.map Grid.ofRows
private theorem box11133_2_gram14_run32_eq : (box11133_2_gram14_run0.bind (run row11133Orientation.signs 13 0x32a993b8b398b9a7a397a2b5b2a5b983b2439362b742b342a342)) = box11133_2_gram14_run32 := by decide +kernel

private theorem box11133_2_gram14_run : box11133_2_gram6_right.bind (run row11133Orientation.signs 45 0x32a993b8b398b9a7a397a2b5b2a5b983b2439362b742b342a3423240743093b8b398b9a7a2b5b2a5926472634263b2439362b742b34274327032726132407430a2b5926472634263b24392432143703272613240214093644031) = box11133_2_gram14_run32 :=
  run_from_eq row11133Orientation.signs 32 13 0x32a993b8b398b9a7a397a2b5b2a5b983b2439362b742b342a3423240743093b8b398b9a7a2b5b2a5926472634263b2439362b742b34274327032726132407430a2b5926472634263b24392432143703272613240214093644031 box11133_2_gram14_run0_eq (box11133_2_gram14_run32_eq)

def box11133_2_gram14 : Tree 12 := .close 45 0x32a993b8b398b9a7a397a2b5b2a5b983b2439362b742b342a3423240743093b8b398b9a7a2b5b2a5926472634263b2439362b742b34274327032726132407430a2b5926472634263b24392432143703272613240214093644031
private theorem box11133_2_gram14_checked : box11133_2_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box11133_2_gram14_run (by decide +kernel)

def box11133_2_gram6 : Tree 12 := .split 1 0x7263 3 4 (57707390826852) box11133_2_gram7 box11133_2_gram14
private theorem box11133_2_gram6_checked : box11133_2_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_2_gram6_run box11133_2_gram6_left_eq box11133_2_gram6_right_eq box11133_2_gram7_checked box11133_2_gram14_checked

def box11133_2_gram2 : Tree 12 := .split 0 0x0 3 6 (63039195157742) box11133_2_gram3 box11133_2_gram6
private theorem box11133_2_gram2_checked : box11133_2_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_2_gram2_run box11133_2_gram2_left_eq box11133_2_gram2_right_eq box11133_2_gram3_checked box11133_2_gram6_checked

private def box11133_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_2_gram15_run0 : Option (Grid 12) := box11133_2_gram15_run0Rows.map Grid.ofRows
private theorem box11133_2_gram15_run0_eq : (box11133_2_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_2_gram15_run0 := by decide +kernel

private theorem box11133_2_gram15_run : box11133_2_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_2_gram15_run0 :=
  box11133_2_gram15_run0_eq

def box11133_2_gram15 : Tree 12 := .close 1 0x3041
private theorem box11133_2_gram15_checked : box11133_2_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_2_gram15_run (by decide +kernel)

def box11133_2_gram1 : Tree 12 := .split 0 0x0 3 4 (99661251729819) box11133_2_gram2 box11133_2_gram15
private theorem box11133_2_gram1_checked : box11133_2_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_2_gram1_run box11133_2_gram1_left_eq box11133_2_gram1_right_eq box11133_2_gram2_checked box11133_2_gram15_checked

private def box11133_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram0_right.bind (run row11133Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11133_2_gram16_run0 : Option (Grid 12) := box11133_2_gram16_run0Rows.map Grid.ofRows
private theorem box11133_2_gram16_run0_eq : (box11133_2_gram0_right.bind (run row11133Orientation.signs 1 0x4362)) = box11133_2_gram16_run0 := by decide +kernel

private theorem box11133_2_gram16_run : box11133_2_gram0_right.bind (run row11133Orientation.signs 1 0x4362) = box11133_2_gram16_run0 :=
  box11133_2_gram16_run0_eq

private def box11133_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram16_run0 0 0 3 4 (73419994800799) false).map Grid.toRows)
private def box11133_2_gram16_left : Option (Grid 12) := box11133_2_gram16_leftRows.map Grid.ofRows
private theorem box11133_2_gram16_left_eq : splitChild? row11133Orientation.signs box11133_2_gram16_run0 0 0 3 4 (73419994800799) false = box11133_2_gram16_left := by decide +kernel

private def box11133_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram16_run0 0 0 3 4 (73419994800799) true).map Grid.toRows)
private def box11133_2_gram16_right : Option (Grid 12) := box11133_2_gram16_rightRows.map Grid.ofRows
private theorem box11133_2_gram16_right_eq : splitChild? row11133Orientation.signs box11133_2_gram16_run0 0 0 3 4 (73419994800799) true = box11133_2_gram16_right := by decide +kernel

private def box11133_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram16_left.bind (run row11133Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11133_2_gram17_run0 : Option (Grid 12) := box11133_2_gram17_run0Rows.map Grid.ofRows
private theorem box11133_2_gram17_run0_eq : (box11133_2_gram16_left.bind (run row11133Orientation.signs 2 0x32404031)) = box11133_2_gram17_run0 := by decide +kernel

private theorem box11133_2_gram17_run : box11133_2_gram16_left.bind (run row11133Orientation.signs 2 0x32404031) = box11133_2_gram17_run0 :=
  box11133_2_gram17_run0_eq

private def box11133_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram17_run0 0 0 3 6 (145566186080326) false).map Grid.toRows)
private def box11133_2_gram17_left : Option (Grid 12) := box11133_2_gram17_leftRows.map Grid.ofRows
private theorem box11133_2_gram17_left_eq : splitChild? row11133Orientation.signs box11133_2_gram17_run0 0 0 3 6 (145566186080326) false = box11133_2_gram17_left := by decide +kernel

private def box11133_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram17_run0 0 0 3 6 (145566186080326) true).map Grid.toRows)
private def box11133_2_gram17_right : Option (Grid 12) := box11133_2_gram17_rightRows.map Grid.ofRows
private theorem box11133_2_gram17_right_eq : splitChild? row11133Orientation.signs box11133_2_gram17_run0 0 0 3 6 (145566186080326) true = box11133_2_gram17_right := by decide +kernel

private theorem box11133_2_gram18_run : box11133_2_gram17_left.bind (run row11133Orientation.signs 0 0x0) = box11133_2_gram17_left :=
  run_from_zero row11133Orientation.signs 0 box11133_2_gram17_left

private def box11133_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram17_left 0 0 3 4 (44586762362342) false).map Grid.toRows)
private def box11133_2_gram18_left : Option (Grid 12) := box11133_2_gram18_leftRows.map Grid.ofRows
private theorem box11133_2_gram18_left_eq : splitChild? row11133Orientation.signs box11133_2_gram17_left 0 0 3 4 (44586762362342) false = box11133_2_gram18_left := by decide +kernel

private def box11133_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram17_left 0 0 3 4 (44586762362342) true).map Grid.toRows)
private def box11133_2_gram18_right : Option (Grid 12) := box11133_2_gram18_rightRows.map Grid.ofRows
private theorem box11133_2_gram18_right_eq : splitChild? row11133Orientation.signs box11133_2_gram17_left 0 0 3 4 (44586762362342) true = box11133_2_gram18_right := by decide +kernel

private def box11133_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram18_left.bind (run row11133Orientation.signs 21 0xb2a5a342a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a57432a2b57263b243324032644031))).map Grid.toRows)
private def box11133_2_gram19_run0 : Option (Grid 12) := box11133_2_gram19_run0Rows.map Grid.ofRows
private theorem box11133_2_gram19_run0_eq : (box11133_2_gram18_left.bind (run row11133Orientation.signs 21 0xb2a5a342a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a57432a2b57263b243324032644031)) = box11133_2_gram19_run0 := by decide +kernel

private theorem box11133_2_gram19_run : box11133_2_gram18_left.bind (run row11133Orientation.signs 21 0xb2a5a342a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a57432a2b57263b243324032644031) = box11133_2_gram19_run0 :=
  box11133_2_gram19_run0_eq

private def box11133_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram19_run0 0 0 3 6 (127945523235962) false).map Grid.toRows)
private def box11133_2_gram19_left : Option (Grid 12) := box11133_2_gram19_leftRows.map Grid.ofRows
private theorem box11133_2_gram19_left_eq : splitChild? row11133Orientation.signs box11133_2_gram19_run0 0 0 3 6 (127945523235962) false = box11133_2_gram19_left := by decide +kernel

private def box11133_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_2_gram19_run0 0 0 3 6 (127945523235962) true).map Grid.toRows)
private def box11133_2_gram19_right : Option (Grid 12) := box11133_2_gram19_rightRows.map Grid.ofRows
private theorem box11133_2_gram19_right_eq : splitChild? row11133Orientation.signs box11133_2_gram19_run0 0 0 3 6 (127945523235962) true = box11133_2_gram19_right := by decide +kernel

private def box11133_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram19_left.bind (run row11133Orientation.signs 19 0x312032a993b8b398a397a2b521b4b183b943b24393b8b398b9a7b7429364746372638163b342))).map Grid.toRows)
private def box11133_2_gram20_run0 : Option (Grid 12) := box11133_2_gram20_run0Rows.map Grid.ofRows
private theorem box11133_2_gram20_run0_eq : (box11133_2_gram19_left.bind (run row11133Orientation.signs 19 0x312032a993b8b398a397a2b521b4b183b943b24393b8b398b9a7b7429364746372638163b342)) = box11133_2_gram20_run0 := by decide +kernel

private theorem box11133_2_gram20_run : box11133_2_gram19_left.bind (run row11133Orientation.signs 19 0x312032a993b8b398a397a2b521b4b183b943b24393b8b398b9a7b7429364746372638163b342) = box11133_2_gram20_run0 :=
  box11133_2_gram20_run0_eq

def box11133_2_gram20 : Tree 12 := .close 19 0x312032a993b8b398a397a2b521b4b183b943b24393b8b398b9a7b7429364746372638163b342
private theorem box11133_2_gram20_checked : box11133_2_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box11133_2_gram20_run (by decide +kernel)

private def box11133_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram19_right.bind (run row11133Orientation.signs 14 0xb2a7a2b5b2a57263a243b241b7212130a39793643264b1838163b342))).map Grid.toRows)
private def box11133_2_gram21_run0 : Option (Grid 12) := box11133_2_gram21_run0Rows.map Grid.ofRows
private theorem box11133_2_gram21_run0_eq : (box11133_2_gram19_right.bind (run row11133Orientation.signs 14 0xb2a7a2b5b2a57263a243b241b7212130a39793643264b1838163b342)) = box11133_2_gram21_run0 := by decide +kernel

private theorem box11133_2_gram21_run : box11133_2_gram19_right.bind (run row11133Orientation.signs 14 0xb2a7a2b5b2a57263a243b241b7212130a39793643264b1838163b342) = box11133_2_gram21_run0 :=
  box11133_2_gram21_run0_eq

def box11133_2_gram21 : Tree 12 := .close 14 0xb2a7a2b5b2a57263a243b241b7212130a39793643264b1838163b342
private theorem box11133_2_gram21_checked : box11133_2_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box11133_2_gram21_run (by decide +kernel)

def box11133_2_gram19 : Tree 12 := .split 21 0xb2a5a342a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b5b2a57432a2b57263b243324032644031 3 6 (127945523235962) box11133_2_gram20 box11133_2_gram21
private theorem box11133_2_gram19_checked : box11133_2_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box11133_2_gram19_run box11133_2_gram19_left_eq box11133_2_gram19_right_eq box11133_2_gram20_checked box11133_2_gram21_checked

private def box11133_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram18_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_2_gram22_run0 : Option (Grid 12) := box11133_2_gram22_run0Rows.map Grid.ofRows
private theorem box11133_2_gram22_run0_eq : (box11133_2_gram18_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_2_gram22_run0 := by decide +kernel

private theorem box11133_2_gram22_run : box11133_2_gram18_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_2_gram22_run0 :=
  box11133_2_gram22_run0_eq

def box11133_2_gram22 : Tree 12 := .close 3 0x432032644031
private theorem box11133_2_gram22_checked : box11133_2_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box11133_2_gram22_run (by decide +kernel)

def box11133_2_gram18 : Tree 12 := .split 0 0x0 3 4 (44586762362342) box11133_2_gram19 box11133_2_gram22
private theorem box11133_2_gram18_checked : box11133_2_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box11133_2_gram18_run box11133_2_gram18_left_eq box11133_2_gram18_right_eq box11133_2_gram19_checked box11133_2_gram22_checked

private def box11133_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram17_right.bind (run row11133Orientation.signs 29 0x75327261324121305320321053a7a397509793643264706390434362906250626032924132414031432142302130639493643264608391634362))).map Grid.toRows)
private def box11133_2_gram23_run0 : Option (Grid 12) := box11133_2_gram23_run0Rows.map Grid.ofRows
private theorem box11133_2_gram23_run0_eq : (box11133_2_gram17_right.bind (run row11133Orientation.signs 29 0x75327261324121305320321053a7a397509793643264706390434362906250626032924132414031432142302130639493643264608391634362)) = box11133_2_gram23_run0 := by decide +kernel

private theorem box11133_2_gram23_run : box11133_2_gram17_right.bind (run row11133Orientation.signs 29 0x75327261324121305320321053a7a397509793643264706390434362906250626032924132414031432142302130639493643264608391634362) = box11133_2_gram23_run0 :=
  box11133_2_gram23_run0_eq

def box11133_2_gram23 : Tree 12 := .close 29 0x75327261324121305320321053a7a397509793643264706390434362906250626032924132414031432142302130639493643264608391634362
private theorem box11133_2_gram23_checked : box11133_2_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11133_2_gram23_run (by decide +kernel)

def box11133_2_gram17 : Tree 12 := .split 2 0x32404031 3 6 (145566186080326) box11133_2_gram18 box11133_2_gram23
private theorem box11133_2_gram17_checked : box11133_2_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box11133_2_gram17_run box11133_2_gram17_left_eq box11133_2_gram17_right_eq box11133_2_gram18_checked box11133_2_gram23_checked

private def box11133_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_2_gram16_right.bind (run row11133Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11133_2_gram24_run0 : Option (Grid 12) := box11133_2_gram24_run0Rows.map Grid.ofRows
private theorem box11133_2_gram24_run0_eq : (box11133_2_gram16_right.bind (run row11133Orientation.signs 2 0x31203264)) = box11133_2_gram24_run0 := by decide +kernel

private theorem box11133_2_gram24_run : box11133_2_gram16_right.bind (run row11133Orientation.signs 2 0x31203264) = box11133_2_gram24_run0 :=
  box11133_2_gram24_run0_eq

def box11133_2_gram24 : Tree 12 := .close 2 0x31203264
private theorem box11133_2_gram24_checked : box11133_2_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box11133_2_gram24_run (by decide +kernel)

def box11133_2_gram16 : Tree 12 := .split 1 0x4362 3 4 (73419994800799) box11133_2_gram17 box11133_2_gram24
private theorem box11133_2_gram16_checked : box11133_2_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_2_gram16_run box11133_2_gram16_left_eq box11133_2_gram16_right_eq box11133_2_gram17_checked box11133_2_gram24_checked

def box11133_2_gram0 : Tree 12 := .split 7 0xb2a5a2b5b2a5a2b53210214095a7 3 6 (110324860391599) box11133_2_gram1 box11133_2_gram16
private theorem box11133_2_gram0_checked : box11133_2_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_2_start = true :=
  Tree.checkToFrom_split_eq box11133_2_gram0_run box11133_2_gram0_left_eq box11133_2_gram0_right_eq box11133_2_gram1_checked box11133_2_gram16_checked

def box11133_2 : CoherenceTree 12 := .box box11133_2_gram0

theorem box11133_2_checked : box11133_2.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11133_2_gram0)
    box11133_2_start_eq box11133_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
