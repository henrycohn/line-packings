module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box5382_11_start : Option (Grid 12) := box5382_11_startRows.map Grid.ofRows
private theorem box5382_11_start_eq : (some (angleStart row5382Pattern row5382Cuts (207851678114774, 208221114021707))) = box5382_11_start := by decide +kernel

private def box5382_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_start.bind (run row5382Orientation.signs 8 0x326121303210326121303210a29532612130321051636572326121303210))).map Grid.toRows)
private def box5382_11_gram0_run0 : Option (Grid 12) := box5382_11_gram0_run0Rows.map Grid.ofRows
private theorem box5382_11_gram0_run0_eq : (box5382_11_start.bind (run row5382Orientation.signs 8 0x326121303210326121303210a29532612130321051636572326121303210)) = box5382_11_gram0_run0 := by decide +kernel

private def box5382_11_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram0_run0.bind (run row5382Orientation.signs 7 0x326121303210326121303210a295))).map Grid.toRows)
private def box5382_11_gram0_run8 : Option (Grid 12) := box5382_11_gram0_run8Rows.map Grid.ofRows
private theorem box5382_11_gram0_run8_eq : (box5382_11_gram0_run0.bind (run row5382Orientation.signs 7 0x326121303210326121303210a295)) = box5382_11_gram0_run8 := by decide +kernel

private theorem box5382_11_gram0_run : box5382_11_start.bind (run row5382Orientation.signs 15 0x326121303210326121303210a29532612130321051636572326121303210) = box5382_11_gram0_run8 :=
  run_from_eq row5382Orientation.signs 8 7 0x326121303210326121303210a29532612130321051636572326121303210 box5382_11_gram0_run0_eq (box5382_11_gram0_run8_eq)

private def box5382_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram0_run8 0 0 5 6 (113624103092562) false).map Grid.toRows)
private def box5382_11_gram0_left : Option (Grid 12) := box5382_11_gram0_leftRows.map Grid.ofRows
private theorem box5382_11_gram0_left_eq : splitChild? row5382Orientation.signs box5382_11_gram0_run8 0 0 5 6 (113624103092562) false = box5382_11_gram0_left := by decide +kernel

private def box5382_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram0_run8 0 0 5 6 (113624103092562) true).map Grid.toRows)
private def box5382_11_gram0_right : Option (Grid 12) := box5382_11_gram0_rightRows.map Grid.ofRows
private theorem box5382_11_gram0_right_eq : splitChild? row5382Orientation.signs box5382_11_gram0_run8 0 0 5 6 (113624103092562) true = box5382_11_gram0_right := by decide +kernel

private def box5382_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram0_left.bind (run row5382Orientation.signs 8 0x9362603232102130326132102130321032612130321076b5326121303210))).map Grid.toRows)
private def box5382_11_gram1_run0 : Option (Grid 12) := box5382_11_gram1_run0Rows.map Grid.ofRows
private theorem box5382_11_gram1_run0_eq : (box5382_11_gram0_left.bind (run row5382Orientation.signs 8 0x9362603232102130326132102130321032612130321076b5326121303210)) = box5382_11_gram1_run0 := by decide +kernel

private def box5382_11_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram1_run0.bind (run row5382Orientation.signs 7 0x9362603232102130326132102130))).map Grid.toRows)
private def box5382_11_gram1_run8 : Option (Grid 12) := box5382_11_gram1_run8Rows.map Grid.ofRows
private theorem box5382_11_gram1_run8_eq : (box5382_11_gram1_run0.bind (run row5382Orientation.signs 7 0x9362603232102130326132102130)) = box5382_11_gram1_run8 := by decide +kernel

private theorem box5382_11_gram1_run : box5382_11_gram0_left.bind (run row5382Orientation.signs 15 0x9362603232102130326132102130321032612130321076b5326121303210) = box5382_11_gram1_run8 :=
  run_from_eq row5382Orientation.signs 8 7 0x9362603232102130326132102130321032612130321076b5326121303210 box5382_11_gram1_run0_eq (box5382_11_gram1_run8_eq)

private def box5382_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram1_run8 0 0 6 7 (104090887797905) false).map Grid.toRows)
private def box5382_11_gram1_left : Option (Grid 12) := box5382_11_gram1_leftRows.map Grid.ofRows
private theorem box5382_11_gram1_left_eq : splitChild? row5382Orientation.signs box5382_11_gram1_run8 0 0 6 7 (104090887797905) false = box5382_11_gram1_left := by decide +kernel

private def box5382_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram1_run8 0 0 6 7 (104090887797905) true).map Grid.toRows)
private def box5382_11_gram1_right : Option (Grid 12) := box5382_11_gram1_rightRows.map Grid.ofRows
private theorem box5382_11_gram1_right_eq : splitChild? row5382Orientation.signs box5382_11_gram1_run8 0 0 6 7 (104090887797905) true = box5382_11_gram1_right := by decide +kernel

private def box5382_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram1_left.bind (run row5382Orientation.signs 1 0x7163))).map Grid.toRows)
private def box5382_11_gram2_run0 : Option (Grid 12) := box5382_11_gram2_run0Rows.map Grid.ofRows
private theorem box5382_11_gram2_run0_eq : (box5382_11_gram1_left.bind (run row5382Orientation.signs 1 0x7163)) = box5382_11_gram2_run0 := by decide +kernel

private theorem box5382_11_gram2_run : box5382_11_gram1_left.bind (run row5382Orientation.signs 1 0x7163) = box5382_11_gram2_run0 :=
  box5382_11_gram2_run0_eq

private def box5382_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram2_run0 0 0 5 6 (69560036748830) false).map Grid.toRows)
private def box5382_11_gram2_left : Option (Grid 12) := box5382_11_gram2_leftRows.map Grid.ofRows
private theorem box5382_11_gram2_left_eq : splitChild? row5382Orientation.signs box5382_11_gram2_run0 0 0 5 6 (69560036748830) false = box5382_11_gram2_left := by decide +kernel

private def box5382_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram2_run0 0 0 5 6 (69560036748830) true).map Grid.toRows)
private def box5382_11_gram2_right : Option (Grid 12) := box5382_11_gram2_rightRows.map Grid.ofRows
private theorem box5382_11_gram2_right_eq : splitChild? row5382Orientation.signs box5382_11_gram2_run0 0 0 5 6 (69560036748830) true = box5382_11_gram2_right := by decide +kernel

private theorem box5382_11_gram3_run : box5382_11_gram2_left.bind (run row5382Orientation.signs 0 0x0) = box5382_11_gram2_left :=
  run_from_zero row5382Orientation.signs 0 box5382_11_gram2_left

private def box5382_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram2_left 0 0 6 7 (66857488360333) false).map Grid.toRows)
private def box5382_11_gram3_left : Option (Grid 12) := box5382_11_gram3_leftRows.map Grid.ofRows
private theorem box5382_11_gram3_left_eq : splitChild? row5382Orientation.signs box5382_11_gram2_left 0 0 6 7 (66857488360333) false = box5382_11_gram3_left := by decide +kernel

private def box5382_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram2_left 0 0 6 7 (66857488360333) true).map Grid.toRows)
private def box5382_11_gram3_right : Option (Grid 12) := box5382_11_gram3_rightRows.map Grid.ofRows
private theorem box5382_11_gram3_right_eq : splitChild? row5382Orientation.signs box5382_11_gram2_left 0 0 6 7 (66857488360333) true = box5382_11_gram3_right := by decide +kernel

private def box5382_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram3_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_11_gram4_run0 : Option (Grid 12) := box5382_11_gram4_run0Rows.map Grid.ofRows
private theorem box5382_11_gram4_run0_eq : (box5382_11_gram3_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_11_gram4_run0 := by decide +kernel

private theorem box5382_11_gram4_run : box5382_11_gram3_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_11_gram4_run0 :=
  box5382_11_gram4_run0_eq

def box5382_11_gram4 : Tree 12 := .close 2 0x20636072
private theorem box5382_11_gram4_checked : box5382_11_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_11_gram4_run (by decide +kernel)

private def box5382_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram3_right.bind (run row5382Orientation.signs 1 0x6072))).map Grid.toRows)
private def box5382_11_gram5_run0 : Option (Grid 12) := box5382_11_gram5_run0Rows.map Grid.ofRows
private theorem box5382_11_gram5_run0_eq : (box5382_11_gram3_right.bind (run row5382Orientation.signs 1 0x6072)) = box5382_11_gram5_run0 := by decide +kernel

private theorem box5382_11_gram5_run : box5382_11_gram3_right.bind (run row5382Orientation.signs 1 0x6072) = box5382_11_gram5_run0 :=
  box5382_11_gram5_run0_eq

private def box5382_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram5_run0 0 0 5 6 (47528003576964) false).map Grid.toRows)
private def box5382_11_gram5_left : Option (Grid 12) := box5382_11_gram5_leftRows.map Grid.ofRows
private theorem box5382_11_gram5_left_eq : splitChild? row5382Orientation.signs box5382_11_gram5_run0 0 0 5 6 (47528003576964) false = box5382_11_gram5_left := by decide +kernel

private def box5382_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram5_run0 0 0 5 6 (47528003576964) true).map Grid.toRows)
private def box5382_11_gram5_right : Option (Grid 12) := box5382_11_gram5_rightRows.map Grid.ofRows
private theorem box5382_11_gram5_right_eq : splitChild? row5382Orientation.signs box5382_11_gram5_run0 0 0 5 6 (47528003576964) true = box5382_11_gram5_right := by decide +kernel

private def box5382_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram5_left.bind (run row5382Orientation.signs 8 0x97639372973297ba92bab9a293623210b986b97598322130b9a73296937697a295a2a2b5b26597a6b675a675))).map Grid.toRows)
private def box5382_11_gram6_run0 : Option (Grid 12) := box5382_11_gram6_run0Rows.map Grid.ofRows
private theorem box5382_11_gram6_run0_eq : (box5382_11_gram5_left.bind (run row5382Orientation.signs 8 0x97639372973297ba92bab9a293623210b986b97598322130b9a73296937697a295a2a2b5b26597a6b675a675)) = box5382_11_gram6_run0 := by decide +kernel

private def box5382_11_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram6_run0.bind (run row5382Orientation.signs 8 0x97639372973297ba92bab9a293623210b986b97598322130b9a73296))).map Grid.toRows)
private def box5382_11_gram6_run8 : Option (Grid 12) := box5382_11_gram6_run8Rows.map Grid.ofRows
private theorem box5382_11_gram6_run8_eq : (box5382_11_gram6_run0.bind (run row5382Orientation.signs 8 0x97639372973297ba92bab9a293623210b986b97598322130b9a73296)) = box5382_11_gram6_run8 := by decide +kernel

private def box5382_11_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram6_run8.bind (run row5382Orientation.signs 6 0x97639372973297ba92bab9a2))).map Grid.toRows)
private def box5382_11_gram6_run16 : Option (Grid 12) := box5382_11_gram6_run16Rows.map Grid.ofRows
private theorem box5382_11_gram6_run16_eq : (box5382_11_gram6_run8.bind (run row5382Orientation.signs 6 0x97639372973297ba92bab9a2)) = box5382_11_gram6_run16 := by decide +kernel

private theorem box5382_11_gram6_run : box5382_11_gram5_left.bind (run row5382Orientation.signs 22 0x97639372973297ba92bab9a293623210b986b97598322130b9a73296937697a295a2a2b5b26597a6b675a675) = box5382_11_gram6_run16 :=
  run_from_eq row5382Orientation.signs 8 14 0x97639372973297ba92bab9a293623210b986b97598322130b9a73296937697a295a2a2b5b26597a6b675a675 box5382_11_gram6_run0_eq (run_from_eq row5382Orientation.signs 8 6 0x97639372973297ba92bab9a293623210b986b97598322130b9a73296 box5382_11_gram6_run8_eq (box5382_11_gram6_run16_eq))

def box5382_11_gram6 : Tree 12 := .close 22 0x97639372973297ba92bab9a293623210b986b97598322130b9a73296937697a295a2a2b5b26597a6b675a675
private theorem box5382_11_gram6_checked : box5382_11_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box5382_11_gram6_run (by decide +kernel)

private theorem box5382_11_gram7_run : box5382_11_gram5_right.bind (run row5382Orientation.signs 0 0x0) = box5382_11_gram5_right :=
  run_from_zero row5382Orientation.signs 0 box5382_11_gram5_right

private def box5382_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram5_right 0 0 6 7 (85474188079119) false).map Grid.toRows)
private def box5382_11_gram7_left : Option (Grid 12) := box5382_11_gram7_leftRows.map Grid.ofRows
private theorem box5382_11_gram7_left_eq : splitChild? row5382Orientation.signs box5382_11_gram5_right 0 0 6 7 (85474188079119) false = box5382_11_gram7_left := by decide +kernel

private def box5382_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram5_right 0 0 6 7 (85474188079119) true).map Grid.toRows)
private def box5382_11_gram7_right : Option (Grid 12) := box5382_11_gram7_rightRows.map Grid.ofRows
private theorem box5382_11_gram7_right_eq : splitChild? row5382Orientation.signs box5382_11_gram5_right 0 0 6 7 (85474188079119) true = box5382_11_gram7_right := by decide +kernel

private def box5382_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram7_left.bind (run row5382Orientation.signs 4 0x6573536232606072))).map Grid.toRows)
private def box5382_11_gram8_run0 : Option (Grid 12) := box5382_11_gram8_run0Rows.map Grid.ofRows
private theorem box5382_11_gram8_run0_eq : (box5382_11_gram7_left.bind (run row5382Orientation.signs 4 0x6573536232606072)) = box5382_11_gram8_run0 := by decide +kernel

private theorem box5382_11_gram8_run : box5382_11_gram7_left.bind (run row5382Orientation.signs 4 0x6573536232606072) = box5382_11_gram8_run0 :=
  box5382_11_gram8_run0_eq

def box5382_11_gram8 : Tree 12 := .close 4 0x6573536232606072
private theorem box5382_11_gram8_checked : box5382_11_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box5382_11_gram8_run (by decide +kernel)

private def box5382_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram7_right.bind (run row5382Orientation.signs 7 0x7653536232606072537672657063))).map Grid.toRows)
private def box5382_11_gram9_run0 : Option (Grid 12) := box5382_11_gram9_run0Rows.map Grid.ofRows
private theorem box5382_11_gram9_run0_eq : (box5382_11_gram7_right.bind (run row5382Orientation.signs 7 0x7653536232606072537672657063)) = box5382_11_gram9_run0 := by decide +kernel

private theorem box5382_11_gram9_run : box5382_11_gram7_right.bind (run row5382Orientation.signs 7 0x7653536232606072537672657063) = box5382_11_gram9_run0 :=
  box5382_11_gram9_run0_eq

def box5382_11_gram9 : Tree 12 := .close 7 0x7653536232606072537672657063
private theorem box5382_11_gram9_checked : box5382_11_gram9.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box5382_11_gram9_run (by decide +kernel)

def box5382_11_gram7 : Tree 12 := .split 0 0x0 6 7 (85474188079119) box5382_11_gram8 box5382_11_gram9
private theorem box5382_11_gram7_checked : box5382_11_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box5382_11_gram7_run box5382_11_gram7_left_eq box5382_11_gram7_right_eq box5382_11_gram8_checked box5382_11_gram9_checked

def box5382_11_gram5 : Tree 12 := .split 1 0x6072 5 6 (47528003576964) box5382_11_gram6 box5382_11_gram7
private theorem box5382_11_gram5_checked : box5382_11_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box5382_11_gram5_run box5382_11_gram5_left_eq box5382_11_gram5_right_eq box5382_11_gram6_checked box5382_11_gram7_checked

def box5382_11_gram3 : Tree 12 := .split 0 0x0 6 7 (66857488360333) box5382_11_gram4 box5382_11_gram5
private theorem box5382_11_gram3_checked : box5382_11_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_11_gram3_run box5382_11_gram3_left_eq box5382_11_gram3_right_eq box5382_11_gram4_checked box5382_11_gram5_checked

private def box5382_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram2_right.bind (run row5382Orientation.signs 2 0xb1525162))).map Grid.toRows)
private def box5382_11_gram10_run0 : Option (Grid 12) := box5382_11_gram10_run0Rows.map Grid.ofRows
private theorem box5382_11_gram10_run0_eq : (box5382_11_gram2_right.bind (run row5382Orientation.signs 2 0xb1525162)) = box5382_11_gram10_run0 := by decide +kernel

private theorem box5382_11_gram10_run : box5382_11_gram2_right.bind (run row5382Orientation.signs 2 0xb1525162) = box5382_11_gram10_run0 :=
  box5382_11_gram10_run0_eq

private def box5382_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram10_run0 0 0 6 7 (66857488360333) false).map Grid.toRows)
private def box5382_11_gram10_left : Option (Grid 12) := box5382_11_gram10_leftRows.map Grid.ofRows
private theorem box5382_11_gram10_left_eq : splitChild? row5382Orientation.signs box5382_11_gram10_run0 0 0 6 7 (66857488360333) false = box5382_11_gram10_left := by decide +kernel

private def box5382_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram10_run0 0 0 6 7 (66857488360333) true).map Grid.toRows)
private def box5382_11_gram10_right : Option (Grid 12) := box5382_11_gram10_rightRows.map Grid.ofRows
private theorem box5382_11_gram10_right_eq : splitChild? row5382Orientation.signs box5382_11_gram10_run0 0 0 6 7 (66857488360333) true = box5382_11_gram10_right := by decide +kernel

private def box5382_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram10_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_11_gram11_run0 : Option (Grid 12) := box5382_11_gram11_run0Rows.map Grid.ofRows
private theorem box5382_11_gram11_run0_eq : (box5382_11_gram10_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_11_gram11_run0 := by decide +kernel

private theorem box5382_11_gram11_run : box5382_11_gram10_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_11_gram11_run0 :=
  box5382_11_gram11_run0_eq

def box5382_11_gram11 : Tree 12 := .close 2 0x20636072
private theorem box5382_11_gram11_checked : box5382_11_gram11.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box5382_11_gram11_run (by decide +kernel)

private def box5382_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram10_right.bind (run row5382Orientation.signs 8 0xb1a2b062a052b2a5a295a15395615130b265a173b0735062a3b7b387a376b675a67560728762))).map Grid.toRows)
private def box5382_11_gram12_run0 : Option (Grid 12) := box5382_11_gram12_run0Rows.map Grid.ofRows
private theorem box5382_11_gram12_run0_eq : (box5382_11_gram10_right.bind (run row5382Orientation.signs 8 0xb1a2b062a052b2a5a295a15395615130b265a173b0735062a3b7b387a376b675a67560728762)) = box5382_11_gram12_run0 := by decide +kernel

private def box5382_11_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram12_run0.bind (run row5382Orientation.signs 8 0xb1a2b062a052b2a5a295a15395615130b265a173b073))).map Grid.toRows)
private def box5382_11_gram12_run8 : Option (Grid 12) := box5382_11_gram12_run8Rows.map Grid.ofRows
private theorem box5382_11_gram12_run8_eq : (box5382_11_gram12_run0.bind (run row5382Orientation.signs 8 0xb1a2b062a052b2a5a295a15395615130b265a173b073)) = box5382_11_gram12_run8 := by decide +kernel

private def box5382_11_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram12_run8.bind (run row5382Orientation.signs 3 0xb1a2b062a052))).map Grid.toRows)
private def box5382_11_gram12_run16 : Option (Grid 12) := box5382_11_gram12_run16Rows.map Grid.ofRows
private theorem box5382_11_gram12_run16_eq : (box5382_11_gram12_run8.bind (run row5382Orientation.signs 3 0xb1a2b062a052)) = box5382_11_gram12_run16 := by decide +kernel

private theorem box5382_11_gram12_run : box5382_11_gram10_right.bind (run row5382Orientation.signs 19 0xb1a2b062a052b2a5a295a15395615130b265a173b0735062a3b7b387a376b675a67560728762) = box5382_11_gram12_run16 :=
  run_from_eq row5382Orientation.signs 8 11 0xb1a2b062a052b2a5a295a15395615130b265a173b0735062a3b7b387a376b675a67560728762 box5382_11_gram12_run0_eq (run_from_eq row5382Orientation.signs 8 3 0xb1a2b062a052b2a5a295a15395615130b265a173b073 box5382_11_gram12_run8_eq (box5382_11_gram12_run16_eq))

private def box5382_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram12_run16 0 0 5 6 (91592069920696) false).map Grid.toRows)
private def box5382_11_gram12_left : Option (Grid 12) := box5382_11_gram12_leftRows.map Grid.ofRows
private theorem box5382_11_gram12_left_eq : splitChild? row5382Orientation.signs box5382_11_gram12_run16 0 0 5 6 (91592069920696) false = box5382_11_gram12_left := by decide +kernel

private def box5382_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram12_run16 0 0 5 6 (91592069920696) true).map Grid.toRows)
private def box5382_11_gram12_right : Option (Grid 12) := box5382_11_gram12_rightRows.map Grid.ofRows
private theorem box5382_11_gram12_right_eq : splitChild? row5382Orientation.signs box5382_11_gram12_run16 0 0 5 6 (91592069920696) true = box5382_11_gram12_right := by decide +kernel

private def box5382_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram12_left.bind (run row5382Orientation.signs 8 0x50a7a0b5a075b031b370b130a0b5b075b065))).map Grid.toRows)
private def box5382_11_gram13_run0 : Option (Grid 12) := box5382_11_gram13_run0Rows.map Grid.ofRows
private theorem box5382_11_gram13_run0_eq : (box5382_11_gram12_left.bind (run row5382Orientation.signs 8 0x50a7a0b5a075b031b370b130a0b5b075b065)) = box5382_11_gram13_run0 := by decide +kernel

private def box5382_11_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram13_run0.bind (run row5382Orientation.signs 1 0x50a7))).map Grid.toRows)
private def box5382_11_gram13_run8 : Option (Grid 12) := box5382_11_gram13_run8Rows.map Grid.ofRows
private theorem box5382_11_gram13_run8_eq : (box5382_11_gram13_run0.bind (run row5382Orientation.signs 1 0x50a7)) = box5382_11_gram13_run8 := by decide +kernel

private theorem box5382_11_gram13_run : box5382_11_gram12_left.bind (run row5382Orientation.signs 9 0x50a7a0b5a075b031b370b130a0b5b075b065) = box5382_11_gram13_run8 :=
  run_from_eq row5382Orientation.signs 8 1 0x50a7a0b5a075b031b370b130a0b5b075b065 box5382_11_gram13_run0_eq (box5382_11_gram13_run8_eq)

def box5382_11_gram13 : Tree 12 := .close 9 0x50a7a0b5a075b031b370b130a0b5b075b065
private theorem box5382_11_gram13_checked : box5382_11_gram13.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box5382_11_gram13_run (by decide +kernel)

private def box5382_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram12_right.bind (run row5382Orientation.signs 8 0xb730b310b387b1a6a176a6b5b675b0758765a15351625062))).map Grid.toRows)
private def box5382_11_gram14_run0 : Option (Grid 12) := box5382_11_gram14_run0Rows.map Grid.ofRows
private theorem box5382_11_gram14_run0_eq : (box5382_11_gram12_right.bind (run row5382Orientation.signs 8 0xb730b310b387b1a6a176a6b5b675b0758765a15351625062)) = box5382_11_gram14_run0 := by decide +kernel

private def box5382_11_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram14_run0.bind (run row5382Orientation.signs 4 0xb730b310b387b1a6))).map Grid.toRows)
private def box5382_11_gram14_run8 : Option (Grid 12) := box5382_11_gram14_run8Rows.map Grid.ofRows
private theorem box5382_11_gram14_run8_eq : (box5382_11_gram14_run0.bind (run row5382Orientation.signs 4 0xb730b310b387b1a6)) = box5382_11_gram14_run8 := by decide +kernel

private theorem box5382_11_gram14_run : box5382_11_gram12_right.bind (run row5382Orientation.signs 12 0xb730b310b387b1a6a176a6b5b675b0758765a15351625062) = box5382_11_gram14_run8 :=
  run_from_eq row5382Orientation.signs 8 4 0xb730b310b387b1a6a176a6b5b675b0758765a15351625062 box5382_11_gram14_run0_eq (box5382_11_gram14_run8_eq)

def box5382_11_gram14 : Tree 12 := .close 12 0xb730b310b387b1a6a176a6b5b675b0758765a15351625062
private theorem box5382_11_gram14_checked : box5382_11_gram14.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box5382_11_gram14_run (by decide +kernel)

def box5382_11_gram12 : Tree 12 := .split 19 0xb1a2b062a052b2a5a295a15395615130b265a173b0735062a3b7b387a376b675a67560728762 5 6 (91592069920696) box5382_11_gram13 box5382_11_gram14
private theorem box5382_11_gram12_checked : box5382_11_gram12.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box5382_11_gram12_run box5382_11_gram12_left_eq box5382_11_gram12_right_eq box5382_11_gram13_checked box5382_11_gram14_checked

def box5382_11_gram10 : Tree 12 := .split 2 0xb1525162 6 7 (66857488360333) box5382_11_gram11 box5382_11_gram12
private theorem box5382_11_gram10_checked : box5382_11_gram10.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box5382_11_gram10_run box5382_11_gram10_left_eq box5382_11_gram10_right_eq box5382_11_gram11_checked box5382_11_gram12_checked

def box5382_11_gram2 : Tree 12 := .split 1 0x7163 5 6 (69560036748830) box5382_11_gram3 box5382_11_gram10
private theorem box5382_11_gram2_checked : box5382_11_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_11_gram2_run box5382_11_gram2_left_eq box5382_11_gram2_right_eq box5382_11_gram3_checked box5382_11_gram10_checked

private def box5382_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram1_right.bind (run row5382Orientation.signs 7 0xb183a673a3b7b6a7b38770638762))).map Grid.toRows)
private def box5382_11_gram15_run0 : Option (Grid 12) := box5382_11_gram15_run0Rows.map Grid.ofRows
private theorem box5382_11_gram15_run0_eq : (box5382_11_gram1_right.bind (run row5382Orientation.signs 7 0xb183a673a3b7b6a7b38770638762)) = box5382_11_gram15_run0 := by decide +kernel

private theorem box5382_11_gram15_run : box5382_11_gram1_right.bind (run row5382Orientation.signs 7 0xb183a673a3b7b6a7b38770638762) = box5382_11_gram15_run0 :=
  box5382_11_gram15_run0_eq

private def box5382_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram15_run0 0 0 5 6 (68406361157384) false).map Grid.toRows)
private def box5382_11_gram15_left : Option (Grid 12) := box5382_11_gram15_leftRows.map Grid.ofRows
private theorem box5382_11_gram15_left_eq : splitChild? row5382Orientation.signs box5382_11_gram15_run0 0 0 5 6 (68406361157384) false = box5382_11_gram15_left := by decide +kernel

private def box5382_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram15_run0 0 0 5 6 (68406361157384) true).map Grid.toRows)
private def box5382_11_gram15_right : Option (Grid 12) := box5382_11_gram15_rightRows.map Grid.ofRows
private theorem box5382_11_gram15_right_eq : splitChild? row5382Orientation.signs box5382_11_gram15_run0 0 0 5 6 (68406361157384) true = box5382_11_gram15_right := by decide +kernel

private def box5382_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram15_left.bind (run row5382Orientation.signs 2 0x76b5b675))).map Grid.toRows)
private def box5382_11_gram16_run0 : Option (Grid 12) := box5382_11_gram16_run0Rows.map Grid.ofRows
private theorem box5382_11_gram16_run0_eq : (box5382_11_gram15_left.bind (run row5382Orientation.signs 2 0x76b5b675)) = box5382_11_gram16_run0 := by decide +kernel

private theorem box5382_11_gram16_run : box5382_11_gram15_left.bind (run row5382Orientation.signs 2 0x76b5b675) = box5382_11_gram16_run0 :=
  box5382_11_gram16_run0_eq

private def box5382_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram16_run0 0 0 6 7 (134141108415222) false).map Grid.toRows)
private def box5382_11_gram16_left : Option (Grid 12) := box5382_11_gram16_leftRows.map Grid.ofRows
private theorem box5382_11_gram16_left_eq : splitChild? row5382Orientation.signs box5382_11_gram16_run0 0 0 6 7 (134141108415222) false = box5382_11_gram16_left := by decide +kernel

private def box5382_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram16_run0 0 0 6 7 (134141108415222) true).map Grid.toRows)
private def box5382_11_gram16_right : Option (Grid 12) := box5382_11_gram16_rightRows.map Grid.ofRows
private theorem box5382_11_gram16_right_eq : splitChild? row5382Orientation.signs box5382_11_gram16_run0 0 0 6 7 (134141108415222) true = box5382_11_gram16_right := by decide +kernel

private theorem box5382_11_gram17_run : box5382_11_gram16_left.bind (run row5382Orientation.signs 0 0x0) = box5382_11_gram16_left :=
  run_from_zero row5382Orientation.signs 0 box5382_11_gram16_left

private def box5382_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram16_left 0 0 5 6 (46951165781241) false).map Grid.toRows)
private def box5382_11_gram17_left : Option (Grid 12) := box5382_11_gram17_leftRows.map Grid.ofRows
private theorem box5382_11_gram17_left_eq : splitChild? row5382Orientation.signs box5382_11_gram16_left 0 0 5 6 (46951165781241) false = box5382_11_gram17_left := by decide +kernel

private def box5382_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram16_left 0 0 5 6 (46951165781241) true).map Grid.toRows)
private def box5382_11_gram17_right : Option (Grid 12) := box5382_11_gram17_rightRows.map Grid.ofRows
private theorem box5382_11_gram17_right_eq : splitChild? row5382Orientation.signs box5382_11_gram16_left 0 0 5 6 (46951165781241) true = box5382_11_gram17_right := by decide +kernel

private def box5382_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram17_left.bind (run row5382Orientation.signs 2 0xa2b5b265))).map Grid.toRows)
private def box5382_11_gram18_run0 : Option (Grid 12) := box5382_11_gram18_run0Rows.map Grid.ofRows
private theorem box5382_11_gram18_run0_eq : (box5382_11_gram17_left.bind (run row5382Orientation.signs 2 0xa2b5b265)) = box5382_11_gram18_run0 := by decide +kernel

private theorem box5382_11_gram18_run : box5382_11_gram17_left.bind (run row5382Orientation.signs 2 0xa2b5b265) = box5382_11_gram18_run0 :=
  box5382_11_gram18_run0_eq

private def box5382_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram18_run0 0 0 6 7 (119115998106563) false).map Grid.toRows)
private def box5382_11_gram18_left : Option (Grid 12) := box5382_11_gram18_leftRows.map Grid.ofRows
private theorem box5382_11_gram18_left_eq : splitChild? row5382Orientation.signs box5382_11_gram18_run0 0 0 6 7 (119115998106563) false = box5382_11_gram18_left := by decide +kernel

private def box5382_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_11_gram18_run0 0 0 6 7 (119115998106563) true).map Grid.toRows)
private def box5382_11_gram18_right : Option (Grid 12) := box5382_11_gram18_rightRows.map Grid.ofRows
private theorem box5382_11_gram18_right_eq : splitChild? row5382Orientation.signs box5382_11_gram18_run0 0 0 6 7 (119115998106563) true = box5382_11_gram18_right := by decide +kernel

private def box5382_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram18_left.bind (run row5382Orientation.signs 8 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832913221303296b9869376a2b5b26597a29832b3a797a693a6a3768276b675a675))).map Grid.toRows)
private def box5382_11_gram19_run0 : Option (Grid 12) := box5382_11_gram19_run0Rows.map Grid.ofRows
private theorem box5382_11_gram19_run0_eq : (box5382_11_gram18_left.bind (run row5382Orientation.signs 8 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832913221303296b9869376a2b5b26597a29832b3a797a693a6a3768276b675a675)) = box5382_11_gram19_run0 := by decide +kernel

private def box5382_11_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram19_run0.bind (run row5382Orientation.signs 8 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832913221303296b9869376a2b5b26597a2))).map Grid.toRows)
private def box5382_11_gram19_run8 : Option (Grid 12) := box5382_11_gram19_run8Rows.map Grid.ofRows
private theorem box5382_11_gram19_run8_eq : (box5382_11_gram19_run0.bind (run row5382Orientation.signs 8 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832913221303296b9869376a2b5b26597a2)) = box5382_11_gram19_run8 := by decide +kernel

private def box5382_11_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram19_run8.bind (run row5382Orientation.signs 8 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832))).map Grid.toRows)
private def box5382_11_gram19_run16 : Option (Grid 12) := box5382_11_gram19_run16Rows.map Grid.ofRows
private theorem box5382_11_gram19_run16_eq : (box5382_11_gram19_run8.bind (run row5382Orientation.signs 8 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832)) = box5382_11_gram19_run16 := by decide +kernel

private def box5382_11_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram19_run16.bind (run row5382Orientation.signs 8 0x93212130321092ba93763276a2b5b2759184))).map Grid.toRows)
private def box5382_11_gram19_run24 : Option (Grid 12) := box5382_11_gram19_run24Rows.map Grid.ofRows
private theorem box5382_11_gram19_run24_eq : (box5382_11_gram19_run16.bind (run row5382Orientation.signs 8 0x93212130321092ba93763276a2b5b2759184)) = box5382_11_gram19_run24 := by decide +kernel

private def box5382_11_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram19_run24.bind (run row5382Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5382_11_gram19_run32 : Option (Grid 12) := box5382_11_gram19_run32Rows.map Grid.ofRows
private theorem box5382_11_gram19_run32_eq : (box5382_11_gram19_run24.bind (run row5382Orientation.signs 1 0x9321)) = box5382_11_gram19_run32 := by decide +kernel

private theorem box5382_11_gram19_run : box5382_11_gram18_left.bind (run row5382Orientation.signs 33 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832913221303296b9869376a2b5b26597a29832b3a797a693a6a3768276b675a675) = box5382_11_gram19_run32 :=
  run_from_eq row5382Orientation.signs 8 25 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832913221303296b9869376a2b5b26597a29832b3a797a693a6a3768276b675a675 box5382_11_gram19_run0_eq (run_from_eq row5382Orientation.signs 8 17 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832913221303296b9869376a2b5b26597a2 box5382_11_gram19_run8_eq (run_from_eq row5382Orientation.signs 8 9 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832 box5382_11_gram19_run16_eq (run_from_eq row5382Orientation.signs 8 1 0x93212130321092ba93763276a2b5b2759184 box5382_11_gram19_run24_eq (box5382_11_gram19_run32_eq))))

def box5382_11_gram19 : Tree 12 := .close 33 0x93212130321092ba93763276a2b5b2759184b9a3b9739763726397a2936281629832913221303296b9869376a2b5b26597a29832b3a797a693a6a3768276b675a675
private theorem box5382_11_gram19_checked : box5382_11_gram19.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box5382_11_gram19_run (by decide +kernel)

private def box5382_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram18_right.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a79184976393628162983221303296937697a595a797a653768276a6759763))).map Grid.toRows)
private def box5382_11_gram20_run0 : Option (Grid 12) := box5382_11_gram20_run0Rows.map Grid.ofRows
private theorem box5382_11_gram20_run0_eq : (box5382_11_gram18_right.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a79184976393628162983221303296937697a595a797a653768276a6759763)) = box5382_11_gram20_run0 := by decide +kernel

private def box5382_11_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram20_run0.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a79184976393628162983221303296))).map Grid.toRows)
private def box5382_11_gram20_run8 : Option (Grid 12) := box5382_11_gram20_run8Rows.map Grid.ofRows
private theorem box5382_11_gram20_run8_eq : (box5382_11_gram20_run0.bind (run row5382Orientation.signs 8 0x97a59763953293212130321095a79184976393628162983221303296)) = box5382_11_gram20_run8 := by decide +kernel

private def box5382_11_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram20_run8.bind (run row5382Orientation.signs 6 0x97a597639532932121303210))).map Grid.toRows)
private def box5382_11_gram20_run16 : Option (Grid 12) := box5382_11_gram20_run16Rows.map Grid.ofRows
private theorem box5382_11_gram20_run16_eq : (box5382_11_gram20_run8.bind (run row5382Orientation.signs 6 0x97a597639532932121303210)) = box5382_11_gram20_run16 := by decide +kernel

private theorem box5382_11_gram20_run : box5382_11_gram18_right.bind (run row5382Orientation.signs 22 0x97a59763953293212130321095a79184976393628162983221303296937697a595a797a653768276a6759763) = box5382_11_gram20_run16 :=
  run_from_eq row5382Orientation.signs 8 14 0x97a59763953293212130321095a79184976393628162983221303296937697a595a797a653768276a6759763 box5382_11_gram20_run0_eq (run_from_eq row5382Orientation.signs 8 6 0x97a59763953293212130321095a79184976393628162983221303296 box5382_11_gram20_run8_eq (box5382_11_gram20_run16_eq))

def box5382_11_gram20 : Tree 12 := .close 22 0x97a59763953293212130321095a79184976393628162983221303296937697a595a797a653768276a6759763
private theorem box5382_11_gram20_checked : box5382_11_gram20.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box5382_11_gram20_run (by decide +kernel)

def box5382_11_gram18 : Tree 12 := .split 2 0xa2b5b265 6 7 (119115998106563) box5382_11_gram19 box5382_11_gram20
private theorem box5382_11_gram18_checked : box5382_11_gram18.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box5382_11_gram18_run box5382_11_gram18_left_eq box5382_11_gram18_right_eq box5382_11_gram19_checked box5382_11_gram20_checked

private def box5382_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram17_right.bind (run row5382Orientation.signs 8 0x31505130512053b750b7b031b370b130b3a7a376b075b07370635062605250b7b065b073b162b062b675a675b2655062))).map Grid.toRows)
private def box5382_11_gram21_run0 : Option (Grid 12) := box5382_11_gram21_run0Rows.map Grid.ofRows
private theorem box5382_11_gram21_run0_eq : (box5382_11_gram17_right.bind (run row5382Orientation.signs 8 0x31505130512053b750b7b031b370b130b3a7a376b075b07370635062605250b7b065b073b162b062b675a675b2655062)) = box5382_11_gram21_run0 := by decide +kernel

private def box5382_11_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram21_run0.bind (run row5382Orientation.signs 8 0x31505130512053b750b7b031b370b130b3a7a376b075b07370635062605250b7))).map Grid.toRows)
private def box5382_11_gram21_run8 : Option (Grid 12) := box5382_11_gram21_run8Rows.map Grid.ofRows
private theorem box5382_11_gram21_run8_eq : (box5382_11_gram21_run0.bind (run row5382Orientation.signs 8 0x31505130512053b750b7b031b370b130b3a7a376b075b07370635062605250b7)) = box5382_11_gram21_run8 := by decide +kernel

private def box5382_11_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram21_run8.bind (run row5382Orientation.signs 8 0x31505130512053b750b7b031b370b130))).map Grid.toRows)
private def box5382_11_gram21_run16 : Option (Grid 12) := box5382_11_gram21_run16Rows.map Grid.ofRows
private theorem box5382_11_gram21_run16_eq : (box5382_11_gram21_run8.bind (run row5382Orientation.signs 8 0x31505130512053b750b7b031b370b130)) = box5382_11_gram21_run16 := by decide +kernel

private theorem box5382_11_gram21_run : box5382_11_gram17_right.bind (run row5382Orientation.signs 24 0x31505130512053b750b7b031b370b130b3a7a376b075b07370635062605250b7b065b073b162b062b675a675b2655062) = box5382_11_gram21_run16 :=
  run_from_eq row5382Orientation.signs 8 16 0x31505130512053b750b7b031b370b130b3a7a376b075b07370635062605250b7b065b073b162b062b675a675b2655062 box5382_11_gram21_run0_eq (run_from_eq row5382Orientation.signs 8 8 0x31505130512053b750b7b031b370b130b3a7a376b075b07370635062605250b7 box5382_11_gram21_run8_eq (box5382_11_gram21_run16_eq))

def box5382_11_gram21 : Tree 12 := .close 24 0x31505130512053b750b7b031b370b130b3a7a376b075b07370635062605250b7b065b073b162b062b675a675b2655062
private theorem box5382_11_gram21_checked : box5382_11_gram21.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box5382_11_gram21_run (by decide +kernel)

def box5382_11_gram17 : Tree 12 := .split 0 0x0 5 6 (46951165781241) box5382_11_gram18 box5382_11_gram21
private theorem box5382_11_gram17_checked : box5382_11_gram17.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box5382_11_gram17_run box5382_11_gram17_left_eq box5382_11_gram17_right_eq box5382_11_gram18_checked box5382_11_gram21_checked

private def box5382_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram16_right.bind (run row5382Orientation.signs 8 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b785b7a3b7b6a765a7b38797a693a632968576a37693768276a6b5b675a6738762))).map Grid.toRows)
private def box5382_11_gram22_run0 : Option (Grid 12) := box5382_11_gram22_run0Rows.map Grid.ofRows
private theorem box5382_11_gram22_run0_eq : (box5382_11_gram16_right.bind (run row5382Orientation.signs 8 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b785b7a3b7b6a765a7b38797a693a632968576a37693768276a6b5b675a6738762)) = box5382_11_gram22_run0 := by decide +kernel

private def box5382_11_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram22_run0.bind (run row5382Orientation.signs 8 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b785b7a3b7b6a765a7b38797a693a63296))).map Grid.toRows)
private def box5382_11_gram22_run8 : Option (Grid 12) := box5382_11_gram22_run8Rows.map Grid.ofRows
private theorem box5382_11_gram22_run8_eq : (box5382_11_gram22_run0.bind (run row5382Orientation.signs 8 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b785b7a3b7b6a765a7b38797a693a63296)) = box5382_11_gram22_run8 := by decide +kernel

private def box5382_11_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram22_run8.bind (run row5382Orientation.signs 8 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b7))).map Grid.toRows)
private def box5382_11_gram22_run16 : Option (Grid 12) := box5382_11_gram22_run16Rows.map Grid.ofRows
private theorem box5382_11_gram22_run16_eq : (box5382_11_gram22_run8.bind (run row5382Orientation.signs 8 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b7)) = box5382_11_gram22_run16 := by decide +kernel

private def box5382_11_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram22_run16.bind (run row5382Orientation.signs 8 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5))).map Grid.toRows)
private def box5382_11_gram22_run24 : Option (Grid 12) := box5382_11_gram22_run24Rows.map Grid.ofRows
private theorem box5382_11_gram22_run24_eq : (box5382_11_gram22_run16.bind (run row5382Orientation.signs 8 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5)) = box5382_11_gram22_run24 := by decide +kernel

private def box5382_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram22_run24.bind (run row5382Orientation.signs 8 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6))).map Grid.toRows)
private def box5382_11_gram22_run32 : Option (Grid 12) := box5382_11_gram22_run32Rows.map Grid.ofRows
private theorem box5382_11_gram22_run32_eq : (box5382_11_gram22_run24.bind (run row5382Orientation.signs 8 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6)) = box5382_11_gram22_run32 := by decide +kernel

private def box5382_11_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram22_run32.bind (run row5382Orientation.signs 7 0xa893a87387639352835285329321))).map Grid.toRows)
private def box5382_11_gram22_run40 : Option (Grid 12) := box5382_11_gram22_run40Rows.map Grid.ofRows
private theorem box5382_11_gram22_run40_eq : (box5382_11_gram22_run32.bind (run row5382Orientation.signs 7 0xa893a87387639352835285329321)) = box5382_11_gram22_run40 := by decide +kernel

private theorem box5382_11_gram22_run : box5382_11_gram16_right.bind (run row5382Orientation.signs 47 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b785b7a3b7b6a765a7b38797a693a632968576a37693768276a6b5b675a6738762) = box5382_11_gram22_run40 :=
  run_from_eq row5382Orientation.signs 8 39 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b785b7a3b7b6a765a7b38797a693a632968576a37693768276a6b5b675a6738762 box5382_11_gram22_run0_eq (run_from_eq row5382Orientation.signs 8 31 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b785b7a3b7b6a765a7b38797a693a63296 box5382_11_gram22_run8_eq (run_from_eq row5382Orientation.signs 8 23 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b7 box5382_11_gram22_run16_eq (run_from_eq row5382Orientation.signs 8 15 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5 box5382_11_gram22_run24_eq (run_from_eq row5382Orientation.signs 8 7 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6 box5382_11_gram22_run32_eq (box5382_11_gram22_run40_eq)))))

def box5382_11_gram22 : Tree 12 := .close 47 0xa893a873876393528352853293212130321085ba53b795a7b3a7b38797a6a8963296a3769376a8b587b5a6b576b5a8759184a6739763816298322130a8b785b7a3b7b6a765a7b38797a693a632968576a37693768276a6b5b675a6738762
private theorem box5382_11_gram22_checked : box5382_11_gram22.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box5382_11_gram22_run (by decide +kernel)

def box5382_11_gram16 : Tree 12 := .split 2 0x76b5b675 6 7 (134141108415222) box5382_11_gram17 box5382_11_gram22
private theorem box5382_11_gram16_checked : box5382_11_gram16.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box5382_11_gram16_run box5382_11_gram16_left_eq box5382_11_gram16_right_eq box5382_11_gram17_checked box5382_11_gram22_checked

private def box5382_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram15_right.bind (run row5382Orientation.signs 8 0xb310b3a7b38787b5b075b07370636053b162b06265a753a78576a376a6b576b5b675b2655062))).map Grid.toRows)
private def box5382_11_gram23_run0 : Option (Grid 12) := box5382_11_gram23_run0Rows.map Grid.ofRows
private theorem box5382_11_gram23_run0_eq : (box5382_11_gram15_right.bind (run row5382Orientation.signs 8 0xb310b3a7b38787b5b075b07370636053b162b06265a753a78576a376a6b576b5b675b2655062)) = box5382_11_gram23_run0 := by decide +kernel

private def box5382_11_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram23_run0.bind (run row5382Orientation.signs 8 0xb310b3a7b38787b5b075b07370636053b162b06265a7))).map Grid.toRows)
private def box5382_11_gram23_run8 : Option (Grid 12) := box5382_11_gram23_run8Rows.map Grid.ofRows
private theorem box5382_11_gram23_run8_eq : (box5382_11_gram23_run0.bind (run row5382Orientation.signs 8 0xb310b3a7b38787b5b075b07370636053b162b06265a7)) = box5382_11_gram23_run8 := by decide +kernel

private def box5382_11_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram23_run8.bind (run row5382Orientation.signs 3 0xb310b3a7b387))).map Grid.toRows)
private def box5382_11_gram23_run16 : Option (Grid 12) := box5382_11_gram23_run16Rows.map Grid.ofRows
private theorem box5382_11_gram23_run16_eq : (box5382_11_gram23_run8.bind (run row5382Orientation.signs 3 0xb310b3a7b387)) = box5382_11_gram23_run16 := by decide +kernel

private theorem box5382_11_gram23_run : box5382_11_gram15_right.bind (run row5382Orientation.signs 19 0xb310b3a7b38787b5b075b07370636053b162b06265a753a78576a376a6b576b5b675b2655062) = box5382_11_gram23_run16 :=
  run_from_eq row5382Orientation.signs 8 11 0xb310b3a7b38787b5b075b07370636053b162b06265a753a78576a376a6b576b5b675b2655062 box5382_11_gram23_run0_eq (run_from_eq row5382Orientation.signs 8 3 0xb310b3a7b38787b5b075b07370636053b162b06265a7 box5382_11_gram23_run8_eq (box5382_11_gram23_run16_eq))

def box5382_11_gram23 : Tree 12 := .close 19 0xb310b3a7b38787b5b075b07370636053b162b06265a753a78576a376a6b576b5b675b2655062
private theorem box5382_11_gram23_checked : box5382_11_gram23.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box5382_11_gram23_run (by decide +kernel)

def box5382_11_gram15 : Tree 12 := .split 7 0xb183a673a3b7b6a7b38770638762 5 6 (68406361157384) box5382_11_gram16 box5382_11_gram23
private theorem box5382_11_gram15_checked : box5382_11_gram15.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box5382_11_gram15_run box5382_11_gram15_left_eq box5382_11_gram15_right_eq box5382_11_gram16_checked box5382_11_gram23_checked

def box5382_11_gram1 : Tree 12 := .split 15 0x9362603232102130326132102130321032612130321076b5326121303210 6 7 (104090887797905) box5382_11_gram2 box5382_11_gram15
private theorem box5382_11_gram1_checked : box5382_11_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_11_gram1_run box5382_11_gram1_left_eq box5382_11_gram1_right_eq box5382_11_gram2_checked box5382_11_gram15_checked

private def box5382_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram0_right.bind (run row5382Orientation.signs 8 0xa095a075907590635062a052603265919561321097a5a295936591659563516250626052603221303210))).map Grid.toRows)
private def box5382_11_gram24_run0 : Option (Grid 12) := box5382_11_gram24_run0Rows.map Grid.ofRows
private theorem box5382_11_gram24_run0_eq : (box5382_11_gram0_right.bind (run row5382Orientation.signs 8 0xa095a075907590635062a052603265919561321097a5a295936591659563516250626052603221303210)) = box5382_11_gram24_run0 := by decide +kernel

private def box5382_11_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram24_run0.bind (run row5382Orientation.signs 8 0xa095a075907590635062a052603265919561321097a5a2959365))).map Grid.toRows)
private def box5382_11_gram24_run8 : Option (Grid 12) := box5382_11_gram24_run8Rows.map Grid.ofRows
private theorem box5382_11_gram24_run8_eq : (box5382_11_gram24_run0.bind (run row5382Orientation.signs 8 0xa095a075907590635062a052603265919561321097a5a2959365)) = box5382_11_gram24_run8 := by decide +kernel

private def box5382_11_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_11_gram24_run8.bind (run row5382Orientation.signs 5 0xa095a075907590635062))).map Grid.toRows)
private def box5382_11_gram24_run16 : Option (Grid 12) := box5382_11_gram24_run16Rows.map Grid.ofRows
private theorem box5382_11_gram24_run16_eq : (box5382_11_gram24_run8.bind (run row5382Orientation.signs 5 0xa095a075907590635062)) = box5382_11_gram24_run16 := by decide +kernel

private theorem box5382_11_gram24_run : box5382_11_gram0_right.bind (run row5382Orientation.signs 21 0xa095a075907590635062a052603265919561321097a5a295936591659563516250626052603221303210) = box5382_11_gram24_run16 :=
  run_from_eq row5382Orientation.signs 8 13 0xa095a075907590635062a052603265919561321097a5a295936591659563516250626052603221303210 box5382_11_gram24_run0_eq (run_from_eq row5382Orientation.signs 8 5 0xa095a075907590635062a052603265919561321097a5a2959365 box5382_11_gram24_run8_eq (box5382_11_gram24_run16_eq))

def box5382_11_gram24 : Tree 12 := .close 21 0xa095a075907590635062a052603265919561321097a5a295936591659563516250626052603221303210
private theorem box5382_11_gram24_checked : box5382_11_gram24.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_11_gram24_run (by decide +kernel)

def box5382_11_gram0 : Tree 12 := .split 15 0x326121303210326121303210a29532612130321051636572326121303210 5 6 (113624103092562) box5382_11_gram1 box5382_11_gram24
private theorem box5382_11_gram0_checked : box5382_11_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_11_start = true :=
  Tree.checkToFrom_split_eq box5382_11_gram0_run box5382_11_gram0_left_eq box5382_11_gram0_right_eq box5382_11_gram1_checked box5382_11_gram24_checked

def box5382_11 : CoherenceTree 12 := .box box5382_11_gram0

theorem box5382_11_checked : box5382_11.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box5382_11_gram0)
    box5382_11_start_eq box5382_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
