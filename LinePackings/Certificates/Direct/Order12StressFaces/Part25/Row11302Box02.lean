module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11302_2_start : Option (Grid 12) := box11302_2_startRows.map Grid.ofRows
private theorem box11302_2_start_eq : (some (angleStart row11302Pattern row11302Cuts (204526754952379, 204896190859312))) = box11302_2_start := by decide +kernel

private def box11302_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_start.bind (run row11302Orientation.signs 4 0x5320321065422140))).map Grid.toRows)
private def box11302_2_gram0_run0 : Option (Grid 12) := box11302_2_gram0_run0Rows.map Grid.ofRows
private theorem box11302_2_gram0_run0_eq : (box11302_2_start.bind (run row11302Orientation.signs 4 0x5320321065422140)) = box11302_2_gram0_run0 := by decide +kernel

private theorem box11302_2_gram0_run : box11302_2_start.bind (run row11302Orientation.signs 4 0x5320321065422140) = box11302_2_gram0_run0 :=
  box11302_2_gram0_run0_eq

private def box11302_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram0_run0 0 0 3 6 (110324860391599) false).map Grid.toRows)
private def box11302_2_gram0_left : Option (Grid 12) := box11302_2_gram0_leftRows.map Grid.ofRows
private theorem box11302_2_gram0_left_eq : splitChild? row11302Orientation.signs box11302_2_gram0_run0 0 0 3 6 (110324860391599) false = box11302_2_gram0_left := by decide +kernel

private def box11302_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram0_run0 0 0 3 6 (110324860391599) true).map Grid.toRows)
private def box11302_2_gram0_right : Option (Grid 12) := box11302_2_gram0_rightRows.map Grid.ofRows
private theorem box11302_2_gram0_right_eq : splitChild? row11302Orientation.signs box11302_2_gram0_run0 0 0 3 6 (110324860391599) true = box11302_2_gram0_right := by decide +kernel

private def box11302_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_2_gram1_run0 : Option (Grid 12) := box11302_2_gram1_run0Rows.map Grid.ofRows
private theorem box11302_2_gram1_run0_eq : (box11302_2_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_2_gram1_run0 := by decide +kernel

private theorem box11302_2_gram1_run : box11302_2_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_2_gram1_run0 :=
  box11302_2_gram1_run0_eq

private def box11302_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram1_run0 0 0 3 4 (99661251729819) false).map Grid.toRows)
private def box11302_2_gram1_left : Option (Grid 12) := box11302_2_gram1_leftRows.map Grid.ofRows
private theorem box11302_2_gram1_left_eq : splitChild? row11302Orientation.signs box11302_2_gram1_run0 0 0 3 4 (99661251729819) false = box11302_2_gram1_left := by decide +kernel

private def box11302_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram1_run0 0 0 3 4 (99661251729819) true).map Grid.toRows)
private def box11302_2_gram1_right : Option (Grid 12) := box11302_2_gram1_rightRows.map Grid.ofRows
private theorem box11302_2_gram1_right_eq : splitChild? row11302Orientation.signs box11302_2_gram1_run0 0 0 3 4 (99661251729819) true = box11302_2_gram1_right := by decide +kernel

private def box11302_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram1_left.bind (run row11302Orientation.signs 3 0x854050424031))).map Grid.toRows)
private def box11302_2_gram2_run0 : Option (Grid 12) := box11302_2_gram2_run0Rows.map Grid.ofRows
private theorem box11302_2_gram2_run0_eq : (box11302_2_gram1_left.bind (run row11302Orientation.signs 3 0x854050424031)) = box11302_2_gram2_run0 := by decide +kernel

private theorem box11302_2_gram2_run : box11302_2_gram1_left.bind (run row11302Orientation.signs 3 0x854050424031) = box11302_2_gram2_run0 :=
  box11302_2_gram2_run0_eq

private def box11302_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram2_run0 0 0 3 6 (63039195157742) false).map Grid.toRows)
private def box11302_2_gram2_left : Option (Grid 12) := box11302_2_gram2_leftRows.map Grid.ofRows
private theorem box11302_2_gram2_left_eq : splitChild? row11302Orientation.signs box11302_2_gram2_run0 0 0 3 6 (63039195157742) false = box11302_2_gram2_left := by decide +kernel

private def box11302_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram2_run0 0 0 3 6 (63039195157742) true).map Grid.toRows)
private def box11302_2_gram2_right : Option (Grid 12) := box11302_2_gram2_rightRows.map Grid.ofRows
private theorem box11302_2_gram2_right_eq : splitChild? row11302Orientation.signs box11302_2_gram2_run0 0 0 3 6 (63039195157742) true = box11302_2_gram2_right := by decide +kernel

private def box11302_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram2_left.bind (run row11302Orientation.signs 19 0x5194918451848463814351424381548084508540213032545342504240818431539893648163))).map Grid.toRows)
private def box11302_2_gram3_run0 : Option (Grid 12) := box11302_2_gram3_run0Rows.map Grid.ofRows
private theorem box11302_2_gram3_run0_eq : (box11302_2_gram2_left.bind (run row11302Orientation.signs 19 0x5194918451848463814351424381548084508540213032545342504240818431539893648163)) = box11302_2_gram3_run0 := by decide +kernel

private theorem box11302_2_gram3_run : box11302_2_gram2_left.bind (run row11302Orientation.signs 19 0x5194918451848463814351424381548084508540213032545342504240818431539893648163) = box11302_2_gram3_run0 :=
  box11302_2_gram3_run0_eq

def box11302_2_gram3 : Tree 12 := .close 19 0x5194918451848463814351424381548084508540213032545342504240818431539893648163
private theorem box11302_2_gram3_checked : box11302_2_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box11302_2_gram3_run (by decide +kernel)

private def box11302_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram2_right.bind (run row11302Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11302_2_gram4_run0 : Option (Grid 12) := box11302_2_gram4_run0Rows.map Grid.ofRows
private theorem box11302_2_gram4_run0_eq : (box11302_2_gram2_right.bind (run row11302Orientation.signs 1 0x6031)) = box11302_2_gram4_run0 := by decide +kernel

private theorem box11302_2_gram4_run : box11302_2_gram2_right.bind (run row11302Orientation.signs 1 0x6031) = box11302_2_gram4_run0 :=
  box11302_2_gram4_run0_eq

private def box11302_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram4_run0 0 0 3 4 (57707390826852) false).map Grid.toRows)
private def box11302_2_gram4_left : Option (Grid 12) := box11302_2_gram4_leftRows.map Grid.ofRows
private theorem box11302_2_gram4_left_eq : splitChild? row11302Orientation.signs box11302_2_gram4_run0 0 0 3 4 (57707390826852) false = box11302_2_gram4_left := by decide +kernel

private def box11302_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram4_run0 0 0 3 4 (57707390826852) true).map Grid.toRows)
private def box11302_2_gram4_right : Option (Grid 12) := box11302_2_gram4_rightRows.map Grid.ofRows
private theorem box11302_2_gram4_right_eq : splitChild? row11302Orientation.signs box11302_2_gram4_run0 0 0 3 4 (57707390826852) true = box11302_2_gram4_right := by decide +kernel

private def box11302_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram4_left.bind (run row11302Orientation.signs 10 0x4231324021304398325484505398936450424031))).map Grid.toRows)
private def box11302_2_gram5_run0 : Option (Grid 12) := box11302_2_gram5_run0Rows.map Grid.ofRows
private theorem box11302_2_gram5_run0_eq : (box11302_2_gram4_left.bind (run row11302Orientation.signs 10 0x4231324021304398325484505398936450424031)) = box11302_2_gram5_run0 := by decide +kernel

private theorem box11302_2_gram5_run : box11302_2_gram4_left.bind (run row11302Orientation.signs 10 0x4231324021304398325484505398936450424031) = box11302_2_gram5_run0 :=
  box11302_2_gram5_run0_eq

def box11302_2_gram5 : Tree 12 := .close 10 0x4231324021304398325484505398936450424031
private theorem box11302_2_gram5_checked : box11302_2_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11302_2_gram5_run (by decide +kernel)

private def box11302_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram4_right.bind (run row11302Orientation.signs 16 0x8295926582636543924382436580548084508250854053403240936450424031))).map Grid.toRows)
private def box11302_2_gram6_run0 : Option (Grid 12) := box11302_2_gram6_run0Rows.map Grid.ofRows
private theorem box11302_2_gram6_run0_eq : (box11302_2_gram4_right.bind (run row11302Orientation.signs 16 0x8295926582636543924382436580548084508250854053403240936450424031)) = box11302_2_gram6_run0 := by decide +kernel

private theorem box11302_2_gram6_run : box11302_2_gram4_right.bind (run row11302Orientation.signs 16 0x8295926582636543924382436580548084508250854053403240936450424031) = box11302_2_gram6_run0 :=
  box11302_2_gram6_run0_eq

def box11302_2_gram6 : Tree 12 := .close 16 0x8295926582636543924382436580548084508250854053403240936450424031
private theorem box11302_2_gram6_checked : box11302_2_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box11302_2_gram6_run (by decide +kernel)

def box11302_2_gram4 : Tree 12 := .split 1 0x6031 3 4 (57707390826852) box11302_2_gram5 box11302_2_gram6
private theorem box11302_2_gram4_checked : box11302_2_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_2_gram4_run box11302_2_gram4_left_eq box11302_2_gram4_right_eq box11302_2_gram5_checked box11302_2_gram6_checked

def box11302_2_gram2 : Tree 12 := .split 3 0x854050424031 3 6 (63039195157742) box11302_2_gram3 box11302_2_gram4
private theorem box11302_2_gram2_checked : box11302_2_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_2_gram2_run box11302_2_gram2_left_eq box11302_2_gram2_right_eq box11302_2_gram3_checked box11302_2_gram4_checked

private def box11302_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_2_gram7_run0 : Option (Grid 12) := box11302_2_gram7_run0Rows.map Grid.ofRows
private theorem box11302_2_gram7_run0_eq : (box11302_2_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_2_gram7_run0 := by decide +kernel

private theorem box11302_2_gram7_run : box11302_2_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_2_gram7_run0 :=
  box11302_2_gram7_run0_eq

def box11302_2_gram7 : Tree 12 := .close 1 0x3041
private theorem box11302_2_gram7_checked : box11302_2_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_2_gram7_run (by decide +kernel)

def box11302_2_gram1 : Tree 12 := .split 1 0x5362 3 4 (99661251729819) box11302_2_gram2 box11302_2_gram7
private theorem box11302_2_gram1_checked : box11302_2_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_2_gram1_run box11302_2_gram1_left_eq box11302_2_gram1_right_eq box11302_2_gram2_checked box11302_2_gram7_checked

private def box11302_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram0_right.bind (run row11302Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11302_2_gram8_run0 : Option (Grid 12) := box11302_2_gram8_run0Rows.map Grid.ofRows
private theorem box11302_2_gram8_run0_eq : (box11302_2_gram0_right.bind (run row11302Orientation.signs 1 0x4362)) = box11302_2_gram8_run0 := by decide +kernel

private theorem box11302_2_gram8_run : box11302_2_gram0_right.bind (run row11302Orientation.signs 1 0x4362) = box11302_2_gram8_run0 :=
  box11302_2_gram8_run0_eq

private def box11302_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram8_run0 0 0 3 4 (73419994800799) false).map Grid.toRows)
private def box11302_2_gram8_left : Option (Grid 12) := box11302_2_gram8_leftRows.map Grid.ofRows
private theorem box11302_2_gram8_left_eq : splitChild? row11302Orientation.signs box11302_2_gram8_run0 0 0 3 4 (73419994800799) false = box11302_2_gram8_left := by decide +kernel

private def box11302_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram8_run0 0 0 3 4 (73419994800799) true).map Grid.toRows)
private def box11302_2_gram8_right : Option (Grid 12) := box11302_2_gram8_rightRows.map Grid.ofRows
private theorem box11302_2_gram8_right_eq : splitChild? row11302Orientation.signs box11302_2_gram8_run0 0 0 3 4 (73419994800799) true = box11302_2_gram8_right := by decide +kernel

private def box11302_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram8_left.bind (run row11302Orientation.signs 4 0x8540324050424031))).map Grid.toRows)
private def box11302_2_gram9_run0 : Option (Grid 12) := box11302_2_gram9_run0Rows.map Grid.ofRows
private theorem box11302_2_gram9_run0_eq : (box11302_2_gram8_left.bind (run row11302Orientation.signs 4 0x8540324050424031)) = box11302_2_gram9_run0 := by decide +kernel

private theorem box11302_2_gram9_run : box11302_2_gram8_left.bind (run row11302Orientation.signs 4 0x8540324050424031) = box11302_2_gram9_run0 :=
  box11302_2_gram9_run0_eq

private def box11302_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram9_run0 0 0 3 6 (145566186080326) false).map Grid.toRows)
private def box11302_2_gram9_left : Option (Grid 12) := box11302_2_gram9_leftRows.map Grid.ofRows
private theorem box11302_2_gram9_left_eq : splitChild? row11302Orientation.signs box11302_2_gram9_run0 0 0 3 6 (145566186080326) false = box11302_2_gram9_left := by decide +kernel

private def box11302_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram9_run0 0 0 3 6 (145566186080326) true).map Grid.toRows)
private def box11302_2_gram9_right : Option (Grid 12) := box11302_2_gram9_rightRows.map Grid.ofRows
private theorem box11302_2_gram9_right_eq : splitChild? row11302Orientation.signs box11302_2_gram9_run0 0 0 3 6 (145566186080326) true = box11302_2_gram9_right := by decide +kernel

private theorem box11302_2_gram10_run : box11302_2_gram9_left.bind (run row11302Orientation.signs 0 0x0) = box11302_2_gram9_left :=
  run_from_zero row11302Orientation.signs 0 box11302_2_gram9_left

private def box11302_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram9_left 0 0 3 4 (44586762362342) false).map Grid.toRows)
private def box11302_2_gram10_left : Option (Grid 12) := box11302_2_gram10_leftRows.map Grid.ofRows
private theorem box11302_2_gram10_left_eq : splitChild? row11302Orientation.signs box11302_2_gram9_left 0 0 3 4 (44586762362342) false = box11302_2_gram10_left := by decide +kernel

private def box11302_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_2_gram9_left 0 0 3 4 (44586762362342) true).map Grid.toRows)
private def box11302_2_gram10_right : Option (Grid 12) := box11302_2_gram10_rightRows.map Grid.ofRows
private theorem box11302_2_gram10_right_eq : splitChild? row11302Orientation.signs box11302_2_gram9_left 0 0 3 4 (44586762362342) true = box11302_2_gram10_right := by decide +kernel

private def box11302_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram10_left.bind (run row11302Orientation.signs 21 0x842184308420829540828241854021308295325492438143534284508540324053989364504284314031))).map Grid.toRows)
private def box11302_2_gram11_run0 : Option (Grid 12) := box11302_2_gram11_run0Rows.map Grid.ofRows
private theorem box11302_2_gram11_run0_eq : (box11302_2_gram10_left.bind (run row11302Orientation.signs 21 0x842184308420829540828241854021308295325492438143534284508540324053989364504284314031)) = box11302_2_gram11_run0 := by decide +kernel

private theorem box11302_2_gram11_run : box11302_2_gram10_left.bind (run row11302Orientation.signs 21 0x842184308420829540828241854021308295325492438143534284508540324053989364504284314031) = box11302_2_gram11_run0 :=
  box11302_2_gram11_run0_eq

def box11302_2_gram11 : Tree 12 := .close 21 0x842184308420829540828241854021308295325492438143534284508540324053989364504284314031
private theorem box11302_2_gram11_checked : box11302_2_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box11302_2_gram11_run (by decide +kernel)

private def box11302_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram10_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_2_gram12_run0 : Option (Grid 12) := box11302_2_gram12_run0Rows.map Grid.ofRows
private theorem box11302_2_gram12_run0_eq : (box11302_2_gram10_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_2_gram12_run0 := by decide +kernel

private theorem box11302_2_gram12_run : box11302_2_gram10_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_2_gram12_run0 :=
  box11302_2_gram12_run0_eq

def box11302_2_gram12 : Tree 12 := .close 3 0x432032644031
private theorem box11302_2_gram12_checked : box11302_2_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box11302_2_gram12_run (by decide +kernel)

def box11302_2_gram10 : Tree 12 := .split 0 0x0 3 4 (44586762362342) box11302_2_gram11 box11302_2_gram12
private theorem box11302_2_gram10_checked : box11302_2_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box11302_2_gram10_run box11302_2_gram10_left_eq box11302_2_gram10_right_eq box11302_2_gram11_checked box11302_2_gram12_checked

private def box11302_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram9_right.bind (run row11302Orientation.signs 20 0x86208295856280628261924182312130829532646083916381636543924343625342936132616031))).map Grid.toRows)
private def box11302_2_gram13_run0 : Option (Grid 12) := box11302_2_gram13_run0Rows.map Grid.ofRows
private theorem box11302_2_gram13_run0_eq : (box11302_2_gram9_right.bind (run row11302Orientation.signs 20 0x86208295856280628261924182312130829532646083916381636543924343625342936132616031)) = box11302_2_gram13_run0 := by decide +kernel

private theorem box11302_2_gram13_run : box11302_2_gram9_right.bind (run row11302Orientation.signs 20 0x86208295856280628261924182312130829532646083916381636543924343625342936132616031) = box11302_2_gram13_run0 :=
  box11302_2_gram13_run0_eq

def box11302_2_gram13 : Tree 12 := .close 20 0x86208295856280628261924182312130829532646083916381636543924343625342936132616031
private theorem box11302_2_gram13_checked : box11302_2_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box11302_2_gram13_run (by decide +kernel)

def box11302_2_gram9 : Tree 12 := .split 4 0x8540324050424031 3 6 (145566186080326) box11302_2_gram10 box11302_2_gram13
private theorem box11302_2_gram9_checked : box11302_2_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box11302_2_gram9_run box11302_2_gram9_left_eq box11302_2_gram9_right_eq box11302_2_gram10_checked box11302_2_gram13_checked

private def box11302_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_2_gram8_right.bind (run row11302Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11302_2_gram14_run0 : Option (Grid 12) := box11302_2_gram14_run0Rows.map Grid.ofRows
private theorem box11302_2_gram14_run0_eq : (box11302_2_gram8_right.bind (run row11302Orientation.signs 2 0x31203264)) = box11302_2_gram14_run0 := by decide +kernel

private theorem box11302_2_gram14_run : box11302_2_gram8_right.bind (run row11302Orientation.signs 2 0x31203264) = box11302_2_gram14_run0 :=
  box11302_2_gram14_run0_eq

def box11302_2_gram14 : Tree 12 := .close 2 0x31203264
private theorem box11302_2_gram14_checked : box11302_2_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box11302_2_gram14_run (by decide +kernel)

def box11302_2_gram8 : Tree 12 := .split 1 0x4362 3 4 (73419994800799) box11302_2_gram9 box11302_2_gram14
private theorem box11302_2_gram8_checked : box11302_2_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_2_gram8_run box11302_2_gram8_left_eq box11302_2_gram8_right_eq box11302_2_gram9_checked box11302_2_gram14_checked

def box11302_2_gram0 : Tree 12 := .split 4 0x5320321065422140 3 6 (110324860391599) box11302_2_gram1 box11302_2_gram8
private theorem box11302_2_gram0_checked : box11302_2_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_2_start = true :=
  Tree.checkToFrom_split_eq box11302_2_gram0_run box11302_2_gram0_left_eq box11302_2_gram0_right_eq box11302_2_gram1_checked box11302_2_gram8_checked

def box11302_2 : CoherenceTree 12 := .box box11302_2_gram0

theorem box11302_2_checked : box11302_2.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11302_2_gram0)
    box11302_2_start_eq box11302_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
