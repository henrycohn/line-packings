module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11302_11_start : Option (Grid 12) := box11302_11_startRows.map Grid.ofRows
private theorem box11302_11_start_eq : (some (angleStart row11302Pattern row11302Cuts (207851678114774, 208221114021707))) = box11302_11_start := by decide +kernel

private def box11302_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_start.bind (run row11302Orientation.signs 4 0x321084a965422140))).map Grid.toRows)
private def box11302_11_gram0_run0 : Option (Grid 12) := box11302_11_gram0_run0Rows.map Grid.ofRows
private theorem box11302_11_gram0_run0_eq : (box11302_11_start.bind (run row11302Orientation.signs 4 0x321084a965422140)) = box11302_11_gram0_run0 := by decide +kernel

private theorem box11302_11_gram0_run : box11302_11_start.bind (run row11302Orientation.signs 4 0x321084a965422140) = box11302_11_gram0_run0 :=
  box11302_11_gram0_run0_eq

private def box11302_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram0_run0 0 0 3 6 (113014422351686) false).map Grid.toRows)
private def box11302_11_gram0_left : Option (Grid 12) := box11302_11_gram0_leftRows.map Grid.ofRows
private theorem box11302_11_gram0_left_eq : splitChild? row11302Orientation.signs box11302_11_gram0_run0 0 0 3 6 (113014422351686) false = box11302_11_gram0_left := by decide +kernel

private def box11302_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram0_run0 0 0 3 6 (113014422351686) true).map Grid.toRows)
private def box11302_11_gram0_right : Option (Grid 12) := box11302_11_gram0_rightRows.map Grid.ofRows
private theorem box11302_11_gram0_right_eq : splitChild? row11302Orientation.signs box11302_11_gram0_run0 0 0 3 6 (113014422351686) true = box11302_11_gram0_right := by decide +kernel

private def box11302_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_11_gram1_run0 : Option (Grid 12) := box11302_11_gram1_run0Rows.map Grid.ofRows
private theorem box11302_11_gram1_run0_eq : (box11302_11_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_11_gram1_run0 := by decide +kernel

private theorem box11302_11_gram1_run : box11302_11_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_11_gram1_run0 :=
  box11302_11_gram1_run0_eq

private def box11302_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram1_run0 0 0 3 4 (104143206257738) false).map Grid.toRows)
private def box11302_11_gram1_left : Option (Grid 12) := box11302_11_gram1_leftRows.map Grid.ofRows
private theorem box11302_11_gram1_left_eq : splitChild? row11302Orientation.signs box11302_11_gram1_run0 0 0 3 4 (104143206257738) false = box11302_11_gram1_left := by decide +kernel

private def box11302_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram1_run0 0 0 3 4 (104143206257738) true).map Grid.toRows)
private def box11302_11_gram1_right : Option (Grid 12) := box11302_11_gram1_rightRows.map Grid.ofRows
private theorem box11302_11_gram1_right_eq : splitChild? row11302Orientation.signs box11302_11_gram1_run0 0 0 3 4 (104143206257738) true = box11302_11_gram1_right := by decide +kernel

private def box11302_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram1_left.bind (run row11302Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11302_11_gram2_run0 : Option (Grid 12) := box11302_11_gram2_run0Rows.map Grid.ofRows
private theorem box11302_11_gram2_run0_eq : (box11302_11_gram1_left.bind (run row11302Orientation.signs 1 0x4031)) = box11302_11_gram2_run0 := by decide +kernel

private theorem box11302_11_gram2_run : box11302_11_gram1_left.bind (run row11302Orientation.signs 1 0x4031) = box11302_11_gram2_run0 :=
  box11302_11_gram2_run0_eq

private def box11302_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram2_run0 0 0 3 6 (69255196378392) false).map Grid.toRows)
private def box11302_11_gram2_left : Option (Grid 12) := box11302_11_gram2_leftRows.map Grid.ofRows
private theorem box11302_11_gram2_left_eq : splitChild? row11302Orientation.signs box11302_11_gram2_run0 0 0 3 6 (69255196378392) false = box11302_11_gram2_left := by decide +kernel

private def box11302_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram2_run0 0 0 3 6 (69255196378392) true).map Grid.toRows)
private def box11302_11_gram2_right : Option (Grid 12) := box11302_11_gram2_rightRows.map Grid.ofRows
private theorem box11302_11_gram2_right_eq : splitChild? row11302Orientation.signs box11302_11_gram2_run0 0 0 3 6 (69255196378392) true = box11302_11_gram2_right := by decide +kernel

private def box11302_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram2_left.bind (run row11302Orientation.signs 7 0x5398854084319364816350626031))).map Grid.toRows)
private def box11302_11_gram3_run0 : Option (Grid 12) := box11302_11_gram3_run0Rows.map Grid.ofRows
private theorem box11302_11_gram3_run0_eq : (box11302_11_gram2_left.bind (run row11302Orientation.signs 7 0x5398854084319364816350626031)) = box11302_11_gram3_run0 := by decide +kernel

private theorem box11302_11_gram3_run : box11302_11_gram2_left.bind (run row11302Orientation.signs 7 0x5398854084319364816350626031) = box11302_11_gram3_run0 :=
  box11302_11_gram3_run0_eq

private def box11302_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram3_run0 0 0 3 4 (64819588331418) false).map Grid.toRows)
private def box11302_11_gram3_left : Option (Grid 12) := box11302_11_gram3_leftRows.map Grid.ofRows
private theorem box11302_11_gram3_left_eq : splitChild? row11302Orientation.signs box11302_11_gram3_run0 0 0 3 4 (64819588331418) false = box11302_11_gram3_left := by decide +kernel

private def box11302_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram3_run0 0 0 3 4 (64819588331418) true).map Grid.toRows)
private def box11302_11_gram3_right : Option (Grid 12) := box11302_11_gram3_rightRows.map Grid.ofRows
private theorem box11302_11_gram3_right_eq : splitChild? row11302Orientation.signs box11302_11_gram3_run0 0 0 3 4 (64819588331418) true = box11302_11_gram3_right := by decide +kernel

private def box11302_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram3_left.bind (run row11302Orientation.signs 13 0x5432326132402130632032544081539893648543814353428431))).map Grid.toRows)
private def box11302_11_gram4_run0 : Option (Grid 12) := box11302_11_gram4_run0Rows.map Grid.ofRows
private theorem box11302_11_gram4_run0_eq : (box11302_11_gram3_left.bind (run row11302Orientation.signs 13 0x5432326132402130632032544081539893648543814353428431)) = box11302_11_gram4_run0 := by decide +kernel

private theorem box11302_11_gram4_run : box11302_11_gram3_left.bind (run row11302Orientation.signs 13 0x5432326132402130632032544081539893648543814353428431) = box11302_11_gram4_run0 :=
  box11302_11_gram4_run0_eq

def box11302_11_gram4 : Tree 12 := .close 13 0x5432326132402130632032544081539893648543814353428431
private theorem box11302_11_gram4_checked : box11302_11_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box11302_11_gram4_run (by decide +kernel)

private def box11302_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram3_right.bind (run row11302Orientation.signs 5 0x43988450936450424031))).map Grid.toRows)
private def box11302_11_gram5_run0 : Option (Grid 12) := box11302_11_gram5_run0Rows.map Grid.ofRows
private theorem box11302_11_gram5_run0_eq : (box11302_11_gram3_right.bind (run row11302Orientation.signs 5 0x43988450936450424031)) = box11302_11_gram5_run0 := by decide +kernel

private theorem box11302_11_gram5_run : box11302_11_gram3_right.bind (run row11302Orientation.signs 5 0x43988450936450424031) = box11302_11_gram5_run0 :=
  box11302_11_gram5_run0_eq

def box11302_11_gram5 : Tree 12 := .close 5 0x43988450936450424031
private theorem box11302_11_gram5_checked : box11302_11_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box11302_11_gram5_run (by decide +kernel)

def box11302_11_gram3 : Tree 12 := .split 7 0x5398854084319364816350626031 3 4 (64819588331418) box11302_11_gram4 box11302_11_gram5
private theorem box11302_11_gram3_checked : box11302_11_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box11302_11_gram3_run box11302_11_gram3_left_eq box11302_11_gram3_right_eq box11302_11_gram4_checked box11302_11_gram5_checked

private theorem box11302_11_gram6_run : box11302_11_gram2_right.bind (run row11302Orientation.signs 0 0x0) = box11302_11_gram2_right :=
  run_from_zero row11302Orientation.signs 0 box11302_11_gram2_right

private def box11302_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram2_right 0 0 3 4 (64819588331418) false).map Grid.toRows)
private def box11302_11_gram6_left : Option (Grid 12) := box11302_11_gram6_leftRows.map Grid.ofRows
private theorem box11302_11_gram6_left_eq : splitChild? row11302Orientation.signs box11302_11_gram2_right 0 0 3 4 (64819588331418) false = box11302_11_gram6_left := by decide +kernel

private def box11302_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram2_right 0 0 3 4 (64819588331418) true).map Grid.toRows)
private def box11302_11_gram6_right : Option (Grid 12) := box11302_11_gram6_rightRows.map Grid.ofRows
private theorem box11302_11_gram6_right_eq : splitChild? row11302Orientation.signs box11302_11_gram2_right 0 0 3 4 (64819588331418) true = box11302_11_gram6_right := by decide +kernel

private def box11302_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram6_left.bind (run row11302Orientation.signs 4 0x5342854050424031))).map Grid.toRows)
private def box11302_11_gram7_run0 : Option (Grid 12) := box11302_11_gram7_run0Rows.map Grid.ofRows
private theorem box11302_11_gram7_run0_eq : (box11302_11_gram6_left.bind (run row11302Orientation.signs 4 0x5342854050424031)) = box11302_11_gram7_run0 := by decide +kernel

private theorem box11302_11_gram7_run : box11302_11_gram6_left.bind (run row11302Orientation.signs 4 0x5342854050424031) = box11302_11_gram7_run0 :=
  box11302_11_gram7_run0_eq

private def box11302_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram7_run0 0 0 3 6 (91134809365039) false).map Grid.toRows)
private def box11302_11_gram7_left : Option (Grid 12) := box11302_11_gram7_leftRows.map Grid.ofRows
private theorem box11302_11_gram7_left_eq : splitChild? row11302Orientation.signs box11302_11_gram7_run0 0 0 3 6 (91134809365039) false = box11302_11_gram7_left := by decide +kernel

private def box11302_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram7_run0 0 0 3 6 (91134809365039) true).map Grid.toRows)
private def box11302_11_gram7_right : Option (Grid 12) := box11302_11_gram7_rightRows.map Grid.ofRows
private theorem box11302_11_gram7_right_eq : splitChild? row11302Orientation.signs box11302_11_gram7_run0 0 0 3 6 (91134809365039) true = box11302_11_gram7_right := by decide +kernel

private def box11302_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram7_left.bind (run row11302Orientation.signs 12 0x543232612130321053988540213032548431539893648163))).map Grid.toRows)
private def box11302_11_gram8_run0 : Option (Grid 12) := box11302_11_gram8_run0Rows.map Grid.ofRows
private theorem box11302_11_gram8_run0_eq : (box11302_11_gram7_left.bind (run row11302Orientation.signs 12 0x543232612130321053988540213032548431539893648163)) = box11302_11_gram8_run0 := by decide +kernel

private theorem box11302_11_gram8_run : box11302_11_gram7_left.bind (run row11302Orientation.signs 12 0x543232612130321053988540213032548431539893648163) = box11302_11_gram8_run0 :=
  box11302_11_gram8_run0_eq

def box11302_11_gram8 : Tree 12 := .close 12 0x543232612130321053988540213032548431539893648163
private theorem box11302_11_gram8_checked : box11302_11_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box11302_11_gram8_run (by decide +kernel)

private def box11302_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram7_right.bind (run row11302Orientation.signs 2 0x53989364))).map Grid.toRows)
private def box11302_11_gram9_run0 : Option (Grid 12) := box11302_11_gram9_run0Rows.map Grid.ofRows
private theorem box11302_11_gram9_run0_eq : (box11302_11_gram7_right.bind (run row11302Orientation.signs 2 0x53989364)) = box11302_11_gram9_run0 := by decide +kernel

private theorem box11302_11_gram9_run : box11302_11_gram7_right.bind (run row11302Orientation.signs 2 0x53989364) = box11302_11_gram9_run0 :=
  box11302_11_gram9_run0_eq

private def box11302_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram9_run0 0 0 3 4 (45157779368258) false).map Grid.toRows)
private def box11302_11_gram9_left : Option (Grid 12) := box11302_11_gram9_leftRows.map Grid.ofRows
private theorem box11302_11_gram9_left_eq : splitChild? row11302Orientation.signs box11302_11_gram9_run0 0 0 3 4 (45157779368258) false = box11302_11_gram9_left := by decide +kernel

private def box11302_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram9_run0 0 0 3 4 (45157779368258) true).map Grid.toRows)
private def box11302_11_gram9_right : Option (Grid 12) := box11302_11_gram9_rightRows.map Grid.ofRows
private theorem box11302_11_gram9_right_eq : splitChild? row11302Orientation.signs box11302_11_gram9_run0 0 0 3 4 (45157779368258) true = box11302_11_gram9_right := by decide +kernel

private def box11302_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram9_left.bind (run row11302Orientation.signs 6 0x312032545398936485438431))).map Grid.toRows)
private def box11302_11_gram10_run0 : Option (Grid 12) := box11302_11_gram10_run0Rows.map Grid.ofRows
private theorem box11302_11_gram10_run0_eq : (box11302_11_gram9_left.bind (run row11302Orientation.signs 6 0x312032545398936485438431)) = box11302_11_gram10_run0 := by decide +kernel

private theorem box11302_11_gram10_run : box11302_11_gram9_left.bind (run row11302Orientation.signs 6 0x312032545398936485438431) = box11302_11_gram10_run0 :=
  box11302_11_gram10_run0_eq

def box11302_11_gram10 : Tree 12 := .close 6 0x312032545398936485438431
private theorem box11302_11_gram10_checked : box11302_11_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box11302_11_gram10_run (by decide +kernel)

private def box11302_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031))).map Grid.toRows)
private def box11302_11_gram11_run0 : Option (Grid 12) := box11302_11_gram11_run0Rows.map Grid.ofRows
private theorem box11302_11_gram11_run0_eq : (box11302_11_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031)) = box11302_11_gram11_run0 := by decide +kernel

private theorem box11302_11_gram11_run : box11302_11_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031) = box11302_11_gram11_run0 :=
  box11302_11_gram11_run0_eq

def box11302_11_gram11 : Tree 12 := .close 5 0x54305398936450424031
private theorem box11302_11_gram11_checked : box11302_11_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box11302_11_gram11_run (by decide +kernel)

def box11302_11_gram9 : Tree 12 := .split 2 0x53989364 3 4 (45157779368258) box11302_11_gram10 box11302_11_gram11
private theorem box11302_11_gram9_checked : box11302_11_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box11302_11_gram9_run box11302_11_gram9_left_eq box11302_11_gram9_right_eq box11302_11_gram10_checked box11302_11_gram11_checked

def box11302_11_gram7 : Tree 12 := .split 4 0x5342854050424031 3 6 (91134809365039) box11302_11_gram8 box11302_11_gram9
private theorem box11302_11_gram7_checked : box11302_11_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box11302_11_gram7_run box11302_11_gram7_left_eq box11302_11_gram7_right_eq box11302_11_gram8_checked box11302_11_gram9_checked

private def box11302_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram6_right.bind (run row11302Orientation.signs 13 0x8042843242808240823082959243845085403240936450424031))).map Grid.toRows)
private def box11302_11_gram12_run0 : Option (Grid 12) := box11302_11_gram12_run0Rows.map Grid.ofRows
private theorem box11302_11_gram12_run0_eq : (box11302_11_gram6_right.bind (run row11302Orientation.signs 13 0x8042843242808240823082959243845085403240936450424031)) = box11302_11_gram12_run0 := by decide +kernel

private theorem box11302_11_gram12_run : box11302_11_gram6_right.bind (run row11302Orientation.signs 13 0x8042843242808240823082959243845085403240936450424031) = box11302_11_gram12_run0 :=
  box11302_11_gram12_run0_eq

def box11302_11_gram12 : Tree 12 := .close 13 0x8042843242808240823082959243845085403240936450424031
private theorem box11302_11_gram12_checked : box11302_11_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box11302_11_gram12_run (by decide +kernel)

def box11302_11_gram6 : Tree 12 := .split 0 0x0 3 4 (64819588331418) box11302_11_gram7 box11302_11_gram12
private theorem box11302_11_gram6_checked : box11302_11_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_11_gram6_run box11302_11_gram6_left_eq box11302_11_gram6_right_eq box11302_11_gram7_checked box11302_11_gram12_checked

def box11302_11_gram2 : Tree 12 := .split 1 0x4031 3 6 (69255196378392) box11302_11_gram3 box11302_11_gram6
private theorem box11302_11_gram2_checked : box11302_11_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_11_gram2_run box11302_11_gram2_left_eq box11302_11_gram2_right_eq box11302_11_gram3_checked box11302_11_gram6_checked

private def box11302_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_11_gram13_run0 : Option (Grid 12) := box11302_11_gram13_run0Rows.map Grid.ofRows
private theorem box11302_11_gram13_run0_eq : (box11302_11_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_11_gram13_run0 := by decide +kernel

private theorem box11302_11_gram13_run : box11302_11_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_11_gram13_run0 :=
  box11302_11_gram13_run0_eq

def box11302_11_gram13 : Tree 12 := .close 1 0x3041
private theorem box11302_11_gram13_checked : box11302_11_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_11_gram13_run (by decide +kernel)

def box11302_11_gram1 : Tree 12 := .split 1 0x5362 3 4 (104143206257738) box11302_11_gram2 box11302_11_gram13
private theorem box11302_11_gram1_checked : box11302_11_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_11_gram1_run box11302_11_gram1_left_eq box11302_11_gram1_right_eq box11302_11_gram2_checked box11302_11_gram13_checked

private def box11302_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362))).map Grid.toRows)
private def box11302_11_gram14_run0 : Option (Grid 12) := box11302_11_gram14_run0Rows.map Grid.ofRows
private theorem box11302_11_gram14_run0_eq : (box11302_11_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362)) = box11302_11_gram14_run0 := by decide +kernel

private theorem box11302_11_gram14_run : box11302_11_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362) = box11302_11_gram14_run0 :=
  box11302_11_gram14_run0_eq

private def box11302_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram14_run0 0 0 3 4 (74881178938228) false).map Grid.toRows)
private def box11302_11_gram14_left : Option (Grid 12) := box11302_11_gram14_leftRows.map Grid.ofRows
private theorem box11302_11_gram14_left_eq : splitChild? row11302Orientation.signs box11302_11_gram14_run0 0 0 3 4 (74881178938228) false = box11302_11_gram14_left := by decide +kernel

private def box11302_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram14_run0 0 0 3 4 (74881178938228) true).map Grid.toRows)
private def box11302_11_gram14_right : Option (Grid 12) := box11302_11_gram14_rightRows.map Grid.ofRows
private theorem box11302_11_gram14_right_eq : splitChild? row11302Orientation.signs box11302_11_gram14_run0 0 0 3 4 (74881178938228) true = box11302_11_gram14_right := by decide +kernel

private def box11302_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram14_left.bind (run row11302Orientation.signs 6 0x321021303210213063943264))).map Grid.toRows)
private def box11302_11_gram15_run0 : Option (Grid 12) := box11302_11_gram15_run0Rows.map Grid.ofRows
private theorem box11302_11_gram15_run0_eq : (box11302_11_gram14_left.bind (run row11302Orientation.signs 6 0x321021303210213063943264)) = box11302_11_gram15_run0 := by decide +kernel

private theorem box11302_11_gram15_run : box11302_11_gram14_left.bind (run row11302Orientation.signs 6 0x321021303210213063943264) = box11302_11_gram15_run0 :=
  box11302_11_gram15_run0_eq

private def box11302_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram15_run0 0 0 3 6 (139631449255450) false).map Grid.toRows)
private def box11302_11_gram15_left : Option (Grid 12) := box11302_11_gram15_leftRows.map Grid.ofRows
private theorem box11302_11_gram15_left_eq : splitChild? row11302Orientation.signs box11302_11_gram15_run0 0 0 3 6 (139631449255450) false = box11302_11_gram15_left := by decide +kernel

private def box11302_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram15_run0 0 0 3 6 (139631449255450) true).map Grid.toRows)
private def box11302_11_gram15_right : Option (Grid 12) := box11302_11_gram15_rightRows.map Grid.ofRows
private theorem box11302_11_gram15_right_eq : splitChild? row11302Orientation.signs box11302_11_gram15_run0 0 0 3 6 (139631449255450) true = box11302_11_gram15_right := by decide +kernel

private theorem box11302_11_gram16_run : box11302_11_gram15_left.bind (run row11302Orientation.signs 0 0x0) = box11302_11_gram15_left :=
  run_from_zero row11302Orientation.signs 0 box11302_11_gram15_left

private def box11302_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram15_left 0 0 3 4 (50188574671663) false).map Grid.toRows)
private def box11302_11_gram16_left : Option (Grid 12) := box11302_11_gram16_leftRows.map Grid.ofRows
private theorem box11302_11_gram16_left_eq : splitChild? row11302Orientation.signs box11302_11_gram15_left 0 0 3 4 (50188574671663) false = box11302_11_gram16_left := by decide +kernel

private def box11302_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram15_left 0 0 3 4 (50188574671663) true).map Grid.toRows)
private def box11302_11_gram16_right : Option (Grid 12) := box11302_11_gram16_rightRows.map Grid.ofRows
private theorem box11302_11_gram16_right_eq : splitChild? row11302Orientation.signs box11302_11_gram15_left 0 0 3 4 (50188574671663) true = box11302_11_gram16_right := by decide +kernel

private def box11302_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram16_left.bind (run row11302Orientation.signs 15 0x321021303210213032108295908392438540213093643264504284314031))).map Grid.toRows)
private def box11302_11_gram17_run0 : Option (Grid 12) := box11302_11_gram17_run0Rows.map Grid.ofRows
private theorem box11302_11_gram17_run0_eq : (box11302_11_gram16_left.bind (run row11302Orientation.signs 15 0x321021303210213032108295908392438540213093643264504284314031)) = box11302_11_gram17_run0 := by decide +kernel

private theorem box11302_11_gram17_run : box11302_11_gram16_left.bind (run row11302Orientation.signs 15 0x321021303210213032108295908392438540213093643264504284314031) = box11302_11_gram17_run0 :=
  box11302_11_gram17_run0_eq

private def box11302_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram17_run0 0 0 3 6 (126322935803568) false).map Grid.toRows)
private def box11302_11_gram17_left : Option (Grid 12) := box11302_11_gram17_leftRows.map Grid.ofRows
private theorem box11302_11_gram17_left_eq : splitChild? row11302Orientation.signs box11302_11_gram17_run0 0 0 3 6 (126322935803568) false = box11302_11_gram17_left := by decide +kernel

private def box11302_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram17_run0 0 0 3 6 (126322935803568) true).map Grid.toRows)
private def box11302_11_gram17_right : Option (Grid 12) := box11302_11_gram17_rightRows.map Grid.ofRows
private theorem box11302_11_gram17_right_eq : splitChild? row11302Orientation.signs box11302_11_gram17_run0 0 0 3 6 (126322935803568) true = box11302_11_gram17_right := by decide +kernel

private def box11302_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram17_left.bind (run row11302Orientation.signs 10 0x2130321021303210325453422130325453989364))).map Grid.toRows)
private def box11302_11_gram18_run0 : Option (Grid 12) := box11302_11_gram18_run0Rows.map Grid.ofRows
private theorem box11302_11_gram18_run0_eq : (box11302_11_gram17_left.bind (run row11302Orientation.signs 10 0x2130321021303210325453422130325453989364)) = box11302_11_gram18_run0 := by decide +kernel

private theorem box11302_11_gram18_run : box11302_11_gram17_left.bind (run row11302Orientation.signs 10 0x2130321021303210325453422130325453989364) = box11302_11_gram18_run0 :=
  box11302_11_gram18_run0_eq

private def box11302_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram18_run0 0 0 3 4 (37842272538380) false).map Grid.toRows)
private def box11302_11_gram18_left : Option (Grid 12) := box11302_11_gram18_leftRows.map Grid.ofRows
private theorem box11302_11_gram18_left_eq : splitChild? row11302Orientation.signs box11302_11_gram18_run0 0 0 3 4 (37842272538380) false = box11302_11_gram18_left := by decide +kernel

private def box11302_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_11_gram18_run0 0 0 3 4 (37842272538380) true).map Grid.toRows)
private def box11302_11_gram18_right : Option (Grid 12) := box11302_11_gram18_rightRows.map Grid.ofRows
private theorem box11302_11_gram18_right_eq : splitChild? row11302Orientation.signs box11302_11_gram18_run0 0 0 3 4 (37842272538380) true = box11302_11_gram18_right := by decide +kernel

private def box11302_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram18_left.bind (run row11302Orientation.signs 3 0x543253989364))).map Grid.toRows)
private def box11302_11_gram19_run0 : Option (Grid 12) := box11302_11_gram19_run0Rows.map Grid.ofRows
private theorem box11302_11_gram19_run0_eq : (box11302_11_gram18_left.bind (run row11302Orientation.signs 3 0x543253989364)) = box11302_11_gram19_run0 := by decide +kernel

private theorem box11302_11_gram19_run : box11302_11_gram18_left.bind (run row11302Orientation.signs 3 0x543253989364) = box11302_11_gram19_run0 :=
  box11302_11_gram19_run0_eq

def box11302_11_gram19 : Tree 12 := .close 3 0x543253989364
private theorem box11302_11_gram19_checked : box11302_11_gram19.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box11302_11_gram19_run (by decide +kernel)

private def box11302_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram18_right.bind (run row11302Orientation.signs 7 0x5043534250425432324142314031))).map Grid.toRows)
private def box11302_11_gram20_run0 : Option (Grid 12) := box11302_11_gram20_run0Rows.map Grid.ofRows
private theorem box11302_11_gram20_run0_eq : (box11302_11_gram18_right.bind (run row11302Orientation.signs 7 0x5043534250425432324142314031)) = box11302_11_gram20_run0 := by decide +kernel

private theorem box11302_11_gram20_run : box11302_11_gram18_right.bind (run row11302Orientation.signs 7 0x5043534250425432324142314031) = box11302_11_gram20_run0 :=
  box11302_11_gram20_run0_eq

def box11302_11_gram20 : Tree 12 := .close 7 0x5043534250425432324142314031
private theorem box11302_11_gram20_checked : box11302_11_gram20.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box11302_11_gram20_run (by decide +kernel)

def box11302_11_gram18 : Tree 12 := .split 10 0x2130321021303210325453422130325453989364 3 4 (37842272538380) box11302_11_gram19 box11302_11_gram20
private theorem box11302_11_gram18_checked : box11302_11_gram18.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box11302_11_gram18_run box11302_11_gram18_left_eq box11302_11_gram18_right_eq box11302_11_gram19_checked box11302_11_gram20_checked

private def box11302_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram17_right.bind (run row11302Orientation.signs 32 0x215454834283518385425342514232608230813021308420321082953295538454838063845385436082405253428421213032105098829553848543906253426032823184212130321082954263608285428231213032108295904385428261823121305398936432648463426381636031))).map Grid.toRows)
private def box11302_11_gram21_run0 : Option (Grid 12) := box11302_11_gram21_run0Rows.map Grid.ofRows
private theorem box11302_11_gram21_run0_eq : (box11302_11_gram17_right.bind (run row11302Orientation.signs 32 0x215454834283518385425342514232608230813021308420321082953295538454838063845385436082405253428421213032105098829553848543906253426032823184212130321082954263608285428231213032108295904385428261823121305398936432648463426381636031)) = box11302_11_gram21_run0 := by decide +kernel

private def box11302_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram21_run0.bind (run row11302Orientation.signs 25 0x2154548342835183854253425142326082308130213084203210829532955384548380638453854360824052534284212130))).map Grid.toRows)
private def box11302_11_gram21_run32 : Option (Grid 12) := box11302_11_gram21_run32Rows.map Grid.ofRows
private theorem box11302_11_gram21_run32_eq : (box11302_11_gram21_run0.bind (run row11302Orientation.signs 25 0x2154548342835183854253425142326082308130213084203210829532955384548380638453854360824052534284212130)) = box11302_11_gram21_run32 := by decide +kernel

private theorem box11302_11_gram21_run : box11302_11_gram17_right.bind (run row11302Orientation.signs 57 0x215454834283518385425342514232608230813021308420321082953295538454838063845385436082405253428421213032105098829553848543906253426032823184212130321082954263608285428231213032108295904385428261823121305398936432648463426381636031) = box11302_11_gram21_run32 :=
  run_from_eq row11302Orientation.signs 32 25 0x215454834283518385425342514232608230813021308420321082953295538454838063845385436082405253428421213032105098829553848543906253426032823184212130321082954263608285428231213032108295904385428261823121305398936432648463426381636031 box11302_11_gram21_run0_eq (box11302_11_gram21_run32_eq)

def box11302_11_gram21 : Tree 12 := .close 57 0x215454834283518385425342514232608230813021308420321082953295538454838063845385436082405253428421213032105098829553848543906253426032823184212130321082954263608285428231213032108295904385428261823121305398936432648463426381636031
private theorem box11302_11_gram21_checked : box11302_11_gram21.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box11302_11_gram21_run (by decide +kernel)

def box11302_11_gram17 : Tree 12 := .split 15 0x321021303210213032108295908392438540213093643264504284314031 3 6 (126322935803568) box11302_11_gram18 box11302_11_gram21
private theorem box11302_11_gram17_checked : box11302_11_gram17.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box11302_11_gram17_run box11302_11_gram17_left_eq box11302_11_gram17_right_eq box11302_11_gram18_checked box11302_11_gram21_checked

private def box11302_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_11_gram22_run0 : Option (Grid 12) := box11302_11_gram22_run0Rows.map Grid.ofRows
private theorem box11302_11_gram22_run0_eq : (box11302_11_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_11_gram22_run0 := by decide +kernel

private theorem box11302_11_gram22_run : box11302_11_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_11_gram22_run0 :=
  box11302_11_gram22_run0_eq

def box11302_11_gram22 : Tree 12 := .close 3 0x432032644031
private theorem box11302_11_gram22_checked : box11302_11_gram22.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box11302_11_gram22_run (by decide +kernel)

def box11302_11_gram16 : Tree 12 := .split 0 0x0 3 4 (50188574671663) box11302_11_gram17 box11302_11_gram22
private theorem box11302_11_gram16_checked : box11302_11_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box11302_11_gram16_run box11302_11_gram16_left_eq box11302_11_gram16_right_eq box11302_11_gram17_checked box11302_11_gram22_checked

private def box11302_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram15_right.bind (run row11302Orientation.signs 32 0x815454825182845285425142426182418421613021305120321050988295326490439062854260329241824182318031403143212130321085b49364326460838463916381632163))).map Grid.toRows)
private def box11302_11_gram23_run0 : Option (Grid 12) := box11302_11_gram23_run0Rows.map Grid.ofRows
private theorem box11302_11_gram23_run0_eq : (box11302_11_gram15_right.bind (run row11302Orientation.signs 32 0x815454825182845285425142426182418421613021305120321050988295326490439062854260329241824182318031403143212130321085b49364326460838463916381632163)) = box11302_11_gram23_run0 := by decide +kernel

private def box11302_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram23_run0.bind (run row11302Orientation.signs 4 0x8154548251828452))).map Grid.toRows)
private def box11302_11_gram23_run32 : Option (Grid 12) := box11302_11_gram23_run32Rows.map Grid.ofRows
private theorem box11302_11_gram23_run32_eq : (box11302_11_gram23_run0.bind (run row11302Orientation.signs 4 0x8154548251828452)) = box11302_11_gram23_run32 := by decide +kernel

private theorem box11302_11_gram23_run : box11302_11_gram15_right.bind (run row11302Orientation.signs 36 0x815454825182845285425142426182418421613021305120321050988295326490439062854260329241824182318031403143212130321085b49364326460838463916381632163) = box11302_11_gram23_run32 :=
  run_from_eq row11302Orientation.signs 32 4 0x815454825182845285425142426182418421613021305120321050988295326490439062854260329241824182318031403143212130321085b49364326460838463916381632163 box11302_11_gram23_run0_eq (box11302_11_gram23_run32_eq)

def box11302_11_gram23 : Tree 12 := .close 36 0x815454825182845285425142426182418421613021305120321050988295326490439062854260329241824182318031403143212130321085b49364326460838463916381632163
private theorem box11302_11_gram23_checked : box11302_11_gram23.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box11302_11_gram23_run (by decide +kernel)

def box11302_11_gram15 : Tree 12 := .split 6 0x321021303210213063943264 3 6 (139631449255450) box11302_11_gram16 box11302_11_gram23
private theorem box11302_11_gram15_checked : box11302_11_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box11302_11_gram15_run box11302_11_gram15_left_eq box11302_11_gram15_right_eq box11302_11_gram16_checked box11302_11_gram23_checked

private def box11302_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_11_gram14_right.bind (run row11302Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11302_11_gram24_run0 : Option (Grid 12) := box11302_11_gram24_run0Rows.map Grid.ofRows
private theorem box11302_11_gram24_run0_eq : (box11302_11_gram14_right.bind (run row11302Orientation.signs 2 0x31203264)) = box11302_11_gram24_run0 := by decide +kernel

private theorem box11302_11_gram24_run : box11302_11_gram14_right.bind (run row11302Orientation.signs 2 0x31203264) = box11302_11_gram24_run0 :=
  box11302_11_gram24_run0_eq

def box11302_11_gram24 : Tree 12 := .close 2 0x31203264
private theorem box11302_11_gram24_checked : box11302_11_gram24.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box11302_11_gram24_run (by decide +kernel)

def box11302_11_gram14 : Tree 12 := .split 3 0x536263944362 3 4 (74881178938228) box11302_11_gram15 box11302_11_gram24
private theorem box11302_11_gram14_checked : box11302_11_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_11_gram14_run box11302_11_gram14_left_eq box11302_11_gram14_right_eq box11302_11_gram15_checked box11302_11_gram24_checked

def box11302_11_gram0 : Tree 12 := .split 4 0x321084a965422140 3 6 (113014422351686) box11302_11_gram1 box11302_11_gram14
private theorem box11302_11_gram0_checked : box11302_11_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_11_start = true :=
  Tree.checkToFrom_split_eq box11302_11_gram0_run box11302_11_gram0_left_eq box11302_11_gram0_right_eq box11302_11_gram1_checked box11302_11_gram14_checked

def box11302_11 : CoherenceTree 12 := .box box11302_11_gram0

theorem box11302_11_checked : box11302_11.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11302_11_gram0)
    box11302_11_start_eq box11302_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
