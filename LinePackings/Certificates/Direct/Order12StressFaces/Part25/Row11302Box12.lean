module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11302_12_start : Option (Grid 12) := box11302_12_startRows.map Grid.ofRows
private theorem box11302_12_start_eq : (some (angleStart row11302Pattern row11302Cuts (208221114021707, 208590549928640))) = box11302_12_start := by decide +kernel

private def box11302_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_start.bind (run row11302Orientation.signs 4 0x321084a965422140))).map Grid.toRows)
private def box11302_12_gram0_run0 : Option (Grid 12) := box11302_12_gram0_run0Rows.map Grid.ofRows
private theorem box11302_12_gram0_run0_eq : (box11302_12_start.bind (run row11302Orientation.signs 4 0x321084a965422140)) = box11302_12_gram0_run0 := by decide +kernel

private theorem box11302_12_gram0_run : box11302_12_start.bind (run row11302Orientation.signs 4 0x321084a965422140) = box11302_12_gram0_run0 :=
  box11302_12_gram0_run0_eq

private def box11302_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram0_run0 0 0 3 6 (112729784878013) false).map Grid.toRows)
private def box11302_12_gram0_left : Option (Grid 12) := box11302_12_gram0_leftRows.map Grid.ofRows
private theorem box11302_12_gram0_left_eq : splitChild? row11302Orientation.signs box11302_12_gram0_run0 0 0 3 6 (112729784878013) false = box11302_12_gram0_left := by decide +kernel

private def box11302_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram0_run0 0 0 3 6 (112729784878013) true).map Grid.toRows)
private def box11302_12_gram0_right : Option (Grid 12) := box11302_12_gram0_rightRows.map Grid.ofRows
private theorem box11302_12_gram0_right_eq : splitChild? row11302Orientation.signs box11302_12_gram0_run0 0 0 3 6 (112729784878013) true = box11302_12_gram0_right := by decide +kernel

private def box11302_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_12_gram1_run0 : Option (Grid 12) := box11302_12_gram1_run0Rows.map Grid.ofRows
private theorem box11302_12_gram1_run0_eq : (box11302_12_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_12_gram1_run0 := by decide +kernel

private theorem box11302_12_gram1_run : box11302_12_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_12_gram1_run0 :=
  box11302_12_gram1_run0_eq

private def box11302_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram1_run0 0 0 3 4 (104622441789191) false).map Grid.toRows)
private def box11302_12_gram1_left : Option (Grid 12) := box11302_12_gram1_leftRows.map Grid.ofRows
private theorem box11302_12_gram1_left_eq : splitChild? row11302Orientation.signs box11302_12_gram1_run0 0 0 3 4 (104622441789191) false = box11302_12_gram1_left := by decide +kernel

private def box11302_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram1_run0 0 0 3 4 (104622441789191) true).map Grid.toRows)
private def box11302_12_gram1_right : Option (Grid 12) := box11302_12_gram1_rightRows.map Grid.ofRows
private theorem box11302_12_gram1_right_eq : splitChild? row11302Orientation.signs box11302_12_gram1_run0 0 0 3 4 (104622441789191) true = box11302_12_gram1_right := by decide +kernel

private theorem box11302_12_gram2_run : box11302_12_gram1_left.bind (run row11302Orientation.signs 0 0x0) = box11302_12_gram1_left :=
  run_from_zero row11302Orientation.signs 0 box11302_12_gram1_left

private def box11302_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram1_left 0 0 3 6 (69658973181235) false).map Grid.toRows)
private def box11302_12_gram2_left : Option (Grid 12) := box11302_12_gram2_leftRows.map Grid.ofRows
private theorem box11302_12_gram2_left_eq : splitChild? row11302Orientation.signs box11302_12_gram1_left 0 0 3 6 (69658973181235) false = box11302_12_gram2_left := by decide +kernel

private def box11302_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram1_left 0 0 3 6 (69658973181235) true).map Grid.toRows)
private def box11302_12_gram2_right : Option (Grid 12) := box11302_12_gram2_rightRows.map Grid.ofRows
private theorem box11302_12_gram2_right_eq : splitChild? row11302Orientation.signs box11302_12_gram1_left 0 0 3 6 (69658973181235) true = box11302_12_gram2_right := by decide +kernel

private def box11302_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram2_left.bind (run row11302Orientation.signs 2 0x81636031))).map Grid.toRows)
private def box11302_12_gram3_run0 : Option (Grid 12) := box11302_12_gram3_run0Rows.map Grid.ofRows
private theorem box11302_12_gram3_run0_eq : (box11302_12_gram2_left.bind (run row11302Orientation.signs 2 0x81636031)) = box11302_12_gram3_run0 := by decide +kernel

private theorem box11302_12_gram3_run : box11302_12_gram2_left.bind (run row11302Orientation.signs 2 0x81636031) = box11302_12_gram3_run0 :=
  box11302_12_gram3_run0_eq

private def box11302_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram3_run0 0 0 3 4 (65605301636824) false).map Grid.toRows)
private def box11302_12_gram3_left : Option (Grid 12) := box11302_12_gram3_leftRows.map Grid.ofRows
private theorem box11302_12_gram3_left_eq : splitChild? row11302Orientation.signs box11302_12_gram3_run0 0 0 3 4 (65605301636824) false = box11302_12_gram3_left := by decide +kernel

private def box11302_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram3_run0 0 0 3 4 (65605301636824) true).map Grid.toRows)
private def box11302_12_gram3_right : Option (Grid 12) := box11302_12_gram3_rightRows.map Grid.ofRows
private theorem box11302_12_gram3_right_eq : splitChild? row11302Orientation.signs box11302_12_gram3_run0 0 0 3 4 (65605301636824) true = box11302_12_gram3_right := by decide +kernel

private def box11302_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram3_left.bind (run row11302Orientation.signs 15 0x543232612130632032545340324053984081854093648143504284314031))).map Grid.toRows)
private def box11302_12_gram4_run0 : Option (Grid 12) := box11302_12_gram4_run0Rows.map Grid.ofRows
private theorem box11302_12_gram4_run0_eq : (box11302_12_gram3_left.bind (run row11302Orientation.signs 15 0x543232612130632032545340324053984081854093648143504284314031)) = box11302_12_gram4_run0 := by decide +kernel

private theorem box11302_12_gram4_run : box11302_12_gram3_left.bind (run row11302Orientation.signs 15 0x543232612130632032545340324053984081854093648143504284314031) = box11302_12_gram4_run0 :=
  box11302_12_gram4_run0_eq

def box11302_12_gram4 : Tree 12 := .close 15 0x543232612130632032545340324053984081854093648143504284314031
private theorem box11302_12_gram4_checked : box11302_12_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11302_12_gram4_run (by decide +kernel)

private def box11302_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram3_right.bind (run row11302Orientation.signs 6 0x439884508540936450424031))).map Grid.toRows)
private def box11302_12_gram5_run0 : Option (Grid 12) := box11302_12_gram5_run0Rows.map Grid.ofRows
private theorem box11302_12_gram5_run0_eq : (box11302_12_gram3_right.bind (run row11302Orientation.signs 6 0x439884508540936450424031)) = box11302_12_gram5_run0 := by decide +kernel

private theorem box11302_12_gram5_run : box11302_12_gram3_right.bind (run row11302Orientation.signs 6 0x439884508540936450424031) = box11302_12_gram5_run0 :=
  box11302_12_gram5_run0_eq

def box11302_12_gram5 : Tree 12 := .close 6 0x439884508540936450424031
private theorem box11302_12_gram5_checked : box11302_12_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box11302_12_gram5_run (by decide +kernel)

def box11302_12_gram3 : Tree 12 := .split 2 0x81636031 3 4 (65605301636824) box11302_12_gram4 box11302_12_gram5
private theorem box11302_12_gram3_checked : box11302_12_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box11302_12_gram3_run box11302_12_gram3_left_eq box11302_12_gram3_right_eq box11302_12_gram4_checked box11302_12_gram5_checked

private theorem box11302_12_gram6_run : box11302_12_gram2_right.bind (run row11302Orientation.signs 0 0x0) = box11302_12_gram2_right :=
  run_from_zero row11302Orientation.signs 0 box11302_12_gram2_right

private def box11302_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram2_right 0 0 3 4 (65605301636824) false).map Grid.toRows)
private def box11302_12_gram6_left : Option (Grid 12) := box11302_12_gram6_leftRows.map Grid.ofRows
private theorem box11302_12_gram6_left_eq : splitChild? row11302Orientation.signs box11302_12_gram2_right 0 0 3 4 (65605301636824) false = box11302_12_gram6_left := by decide +kernel

private def box11302_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram2_right 0 0 3 4 (65605301636824) true).map Grid.toRows)
private def box11302_12_gram6_right : Option (Grid 12) := box11302_12_gram6_rightRows.map Grid.ofRows
private theorem box11302_12_gram6_right_eq : splitChild? row11302Orientation.signs box11302_12_gram2_right 0 0 3 4 (65605301636824) true = box11302_12_gram6_right := by decide +kernel

private def box11302_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031))).map Grid.toRows)
private def box11302_12_gram7_run0 : Option (Grid 12) := box11302_12_gram7_run0Rows.map Grid.ofRows
private theorem box11302_12_gram7_run0_eq : (box11302_12_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031)) = box11302_12_gram7_run0 := by decide +kernel

private theorem box11302_12_gram7_run : box11302_12_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031) = box11302_12_gram7_run0 :=
  box11302_12_gram7_run0_eq

private def box11302_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram7_run0 0 0 3 6 (91194379029624) false).map Grid.toRows)
private def box11302_12_gram7_left : Option (Grid 12) := box11302_12_gram7_leftRows.map Grid.ofRows
private theorem box11302_12_gram7_left_eq : splitChild? row11302Orientation.signs box11302_12_gram7_run0 0 0 3 6 (91194379029624) false = box11302_12_gram7_left := by decide +kernel

private def box11302_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram7_run0 0 0 3 6 (91194379029624) true).map Grid.toRows)
private def box11302_12_gram7_right : Option (Grid 12) := box11302_12_gram7_rightRows.map Grid.ofRows
private theorem box11302_12_gram7_right_eq : splitChild? row11302Orientation.signs box11302_12_gram7_run0 0 0 3 6 (91194379029624) true = box11302_12_gram7_right := by decide +kernel

private def box11302_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram7_left.bind (run row11302Orientation.signs 21 0x516365435143435253425142543232612130321053983254854021305398325485438431539893648163))).map Grid.toRows)
private def box11302_12_gram8_run0 : Option (Grid 12) := box11302_12_gram8_run0Rows.map Grid.ofRows
private theorem box11302_12_gram8_run0_eq : (box11302_12_gram7_left.bind (run row11302Orientation.signs 21 0x516365435143435253425142543232612130321053983254854021305398325485438431539893648163)) = box11302_12_gram8_run0 := by decide +kernel

private theorem box11302_12_gram8_run : box11302_12_gram7_left.bind (run row11302Orientation.signs 21 0x516365435143435253425142543232612130321053983254854021305398325485438431539893648163) = box11302_12_gram8_run0 :=
  box11302_12_gram8_run0_eq

def box11302_12_gram8 : Tree 12 := .close 21 0x516365435143435253425142543232612130321053983254854021305398325485438431539893648163
private theorem box11302_12_gram8_checked : box11302_12_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box11302_12_gram8_run (by decide +kernel)

private def box11302_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram7_right.bind (run row11302Orientation.signs 2 0x53989364))).map Grid.toRows)
private def box11302_12_gram9_run0 : Option (Grid 12) := box11302_12_gram9_run0Rows.map Grid.ofRows
private theorem box11302_12_gram9_run0_eq : (box11302_12_gram7_right.bind (run row11302Orientation.signs 2 0x53989364)) = box11302_12_gram9_run0 := by decide +kernel

private theorem box11302_12_gram9_run : box11302_12_gram7_right.bind (run row11302Orientation.signs 2 0x53989364) = box11302_12_gram9_run0 :=
  box11302_12_gram9_run0_eq

private def box11302_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram9_run0 0 0 3 4 (46096731560641) false).map Grid.toRows)
private def box11302_12_gram9_left : Option (Grid 12) := box11302_12_gram9_leftRows.map Grid.ofRows
private theorem box11302_12_gram9_left_eq : splitChild? row11302Orientation.signs box11302_12_gram9_run0 0 0 3 4 (46096731560641) false = box11302_12_gram9_left := by decide +kernel

private def box11302_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram9_run0 0 0 3 4 (46096731560641) true).map Grid.toRows)
private def box11302_12_gram9_right : Option (Grid 12) := box11302_12_gram9_rightRows.map Grid.ofRows
private theorem box11302_12_gram9_right_eq : splitChild? row11302Orientation.signs box11302_12_gram9_run0 0 0 3 4 (46096731560641) true = box11302_12_gram9_right := by decide +kernel

private def box11302_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram9_left.bind (run row11302Orientation.signs 7 0x3120325453989364854353428431))).map Grid.toRows)
private def box11302_12_gram10_run0 : Option (Grid 12) := box11302_12_gram10_run0Rows.map Grid.ofRows
private theorem box11302_12_gram10_run0_eq : (box11302_12_gram9_left.bind (run row11302Orientation.signs 7 0x3120325453989364854353428431)) = box11302_12_gram10_run0 := by decide +kernel

private theorem box11302_12_gram10_run : box11302_12_gram9_left.bind (run row11302Orientation.signs 7 0x3120325453989364854353428431) = box11302_12_gram10_run0 :=
  box11302_12_gram10_run0_eq

def box11302_12_gram10 : Tree 12 := .close 7 0x3120325453989364854353428431
private theorem box11302_12_gram10_checked : box11302_12_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box11302_12_gram10_run (by decide +kernel)

private def box11302_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031))).map Grid.toRows)
private def box11302_12_gram11_run0 : Option (Grid 12) := box11302_12_gram11_run0Rows.map Grid.ofRows
private theorem box11302_12_gram11_run0_eq : (box11302_12_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031)) = box11302_12_gram11_run0 := by decide +kernel

private theorem box11302_12_gram11_run : box11302_12_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031) = box11302_12_gram11_run0 :=
  box11302_12_gram11_run0_eq

def box11302_12_gram11 : Tree 12 := .close 5 0x54305398936450424031
private theorem box11302_12_gram11_checked : box11302_12_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box11302_12_gram11_run (by decide +kernel)

def box11302_12_gram9 : Tree 12 := .split 2 0x53989364 3 4 (46096731560641) box11302_12_gram10 box11302_12_gram11
private theorem box11302_12_gram9_checked : box11302_12_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box11302_12_gram9_run box11302_12_gram9_left_eq box11302_12_gram9_right_eq box11302_12_gram10_checked box11302_12_gram11_checked

def box11302_12_gram7 : Tree 12 := .split 6 0x534232108540214050424031 3 6 (91194379029624) box11302_12_gram8 box11302_12_gram9
private theorem box11302_12_gram7_checked : box11302_12_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box11302_12_gram7_run box11302_12_gram7_left_eq box11302_12_gram7_right_eq box11302_12_gram8_checked box11302_12_gram9_checked

private def box11302_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram6_right.bind (run row11302Orientation.signs 14 0x80626042428084508240823082959243603285403240936450424031))).map Grid.toRows)
private def box11302_12_gram12_run0 : Option (Grid 12) := box11302_12_gram12_run0Rows.map Grid.ofRows
private theorem box11302_12_gram12_run0_eq : (box11302_12_gram6_right.bind (run row11302Orientation.signs 14 0x80626042428084508240823082959243603285403240936450424031)) = box11302_12_gram12_run0 := by decide +kernel

private theorem box11302_12_gram12_run : box11302_12_gram6_right.bind (run row11302Orientation.signs 14 0x80626042428084508240823082959243603285403240936450424031) = box11302_12_gram12_run0 :=
  box11302_12_gram12_run0_eq

def box11302_12_gram12 : Tree 12 := .close 14 0x80626042428084508240823082959243603285403240936450424031
private theorem box11302_12_gram12_checked : box11302_12_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box11302_12_gram12_run (by decide +kernel)

def box11302_12_gram6 : Tree 12 := .split 0 0x0 3 4 (65605301636824) box11302_12_gram7 box11302_12_gram12
private theorem box11302_12_gram6_checked : box11302_12_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_12_gram6_run box11302_12_gram6_left_eq box11302_12_gram6_right_eq box11302_12_gram7_checked box11302_12_gram12_checked

def box11302_12_gram2 : Tree 12 := .split 0 0x0 3 6 (69658973181235) box11302_12_gram3 box11302_12_gram6
private theorem box11302_12_gram2_checked : box11302_12_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_12_gram2_run box11302_12_gram2_left_eq box11302_12_gram2_right_eq box11302_12_gram3_checked box11302_12_gram6_checked

private def box11302_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_12_gram13_run0 : Option (Grid 12) := box11302_12_gram13_run0Rows.map Grid.ofRows
private theorem box11302_12_gram13_run0_eq : (box11302_12_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_12_gram13_run0 := by decide +kernel

private theorem box11302_12_gram13_run : box11302_12_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_12_gram13_run0 :=
  box11302_12_gram13_run0_eq

def box11302_12_gram13 : Tree 12 := .close 1 0x3041
private theorem box11302_12_gram13_checked : box11302_12_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_12_gram13_run (by decide +kernel)

def box11302_12_gram1 : Tree 12 := .split 1 0x5362 3 4 (104622441789191) box11302_12_gram2 box11302_12_gram13
private theorem box11302_12_gram1_checked : box11302_12_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_12_gram1_run box11302_12_gram1_left_eq box11302_12_gram1_right_eq box11302_12_gram2_checked box11302_12_gram13_checked

private def box11302_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362))).map Grid.toRows)
private def box11302_12_gram14_run0 : Option (Grid 12) := box11302_12_gram14_run0Rows.map Grid.ofRows
private theorem box11302_12_gram14_run0_eq : (box11302_12_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362)) = box11302_12_gram14_run0 := by decide +kernel

private theorem box11302_12_gram14_run : box11302_12_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362) = box11302_12_gram14_run0 :=
  box11302_12_gram14_run0_eq

private def box11302_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram14_run0 0 0 3 4 (74161717366544) false).map Grid.toRows)
private def box11302_12_gram14_left : Option (Grid 12) := box11302_12_gram14_leftRows.map Grid.ofRows
private theorem box11302_12_gram14_left_eq : splitChild? row11302Orientation.signs box11302_12_gram14_run0 0 0 3 4 (74161717366544) false = box11302_12_gram14_left := by decide +kernel

private def box11302_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram14_run0 0 0 3 4 (74161717366544) true).map Grid.toRows)
private def box11302_12_gram14_right : Option (Grid 12) := box11302_12_gram14_rightRows.map Grid.ofRows
private theorem box11302_12_gram14_right_eq : splitChild? row11302Orientation.signs box11302_12_gram14_run0 0 0 3 4 (74161717366544) true = box11302_12_gram14_right := by decide +kernel

private def box11302_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram14_left.bind (run row11302Orientation.signs 3 0x213063943264))).map Grid.toRows)
private def box11302_12_gram15_run0 : Option (Grid 12) := box11302_12_gram15_run0Rows.map Grid.ofRows
private theorem box11302_12_gram15_run0_eq : (box11302_12_gram14_left.bind (run row11302Orientation.signs 3 0x213063943264)) = box11302_12_gram15_run0 := by decide +kernel

private theorem box11302_12_gram15_run : box11302_12_gram14_left.bind (run row11302Orientation.signs 3 0x213063943264) = box11302_12_gram15_run0 :=
  box11302_12_gram15_run0_eq

private def box11302_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram15_run0 0 0 3 6 (138516298769725) false).map Grid.toRows)
private def box11302_12_gram15_left : Option (Grid 12) := box11302_12_gram15_leftRows.map Grid.ofRows
private theorem box11302_12_gram15_left_eq : splitChild? row11302Orientation.signs box11302_12_gram15_run0 0 0 3 6 (138516298769725) false = box11302_12_gram15_left := by decide +kernel

private def box11302_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram15_run0 0 0 3 6 (138516298769725) true).map Grid.toRows)
private def box11302_12_gram15_right : Option (Grid 12) := box11302_12_gram15_rightRows.map Grid.ofRows
private theorem box11302_12_gram15_right_eq : splitChild? row11302Orientation.signs box11302_12_gram15_run0 0 0 3 6 (138516298769725) true = box11302_12_gram15_right := by decide +kernel

private theorem box11302_12_gram16_run : box11302_12_gram15_left.bind (run row11302Orientation.signs 0 0x0) = box11302_12_gram15_left :=
  run_from_zero row11302Orientation.signs 0 box11302_12_gram15_left

private def box11302_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram15_left 0 0 3 4 (50374939425501) false).map Grid.toRows)
private def box11302_12_gram16_left : Option (Grid 12) := box11302_12_gram16_leftRows.map Grid.ofRows
private theorem box11302_12_gram16_left_eq : splitChild? row11302Orientation.signs box11302_12_gram15_left 0 0 3 4 (50374939425501) false = box11302_12_gram16_left := by decide +kernel

private def box11302_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram15_left 0 0 3 4 (50374939425501) true).map Grid.toRows)
private def box11302_12_gram16_right : Option (Grid 12) := box11302_12_gram16_rightRows.map Grid.ofRows
private theorem box11302_12_gram16_right_eq : splitChild? row11302Orientation.signs box11302_12_gram15_left 0 0 3 4 (50374939425501) true = box11302_12_gram16_right := by decide +kernel

private def box11302_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram16_left.bind (run row11302Orientation.signs 9 0x321092438540213093643264504284314031))).map Grid.toRows)
private def box11302_12_gram17_run0 : Option (Grid 12) := box11302_12_gram17_run0Rows.map Grid.ofRows
private theorem box11302_12_gram17_run0_eq : (box11302_12_gram16_left.bind (run row11302Orientation.signs 9 0x321092438540213093643264504284314031)) = box11302_12_gram17_run0 := by decide +kernel

private theorem box11302_12_gram17_run : box11302_12_gram16_left.bind (run row11302Orientation.signs 9 0x321092438540213093643264504284314031) = box11302_12_gram17_run0 :=
  box11302_12_gram17_run0_eq

private def box11302_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram17_run0 0 0 3 6 (125623041823869) false).map Grid.toRows)
private def box11302_12_gram17_left : Option (Grid 12) := box11302_12_gram17_leftRows.map Grid.ofRows
private theorem box11302_12_gram17_left_eq : splitChild? row11302Orientation.signs box11302_12_gram17_run0 0 0 3 6 (125623041823869) false = box11302_12_gram17_left := by decide +kernel

private def box11302_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram17_run0 0 0 3 6 (125623041823869) true).map Grid.toRows)
private def box11302_12_gram17_right : Option (Grid 12) := box11302_12_gram17_rightRows.map Grid.ofRows
private theorem box11302_12_gram17_right_eq : splitChild? row11302Orientation.signs box11302_12_gram17_run0 0 0 3 6 (125623041823869) true = box11302_12_gram17_right := by decide +kernel

private def box11302_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram17_left.bind (run row11302Orientation.signs 18 0x826121308295854392435342321021303210325453428231213082953254539893648163))).map Grid.toRows)
private def box11302_12_gram18_run0 : Option (Grid 12) := box11302_12_gram18_run0Rows.map Grid.ofRows
private theorem box11302_12_gram18_run0_eq : (box11302_12_gram17_left.bind (run row11302Orientation.signs 18 0x826121308295854392435342321021303210325453428231213082953254539893648163)) = box11302_12_gram18_run0 := by decide +kernel

private theorem box11302_12_gram18_run : box11302_12_gram17_left.bind (run row11302Orientation.signs 18 0x826121308295854392435342321021303210325453428231213082953254539893648163) = box11302_12_gram18_run0 :=
  box11302_12_gram18_run0_eq

private def box11302_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram18_run0 0 0 3 4 (38481550454979) false).map Grid.toRows)
private def box11302_12_gram18_left : Option (Grid 12) := box11302_12_gram18_leftRows.map Grid.ofRows
private theorem box11302_12_gram18_left_eq : splitChild? row11302Orientation.signs box11302_12_gram18_run0 0 0 3 4 (38481550454979) false = box11302_12_gram18_left := by decide +kernel

private def box11302_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_12_gram18_run0 0 0 3 4 (38481550454979) true).map Grid.toRows)
private def box11302_12_gram18_right : Option (Grid 12) := box11302_12_gram18_rightRows.map Grid.ofRows
private theorem box11302_12_gram18_right_eq : splitChild? row11302Orientation.signs box11302_12_gram18_run0 0 0 3 4 (38481550454979) true = box11302_12_gram18_right := by decide +kernel

private def box11302_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram18_left.bind (run row11302Orientation.signs 3 0x543253989364))).map Grid.toRows)
private def box11302_12_gram19_run0 : Option (Grid 12) := box11302_12_gram19_run0Rows.map Grid.ofRows
private theorem box11302_12_gram19_run0_eq : (box11302_12_gram18_left.bind (run row11302Orientation.signs 3 0x543253989364)) = box11302_12_gram19_run0 := by decide +kernel

private theorem box11302_12_gram19_run : box11302_12_gram18_left.bind (run row11302Orientation.signs 3 0x543253989364) = box11302_12_gram19_run0 :=
  box11302_12_gram19_run0_eq

def box11302_12_gram19 : Tree 12 := .close 3 0x543253989364
private theorem box11302_12_gram19_checked : box11302_12_gram19.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box11302_12_gram19_run (by decide +kernel)

private def box11302_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram18_right.bind (run row11302Orientation.signs 13 0x2095906440539043604350436082906253425042603232414031))).map Grid.toRows)
private def box11302_12_gram20_run0 : Option (Grid 12) := box11302_12_gram20_run0Rows.map Grid.ofRows
private theorem box11302_12_gram20_run0_eq : (box11302_12_gram18_right.bind (run row11302Orientation.signs 13 0x2095906440539043604350436082906253425042603232414031)) = box11302_12_gram20_run0 := by decide +kernel

private theorem box11302_12_gram20_run : box11302_12_gram18_right.bind (run row11302Orientation.signs 13 0x2095906440539043604350436082906253425042603232414031) = box11302_12_gram20_run0 :=
  box11302_12_gram20_run0_eq

def box11302_12_gram20 : Tree 12 := .close 13 0x2095906440539043604350436082906253425042603232414031
private theorem box11302_12_gram20_checked : box11302_12_gram20.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box11302_12_gram20_run (by decide +kernel)

def box11302_12_gram18 : Tree 12 := .split 18 0x826121308295854392435342321021303210325453428231213082953254539893648163 3 4 (38481550454979) box11302_12_gram19 box11302_12_gram20
private theorem box11302_12_gram18_checked : box11302_12_gram18.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box11302_12_gram18_run box11302_12_gram18_left_eq box11302_12_gram18_right_eq box11302_12_gram19_checked box11302_12_gram20_checked

private def box11302_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram17_right.bind (run row11302Orientation.signs 32 0x318281323280823081302130321082958543806260328421217032608630321082955384718370837263806370638543608253426032823187218421213032108295538472634263854353428421213032108295426385428231213032108295854021305398936432648763846381639243))).map Grid.toRows)
private def box11302_12_gram21_run0 : Option (Grid 12) := box11302_12_gram21_run0Rows.map Grid.ofRows
private theorem box11302_12_gram21_run0_eq : (box11302_12_gram17_right.bind (run row11302Orientation.signs 32 0x318281323280823081302130321082958543806260328421217032608630321082955384718370837263806370638543608253426032823187218421213032108295538472634263854353428421213032108295426385428231213032108295854021305398936432648763846381639243)) = box11302_12_gram21_run0 := by decide +kernel

private def box11302_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram21_run0.bind (run row11302Orientation.signs 25 0x3182813232808230813021303210829585438062603284212170326086303210829553847183708372638063706385436082))).map Grid.toRows)
private def box11302_12_gram21_run32 : Option (Grid 12) := box11302_12_gram21_run32Rows.map Grid.ofRows
private theorem box11302_12_gram21_run32_eq : (box11302_12_gram21_run0.bind (run row11302Orientation.signs 25 0x3182813232808230813021303210829585438062603284212170326086303210829553847183708372638063706385436082)) = box11302_12_gram21_run32 := by decide +kernel

private theorem box11302_12_gram21_run : box11302_12_gram17_right.bind (run row11302Orientation.signs 57 0x318281323280823081302130321082958543806260328421217032608630321082955384718370837263806370638543608253426032823187218421213032108295538472634263854353428421213032108295426385428231213032108295854021305398936432648763846381639243) = box11302_12_gram21_run32 :=
  run_from_eq row11302Orientation.signs 32 25 0x318281323280823081302130321082958543806260328421217032608630321082955384718370837263806370638543608253426032823187218421213032108295538472634263854353428421213032108295426385428231213032108295854021305398936432648763846381639243 box11302_12_gram21_run0_eq (box11302_12_gram21_run32_eq)

def box11302_12_gram21 : Tree 12 := .close 57 0x318281323280823081302130321082958543806260328421217032608630321082955384718370837263806370638543608253426032823187218421213032108295538472634263854353428421213032108295426385428231213032108295854021305398936432648763846381639243
private theorem box11302_12_gram21_checked : box11302_12_gram21.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box11302_12_gram21_run (by decide +kernel)

def box11302_12_gram17 : Tree 12 := .split 9 0x321092438540213093643264504284314031 3 6 (125623041823869) box11302_12_gram18 box11302_12_gram21
private theorem box11302_12_gram17_checked : box11302_12_gram17.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box11302_12_gram17_run box11302_12_gram17_left_eq box11302_12_gram17_right_eq box11302_12_gram18_checked box11302_12_gram21_checked

private def box11302_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_12_gram22_run0 : Option (Grid 12) := box11302_12_gram22_run0Rows.map Grid.ofRows
private theorem box11302_12_gram22_run0_eq : (box11302_12_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_12_gram22_run0 := by decide +kernel

private theorem box11302_12_gram22_run : box11302_12_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_12_gram22_run0 :=
  box11302_12_gram22_run0_eq

def box11302_12_gram22 : Tree 12 := .close 3 0x432032644031
private theorem box11302_12_gram22_checked : box11302_12_gram22.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box11302_12_gram22_run (by decide +kernel)

def box11302_12_gram16 : Tree 12 := .split 0 0x0 3 4 (50374939425501) box11302_12_gram17 box11302_12_gram22
private theorem box11302_12_gram16_checked : box11302_12_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box11302_12_gram16_run box11302_12_gram16_left_eq box11302_12_gram16_right_eq box11302_12_gram17_checked box11302_12_gram22_checked

private def box11302_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram15_right.bind (run row11302Orientation.signs 32 0x21858194918451848254426354824362916284528542514261324261824184216130213032105198829532648542603292418241823143212130321085b432646083846391638163))).map Grid.toRows)
private def box11302_12_gram23_run0 : Option (Grid 12) := box11302_12_gram23_run0Rows.map Grid.ofRows
private theorem box11302_12_gram23_run0_eq : (box11302_12_gram15_right.bind (run row11302Orientation.signs 32 0x21858194918451848254426354824362916284528542514261324261824184216130213032105198829532648542603292418241823143212130321085b432646083846391638163)) = box11302_12_gram23_run0 := by decide +kernel

private def box11302_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram23_run0.bind (run row11302Orientation.signs 4 0x2185819491845184))).map Grid.toRows)
private def box11302_12_gram23_run32 : Option (Grid 12) := box11302_12_gram23_run32Rows.map Grid.ofRows
private theorem box11302_12_gram23_run32_eq : (box11302_12_gram23_run0.bind (run row11302Orientation.signs 4 0x2185819491845184)) = box11302_12_gram23_run32 := by decide +kernel

private theorem box11302_12_gram23_run : box11302_12_gram15_right.bind (run row11302Orientation.signs 36 0x21858194918451848254426354824362916284528542514261324261824184216130213032105198829532648542603292418241823143212130321085b432646083846391638163) = box11302_12_gram23_run32 :=
  run_from_eq row11302Orientation.signs 32 4 0x21858194918451848254426354824362916284528542514261324261824184216130213032105198829532648542603292418241823143212130321085b432646083846391638163 box11302_12_gram23_run0_eq (box11302_12_gram23_run32_eq)

def box11302_12_gram23 : Tree 12 := .close 36 0x21858194918451848254426354824362916284528542514261324261824184216130213032105198829532648542603292418241823143212130321085b432646083846391638163
private theorem box11302_12_gram23_checked : box11302_12_gram23.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box11302_12_gram23_run (by decide +kernel)

def box11302_12_gram15 : Tree 12 := .split 3 0x213063943264 3 6 (138516298769725) box11302_12_gram16 box11302_12_gram23
private theorem box11302_12_gram15_checked : box11302_12_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box11302_12_gram15_run box11302_12_gram15_left_eq box11302_12_gram15_right_eq box11302_12_gram16_checked box11302_12_gram23_checked

private def box11302_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_12_gram14_right.bind (run row11302Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11302_12_gram24_run0 : Option (Grid 12) := box11302_12_gram24_run0Rows.map Grid.ofRows
private theorem box11302_12_gram24_run0_eq : (box11302_12_gram14_right.bind (run row11302Orientation.signs 2 0x31203264)) = box11302_12_gram24_run0 := by decide +kernel

private theorem box11302_12_gram24_run : box11302_12_gram14_right.bind (run row11302Orientation.signs 2 0x31203264) = box11302_12_gram24_run0 :=
  box11302_12_gram24_run0_eq

def box11302_12_gram24 : Tree 12 := .close 2 0x31203264
private theorem box11302_12_gram24_checked : box11302_12_gram24.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box11302_12_gram24_run (by decide +kernel)

def box11302_12_gram14 : Tree 12 := .split 3 0x536263944362 3 4 (74161717366544) box11302_12_gram15 box11302_12_gram24
private theorem box11302_12_gram14_checked : box11302_12_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_12_gram14_run box11302_12_gram14_left_eq box11302_12_gram14_right_eq box11302_12_gram15_checked box11302_12_gram24_checked

def box11302_12_gram0 : Tree 12 := .split 4 0x321084a965422140 3 6 (112729784878013) box11302_12_gram1 box11302_12_gram14
private theorem box11302_12_gram0_checked : box11302_12_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_12_start = true :=
  Tree.checkToFrom_split_eq box11302_12_gram0_run box11302_12_gram0_left_eq box11302_12_gram0_right_eq box11302_12_gram1_checked box11302_12_gram14_checked

def box11302_12 : CoherenceTree 12 := .box box11302_12_gram0

theorem box11302_12_checked : box11302_12.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11302_12_gram0)
    box11302_12_start_eq box11302_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
