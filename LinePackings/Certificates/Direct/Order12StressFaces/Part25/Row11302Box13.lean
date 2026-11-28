module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box11302_13_start : Option (Grid 12) := box11302_13_startRows.map Grid.ofRows
private theorem box11302_13_start_eq : (some (angleStart row11302Pattern row11302Cuts (208590549928640, 208959985835573))) = box11302_13_start := by decide +kernel

private def box11302_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_start.bind (run row11302Orientation.signs 4 0x321084a965422140))).map Grid.toRows)
private def box11302_13_gram0_run0 : Option (Grid 12) := box11302_13_gram0_run0Rows.map Grid.ofRows
private theorem box11302_13_gram0_run0_eq : (box11302_13_start.bind (run row11302Orientation.signs 4 0x321084a965422140)) = box11302_13_gram0_run0 := by decide +kernel

private theorem box11302_13_gram0_run : box11302_13_start.bind (run row11302Orientation.signs 4 0x321084a965422140) = box11302_13_gram0_run0 :=
  box11302_13_gram0_run0_eq

private def box11302_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram0_run0 0 0 3 6 (112439500217778) false).map Grid.toRows)
private def box11302_13_gram0_left : Option (Grid 12) := box11302_13_gram0_leftRows.map Grid.ofRows
private theorem box11302_13_gram0_left_eq : splitChild? row11302Orientation.signs box11302_13_gram0_run0 0 0 3 6 (112439500217778) false = box11302_13_gram0_left := by decide +kernel

private def box11302_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram0_run0 0 0 3 6 (112439500217778) true).map Grid.toRows)
private def box11302_13_gram0_right : Option (Grid 12) := box11302_13_gram0_rightRows.map Grid.ofRows
private theorem box11302_13_gram0_right_eq : splitChild? row11302Orientation.signs box11302_13_gram0_run0 0 0 3 6 (112439500217778) true = box11302_13_gram0_right := by decide +kernel

private def box11302_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_13_gram1_run0 : Option (Grid 12) := box11302_13_gram1_run0Rows.map Grid.ofRows
private theorem box11302_13_gram1_run0_eq : (box11302_13_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_13_gram1_run0 := by decide +kernel

private theorem box11302_13_gram1_run : box11302_13_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_13_gram1_run0 :=
  box11302_13_gram1_run0_eq

private def box11302_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram1_run0 0 0 3 4 (105097415515507) false).map Grid.toRows)
private def box11302_13_gram1_left : Option (Grid 12) := box11302_13_gram1_leftRows.map Grid.ofRows
private theorem box11302_13_gram1_left_eq : splitChild? row11302Orientation.signs box11302_13_gram1_run0 0 0 3 4 (105097415515507) false = box11302_13_gram1_left := by decide +kernel

private def box11302_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram1_run0 0 0 3 4 (105097415515507) true).map Grid.toRows)
private def box11302_13_gram1_right : Option (Grid 12) := box11302_13_gram1_rightRows.map Grid.ofRows
private theorem box11302_13_gram1_right_eq : splitChild? row11302Orientation.signs box11302_13_gram1_run0 0 0 3 4 (105097415515507) true = box11302_13_gram1_right := by decide +kernel

private def box11302_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram1_left.bind (run row11302Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11302_13_gram2_run0 : Option (Grid 12) := box11302_13_gram2_run0Rows.map Grid.ofRows
private theorem box11302_13_gram2_run0_eq : (box11302_13_gram1_left.bind (run row11302Orientation.signs 1 0x4031)) = box11302_13_gram2_run0 := by decide +kernel

private theorem box11302_13_gram2_run : box11302_13_gram1_left.bind (run row11302Orientation.signs 1 0x4031) = box11302_13_gram2_run0 :=
  box11302_13_gram2_run0_eq

private def box11302_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram2_run0 0 0 3 6 (70060896160053) false).map Grid.toRows)
private def box11302_13_gram2_left : Option (Grid 12) := box11302_13_gram2_leftRows.map Grid.ofRows
private theorem box11302_13_gram2_left_eq : splitChild? row11302Orientation.signs box11302_13_gram2_run0 0 0 3 6 (70060896160053) false = box11302_13_gram2_left := by decide +kernel

private def box11302_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram2_run0 0 0 3 6 (70060896160053) true).map Grid.toRows)
private def box11302_13_gram2_right : Option (Grid 12) := box11302_13_gram2_rightRows.map Grid.ofRows
private theorem box11302_13_gram2_right_eq : splitChild? row11302Orientation.signs box11302_13_gram2_run0 0 0 3 6 (70060896160053) true = box11302_13_gram2_right := by decide +kernel

private def box11302_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram2_left.bind (run row11302Orientation.signs 5 0x85408431816350626031))).map Grid.toRows)
private def box11302_13_gram3_run0 : Option (Grid 12) := box11302_13_gram3_run0Rows.map Grid.ofRows
private theorem box11302_13_gram3_run0_eq : (box11302_13_gram2_left.bind (run row11302Orientation.signs 5 0x85408431816350626031)) = box11302_13_gram3_run0 := by decide +kernel

private theorem box11302_13_gram3_run : box11302_13_gram2_left.bind (run row11302Orientation.signs 5 0x85408431816350626031) = box11302_13_gram3_run0 :=
  box11302_13_gram3_run0_eq

private def box11302_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram3_run0 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11302_13_gram3_left : Option (Grid 12) := box11302_13_gram3_leftRows.map Grid.ofRows
private theorem box11302_13_gram3_left_eq : splitChild? row11302Orientation.signs box11302_13_gram3_run0 0 0 3 4 (66389853808917) false = box11302_13_gram3_left := by decide +kernel

private def box11302_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram3_run0 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11302_13_gram3_right : Option (Grid 12) := box11302_13_gram3_rightRows.map Grid.ofRows
private theorem box11302_13_gram3_right_eq : splitChild? row11302Orientation.signs box11302_13_gram3_run0 0 0 3 4 (66389853808917) true = box11302_13_gram3_right := by decide +kernel

private def box11302_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram3_left.bind (run row11302Orientation.signs 19 0x9864846386438452826182418231213063203254324053988543408153989364814353428431))).map Grid.toRows)
private def box11302_13_gram4_run0 : Option (Grid 12) := box11302_13_gram4_run0Rows.map Grid.ofRows
private theorem box11302_13_gram4_run0_eq : (box11302_13_gram3_left.bind (run row11302Orientation.signs 19 0x9864846386438452826182418231213063203254324053988543408153989364814353428431)) = box11302_13_gram4_run0 := by decide +kernel

private theorem box11302_13_gram4_run : box11302_13_gram3_left.bind (run row11302Orientation.signs 19 0x9864846386438452826182418231213063203254324053988543408153989364814353428431) = box11302_13_gram4_run0 :=
  box11302_13_gram4_run0_eq

def box11302_13_gram4 : Tree 12 := .close 19 0x9864846386438452826182418231213063203254324053988543408153989364814353428431
private theorem box11302_13_gram4_checked : box11302_13_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box11302_13_gram4_run (by decide +kernel)

private def box11302_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram3_right.bind (run row11302Orientation.signs 6 0x439884508540936450424031))).map Grid.toRows)
private def box11302_13_gram5_run0 : Option (Grid 12) := box11302_13_gram5_run0Rows.map Grid.ofRows
private theorem box11302_13_gram5_run0_eq : (box11302_13_gram3_right.bind (run row11302Orientation.signs 6 0x439884508540936450424031)) = box11302_13_gram5_run0 := by decide +kernel

private theorem box11302_13_gram5_run : box11302_13_gram3_right.bind (run row11302Orientation.signs 6 0x439884508540936450424031) = box11302_13_gram5_run0 :=
  box11302_13_gram5_run0_eq

def box11302_13_gram5 : Tree 12 := .close 6 0x439884508540936450424031
private theorem box11302_13_gram5_checked : box11302_13_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box11302_13_gram5_run (by decide +kernel)

def box11302_13_gram3 : Tree 12 := .split 5 0x85408431816350626031 3 4 (66389853808917) box11302_13_gram4 box11302_13_gram5
private theorem box11302_13_gram3_checked : box11302_13_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box11302_13_gram3_run box11302_13_gram3_left_eq box11302_13_gram3_right_eq box11302_13_gram4_checked box11302_13_gram5_checked

private theorem box11302_13_gram6_run : box11302_13_gram2_right.bind (run row11302Orientation.signs 0 0x0) = box11302_13_gram2_right :=
  run_from_zero row11302Orientation.signs 0 box11302_13_gram2_right

private def box11302_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram2_right 0 0 3 4 (66389853808917) false).map Grid.toRows)
private def box11302_13_gram6_left : Option (Grid 12) := box11302_13_gram6_leftRows.map Grid.ofRows
private theorem box11302_13_gram6_left_eq : splitChild? row11302Orientation.signs box11302_13_gram2_right 0 0 3 4 (66389853808917) false = box11302_13_gram6_left := by decide +kernel

private def box11302_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram2_right 0 0 3 4 (66389853808917) true).map Grid.toRows)
private def box11302_13_gram6_right : Option (Grid 12) := box11302_13_gram6_rightRows.map Grid.ofRows
private theorem box11302_13_gram6_right_eq : splitChild? row11302Orientation.signs box11302_13_gram2_right 0 0 3 4 (66389853808917) true = box11302_13_gram6_right := by decide +kernel

private def box11302_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031))).map Grid.toRows)
private def box11302_13_gram7_run0 : Option (Grid 12) := box11302_13_gram7_run0Rows.map Grid.ofRows
private theorem box11302_13_gram7_run0_eq : (box11302_13_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031)) = box11302_13_gram7_run0 := by decide +kernel

private theorem box11302_13_gram7_run : box11302_13_gram6_left.bind (run row11302Orientation.signs 6 0x534232108540214050424031) = box11302_13_gram7_run0 :=
  box11302_13_gram7_run0_eq

private def box11302_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram7_run0 0 0 3 6 (91250198188915) false).map Grid.toRows)
private def box11302_13_gram7_left : Option (Grid 12) := box11302_13_gram7_leftRows.map Grid.ofRows
private theorem box11302_13_gram7_left_eq : splitChild? row11302Orientation.signs box11302_13_gram7_run0 0 0 3 6 (91250198188915) false = box11302_13_gram7_left := by decide +kernel

private def box11302_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram7_run0 0 0 3 6 (91250198188915) true).map Grid.toRows)
private def box11302_13_gram7_right : Option (Grid 12) := box11302_13_gram7_rightRows.map Grid.ofRows
private theorem box11302_13_gram7_right_eq : splitChild? row11302Orientation.signs box11302_13_gram7_run0 0 0 3 6 (91250198188915) true = box11302_13_gram7_right := by decide +kernel

private def box11302_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram7_left.bind (run row11302Orientation.signs 27 0x516365435143435253425142543232612130539832548543534232612130321053983254854021305398325485438431539893648163))).map Grid.toRows)
private def box11302_13_gram8_run0 : Option (Grid 12) := box11302_13_gram8_run0Rows.map Grid.ofRows
private theorem box11302_13_gram8_run0_eq : (box11302_13_gram7_left.bind (run row11302Orientation.signs 27 0x516365435143435253425142543232612130539832548543534232612130321053983254854021305398325485438431539893648163)) = box11302_13_gram8_run0 := by decide +kernel

private theorem box11302_13_gram8_run : box11302_13_gram7_left.bind (run row11302Orientation.signs 27 0x516365435143435253425142543232612130539832548543534232612130321053983254854021305398325485438431539893648163) = box11302_13_gram8_run0 :=
  box11302_13_gram8_run0_eq

def box11302_13_gram8 : Tree 12 := .close 27 0x516365435143435253425142543232612130539832548543534232612130321053983254854021305398325485438431539893648163
private theorem box11302_13_gram8_checked : box11302_13_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box11302_13_gram8_run (by decide +kernel)

private theorem box11302_13_gram9_run : box11302_13_gram7_right.bind (run row11302Orientation.signs 0 0x0) = box11302_13_gram7_right :=
  run_from_zero row11302Orientation.signs 0 box11302_13_gram7_right

private def box11302_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram7_right 0 0 3 4 (47036072955622) false).map Grid.toRows)
private def box11302_13_gram9_left : Option (Grid 12) := box11302_13_gram9_leftRows.map Grid.ofRows
private theorem box11302_13_gram9_left_eq : splitChild? row11302Orientation.signs box11302_13_gram7_right 0 0 3 4 (47036072955622) false = box11302_13_gram9_left := by decide +kernel

private def box11302_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram7_right 0 0 3 4 (47036072955622) true).map Grid.toRows)
private def box11302_13_gram9_right : Option (Grid 12) := box11302_13_gram9_rightRows.map Grid.ofRows
private theorem box11302_13_gram9_right_eq : splitChild? row11302Orientation.signs box11302_13_gram7_right 0 0 3 4 (47036072955622) true = box11302_13_gram9_right := by decide +kernel

private def box11302_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram9_left.bind (run row11302Orientation.signs 12 0x543232103254213053983254854332405398936484314031))).map Grid.toRows)
private def box11302_13_gram10_run0 : Option (Grid 12) := box11302_13_gram10_run0Rows.map Grid.ofRows
private theorem box11302_13_gram10_run0_eq : (box11302_13_gram9_left.bind (run row11302Orientation.signs 12 0x543232103254213053983254854332405398936484314031)) = box11302_13_gram10_run0 := by decide +kernel

private theorem box11302_13_gram10_run : box11302_13_gram9_left.bind (run row11302Orientation.signs 12 0x543232103254213053983254854332405398936484314031) = box11302_13_gram10_run0 :=
  box11302_13_gram10_run0_eq

def box11302_13_gram10 : Tree 12 := .close 12 0x543232103254213053983254854332405398936484314031
private theorem box11302_13_gram10_checked : box11302_13_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box11302_13_gram10_run (by decide +kernel)

private def box11302_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031))).map Grid.toRows)
private def box11302_13_gram11_run0 : Option (Grid 12) := box11302_13_gram11_run0Rows.map Grid.ofRows
private theorem box11302_13_gram11_run0_eq : (box11302_13_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031)) = box11302_13_gram11_run0 := by decide +kernel

private theorem box11302_13_gram11_run : box11302_13_gram9_right.bind (run row11302Orientation.signs 5 0x54305398936450424031) = box11302_13_gram11_run0 :=
  box11302_13_gram11_run0_eq

def box11302_13_gram11 : Tree 12 := .close 5 0x54305398936450424031
private theorem box11302_13_gram11_checked : box11302_13_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box11302_13_gram11_run (by decide +kernel)

def box11302_13_gram9 : Tree 12 := .split 0 0x0 3 4 (47036072955622) box11302_13_gram10 box11302_13_gram11
private theorem box11302_13_gram9_checked : box11302_13_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box11302_13_gram9_run box11302_13_gram9_left_eq box11302_13_gram9_right_eq box11302_13_gram10_checked box11302_13_gram11_checked

def box11302_13_gram7 : Tree 12 := .split 6 0x534232108540214050424031 3 6 (91250198188915) box11302_13_gram8 box11302_13_gram9
private theorem box11302_13_gram7_checked : box11302_13_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box11302_13_gram7_run box11302_13_gram7_left_eq box11302_13_gram7_right_eq box11302_13_gram8_checked box11302_13_gram9_checked

private def box11302_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram6_right.bind (run row11302Orientation.signs 14 0x80626042428084508240823082959243603285403240936450424031))).map Grid.toRows)
private def box11302_13_gram12_run0 : Option (Grid 12) := box11302_13_gram12_run0Rows.map Grid.ofRows
private theorem box11302_13_gram12_run0_eq : (box11302_13_gram6_right.bind (run row11302Orientation.signs 14 0x80626042428084508240823082959243603285403240936450424031)) = box11302_13_gram12_run0 := by decide +kernel

private theorem box11302_13_gram12_run : box11302_13_gram6_right.bind (run row11302Orientation.signs 14 0x80626042428084508240823082959243603285403240936450424031) = box11302_13_gram12_run0 :=
  box11302_13_gram12_run0_eq

def box11302_13_gram12 : Tree 12 := .close 14 0x80626042428084508240823082959243603285403240936450424031
private theorem box11302_13_gram12_checked : box11302_13_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box11302_13_gram12_run (by decide +kernel)

def box11302_13_gram6 : Tree 12 := .split 0 0x0 3 4 (66389853808917) box11302_13_gram7 box11302_13_gram12
private theorem box11302_13_gram6_checked : box11302_13_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_13_gram6_run box11302_13_gram6_left_eq box11302_13_gram6_right_eq box11302_13_gram7_checked box11302_13_gram12_checked

def box11302_13_gram2 : Tree 12 := .split 1 0x4031 3 6 (70060896160053) box11302_13_gram3 box11302_13_gram6
private theorem box11302_13_gram2_checked : box11302_13_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_13_gram2_run box11302_13_gram2_left_eq box11302_13_gram2_right_eq box11302_13_gram3_checked box11302_13_gram6_checked

private def box11302_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_13_gram13_run0 : Option (Grid 12) := box11302_13_gram13_run0Rows.map Grid.ofRows
private theorem box11302_13_gram13_run0_eq : (box11302_13_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_13_gram13_run0 := by decide +kernel

private theorem box11302_13_gram13_run : box11302_13_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_13_gram13_run0 :=
  box11302_13_gram13_run0_eq

def box11302_13_gram13 : Tree 12 := .close 1 0x3041
private theorem box11302_13_gram13_checked : box11302_13_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_13_gram13_run (by decide +kernel)

def box11302_13_gram1 : Tree 12 := .split 1 0x5362 3 4 (105097415515507) box11302_13_gram2 box11302_13_gram13
private theorem box11302_13_gram1_checked : box11302_13_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_13_gram1_run box11302_13_gram1_left_eq box11302_13_gram1_right_eq box11302_13_gram2_checked box11302_13_gram13_checked

private def box11302_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362))).map Grid.toRows)
private def box11302_13_gram14_run0 : Option (Grid 12) := box11302_13_gram14_run0Rows.map Grid.ofRows
private theorem box11302_13_gram14_run0_eq : (box11302_13_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362)) = box11302_13_gram14_run0 := by decide +kernel

private theorem box11302_13_gram14_run : box11302_13_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362) = box11302_13_gram14_run0 :=
  box11302_13_gram14_run0_eq

private def box11302_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram14_run0 0 0 3 4 (73732200647279) false).map Grid.toRows)
private def box11302_13_gram14_left : Option (Grid 12) := box11302_13_gram14_leftRows.map Grid.ofRows
private theorem box11302_13_gram14_left_eq : splitChild? row11302Orientation.signs box11302_13_gram14_run0 0 0 3 4 (73732200647279) false = box11302_13_gram14_left := by decide +kernel

private def box11302_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram14_run0 0 0 3 4 (73732200647279) true).map Grid.toRows)
private def box11302_13_gram14_right : Option (Grid 12) := box11302_13_gram14_rightRows.map Grid.ofRows
private theorem box11302_13_gram14_right_eq : splitChild? row11302Orientation.signs box11302_13_gram14_run0 0 0 3 4 (73732200647279) true = box11302_13_gram14_right := by decide +kernel

private def box11302_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram14_left.bind (run row11302Orientation.signs 10 0x3210213032102130321090832130639493643264))).map Grid.toRows)
private def box11302_13_gram15_run0 : Option (Grid 12) := box11302_13_gram15_run0Rows.map Grid.ofRows
private theorem box11302_13_gram15_run0_eq : (box11302_13_gram14_left.bind (run row11302Orientation.signs 10 0x3210213032102130321090832130639493643264)) = box11302_13_gram15_run0 := by decide +kernel

private theorem box11302_13_gram15_run : box11302_13_gram14_left.bind (run row11302Orientation.signs 10 0x3210213032102130321090832130639493643264) = box11302_13_gram15_run0 :=
  box11302_13_gram15_run0_eq

private def box11302_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram15_run0 0 0 3 6 (137439122353125) false).map Grid.toRows)
private def box11302_13_gram15_left : Option (Grid 12) := box11302_13_gram15_leftRows.map Grid.ofRows
private theorem box11302_13_gram15_left_eq : splitChild? row11302Orientation.signs box11302_13_gram15_run0 0 0 3 6 (137439122353125) false = box11302_13_gram15_left := by decide +kernel

private def box11302_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram15_run0 0 0 3 6 (137439122353125) true).map Grid.toRows)
private def box11302_13_gram15_right : Option (Grid 12) := box11302_13_gram15_rightRows.map Grid.ofRows
private theorem box11302_13_gram15_right_eq : splitChild? row11302Orientation.signs box11302_13_gram15_run0 0 0 3 6 (137439122353125) true = box11302_13_gram15_right := by decide +kernel

private def box11302_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram15_left.bind (run row11302Orientation.signs 3 0xa07370636031))).map Grid.toRows)
private def box11302_13_gram16_run0 : Option (Grid 12) := box11302_13_gram16_run0Rows.map Grid.ofRows
private theorem box11302_13_gram16_run0_eq : (box11302_13_gram15_left.bind (run row11302Orientation.signs 3 0xa07370636031)) = box11302_13_gram16_run0 := by decide +kernel

private theorem box11302_13_gram16_run : box11302_13_gram15_left.bind (run row11302Orientation.signs 3 0xa07370636031) = box11302_13_gram16_run0 :=
  box11302_13_gram16_run0_eq

private def box11302_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram16_run0 0 0 3 4 (50707246374803) false).map Grid.toRows)
private def box11302_13_gram16_left : Option (Grid 12) := box11302_13_gram16_leftRows.map Grid.ofRows
private theorem box11302_13_gram16_left_eq : splitChild? row11302Orientation.signs box11302_13_gram16_run0 0 0 3 4 (50707246374803) false = box11302_13_gram16_left := by decide +kernel

private def box11302_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram16_run0 0 0 3 4 (50707246374803) true).map Grid.toRows)
private def box11302_13_gram16_right : Option (Grid 12) := box11302_13_gram16_rightRows.map Grid.ofRows
private theorem box11302_13_gram16_right_eq : splitChild? row11302Orientation.signs box11302_13_gram16_run0 0 0 3 4 (50707246374803) true = box11302_13_gram16_right := by decide +kernel

private def box11302_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram16_left.bind (run row11302Orientation.signs 10 0x3210829592438540213093643264504284314031))).map Grid.toRows)
private def box11302_13_gram17_run0 : Option (Grid 12) := box11302_13_gram17_run0Rows.map Grid.ofRows
private theorem box11302_13_gram17_run0_eq : (box11302_13_gram16_left.bind (run row11302Orientation.signs 10 0x3210829592438540213093643264504284314031)) = box11302_13_gram17_run0 := by decide +kernel

private theorem box11302_13_gram17_run : box11302_13_gram16_left.bind (run row11302Orientation.signs 10 0x3210829592438540213093643264504284314031) = box11302_13_gram17_run0 :=
  box11302_13_gram17_run0_eq

private def box11302_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram17_run0 0 0 3 6 (124939311285451) false).map Grid.toRows)
private def box11302_13_gram17_left : Option (Grid 12) := box11302_13_gram17_leftRows.map Grid.ofRows
private theorem box11302_13_gram17_left_eq : splitChild? row11302Orientation.signs box11302_13_gram17_run0 0 0 3 6 (124939311285451) false = box11302_13_gram17_left := by decide +kernel

private def box11302_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram17_run0 0 0 3 6 (124939311285451) true).map Grid.toRows)
private def box11302_13_gram17_right : Option (Grid 12) := box11302_13_gram17_rightRows.map Grid.ofRows
private theorem box11302_13_gram17_right_eq : splitChild? row11302Orientation.signs box11302_13_gram17_run0 0 0 3 6 (124939311285451) true = box11302_13_gram17_right := by decide +kernel

private def box11302_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram17_left.bind (run row11302Orientation.signs 8 0x21303210325453422130325453989364))).map Grid.toRows)
private def box11302_13_gram18_run0 : Option (Grid 12) := box11302_13_gram18_run0Rows.map Grid.ofRows
private theorem box11302_13_gram18_run0_eq : (box11302_13_gram17_left.bind (run row11302Orientation.signs 8 0x21303210325453422130325453989364)) = box11302_13_gram18_run0 := by decide +kernel

private theorem box11302_13_gram18_run : box11302_13_gram17_left.bind (run row11302Orientation.signs 8 0x21303210325453422130325453989364) = box11302_13_gram18_run0 :=
  box11302_13_gram18_run0_eq

private def box11302_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram18_run0 0 0 3 4 (39194769238565) false).map Grid.toRows)
private def box11302_13_gram18_left : Option (Grid 12) := box11302_13_gram18_leftRows.map Grid.ofRows
private theorem box11302_13_gram18_left_eq : splitChild? row11302Orientation.signs box11302_13_gram18_run0 0 0 3 4 (39194769238565) false = box11302_13_gram18_left := by decide +kernel

private def box11302_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_13_gram18_run0 0 0 3 4 (39194769238565) true).map Grid.toRows)
private def box11302_13_gram18_right : Option (Grid 12) := box11302_13_gram18_rightRows.map Grid.ofRows
private theorem box11302_13_gram18_right_eq : splitChild? row11302Orientation.signs box11302_13_gram18_run0 0 0 3 4 (39194769238565) true = box11302_13_gram18_right := by decide +kernel

private def box11302_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram18_left.bind (run row11302Orientation.signs 9 0x326432544253534254325398936485433210))).map Grid.toRows)
private def box11302_13_gram19_run0 : Option (Grid 12) := box11302_13_gram19_run0Rows.map Grid.ofRows
private theorem box11302_13_gram19_run0_eq : (box11302_13_gram18_left.bind (run row11302Orientation.signs 9 0x326432544253534254325398936485433210)) = box11302_13_gram19_run0 := by decide +kernel

private theorem box11302_13_gram19_run : box11302_13_gram18_left.bind (run row11302Orientation.signs 9 0x326432544253534254325398936485433210) = box11302_13_gram19_run0 :=
  box11302_13_gram19_run0_eq

def box11302_13_gram19 : Tree 12 := .close 9 0x326432544253534254325398936485433210
private theorem box11302_13_gram19_checked : box11302_13_gram19.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box11302_13_gram19_run (by decide +kernel)

private def box11302_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram18_right.bind (run row11302Orientation.signs 5 0x54305398936450424031))).map Grid.toRows)
private def box11302_13_gram20_run0 : Option (Grid 12) := box11302_13_gram20_run0Rows.map Grid.ofRows
private theorem box11302_13_gram20_run0_eq : (box11302_13_gram18_right.bind (run row11302Orientation.signs 5 0x54305398936450424031)) = box11302_13_gram20_run0 := by decide +kernel

private theorem box11302_13_gram20_run : box11302_13_gram18_right.bind (run row11302Orientation.signs 5 0x54305398936450424031) = box11302_13_gram20_run0 :=
  box11302_13_gram20_run0_eq

def box11302_13_gram20 : Tree 12 := .close 5 0x54305398936450424031
private theorem box11302_13_gram20_checked : box11302_13_gram20.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box11302_13_gram20_run (by decide +kernel)

def box11302_13_gram18 : Tree 12 := .split 8 0x21303210325453422130325453989364 3 4 (39194769238565) box11302_13_gram19 box11302_13_gram20
private theorem box11302_13_gram18_checked : box11302_13_gram18.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box11302_13_gram18_run box11302_13_gram18_left_eq box11302_13_gram18_right_eq box11302_13_gram19_checked box11302_13_gram20_checked

private def box11302_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram17_right.bind (run row11302Orientation.signs 32 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b1837183518370838273816380637063854360829062534251426032726182318421217032608730863061303210b398b0988295b9855384718370837263426380637063854360825342823184218730213051203210509882957083807342637063854360829062534282318421213032108295426360828542603282312130321082959043854282618231213053989364326460838763846342638163))).map Grid.toRows)
private def box11302_13_gram21_run0 : Option (Grid 12) := box11302_13_gram21_run0Rows.map Grid.ofRows
private theorem box11302_13_gram21_run0_eq : (box11302_13_gram17_right.bind (run row11302Orientation.signs 32 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b1837183518370838273816380637063854360829062534251426032726182318421217032608730863061303210b398b0988295b9855384718370837263426380637063854360825342823184218730213051203210509882957083807342637063854360829062534282318421213032108295426360828542603282312130321082959043854282618231213053989364326460838763846342638163)) = box11302_13_gram21_run0 := by decide +kernel

private def box11302_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram21_run0.bind (run row11302Orientation.signs 32 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b1837183518370838273816380637063854360829062534251426032726182318421217032608730863061303210b398b0988295b98553847183708372634263806370638543608253428231842187302130512032105098829570838073))).map Grid.toRows)
private def box11302_13_gram21_run32 : Option (Grid 12) := box11302_13_gram21_run32Rows.map Grid.ofRows
private theorem box11302_13_gram21_run32_eq : (box11302_13_gram21_run0.bind (run row11302Orientation.signs 32 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b1837183518370838273816380637063854360829062534251426032726182318421217032608730863061303210b398b0988295b98553847183708372634263806370638543608253428231842187302130512032105098829570838073)) = box11302_13_gram21_run32 := by decide +kernel

private def box11302_13_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram21_run32.bind (run row11302Orientation.signs 32 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b18371835183708382738163806370638543608290625342514260327261))).map Grid.toRows)
private def box11302_13_gram21_run64 : Option (Grid 12) := box11302_13_gram21_run64Rows.map Grid.ofRows
private theorem box11302_13_gram21_run64_eq : (box11302_13_gram21_run32.bind (run row11302Orientation.signs 32 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b18371835183708382738163806370638543608290625342514260327261)) = box11302_13_gram21_run64 := by decide +kernel

private def box11302_13_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram21_run64.bind (run row11302Orientation.signs 9 0xb182b172b720b120b285b0a4827372638153))).map Grid.toRows)
private def box11302_13_gram21_run96 : Option (Grid 12) := box11302_13_gram21_run96Rows.map Grid.ofRows
private theorem box11302_13_gram21_run96_eq : (box11302_13_gram21_run64.bind (run row11302Orientation.signs 9 0xb182b172b720b120b285b0a4827372638153)) = box11302_13_gram21_run96 := by decide +kernel

private theorem box11302_13_gram21_run : box11302_13_gram17_right.bind (run row11302Orientation.signs 105 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b1837183518370838273816380637063854360829062534251426032726182318421217032608730863061303210b398b0988295b9855384718370837263426380637063854360825342823184218730213051203210509882957083807342637063854360829062534282318421213032108295426360828542603282312130321082959043854282618231213053989364326460838763846342638163) = box11302_13_gram21_run96 :=
  run_from_eq row11302Orientation.signs 32 73 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b1837183518370838273816380637063854360829062534251426032726182318421217032608730863061303210b398b0988295b9855384718370837263426380637063854360825342823184218730213051203210509882957083807342637063854360829062534282318421213032108295426360828542603282312130321082959043854282618231213053989364326460838763846342638163 box11302_13_gram21_run0_eq (run_from_eq row11302Orientation.signs 32 41 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b1837183518370838273816380637063854360829062534251426032726182318421217032608730863061303210b398b0988295b98553847183708372634263806370638543608253428231842187302130512032105098829570838073 box11302_13_gram21_run32_eq (run_from_eq row11302Orientation.signs 32 9 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b18371835183708382738163806370638543608290625342514260327261 box11302_13_gram21_run64_eq (box11302_13_gram21_run96_eq)))

def box11302_13_gram21 : Tree 12 := .close 105 0xb182b172b720b120b285b0a482737263815385438452534251427261b2518421542132608730613021303210a09782955384b483b1837183518370838273816380637063854360829062534251426032726182318421217032608730863061303210b398b0988295b9855384718370837263426380637063854360825342823184218730213051203210509882957083807342637063854360829062534282318421213032108295426360828542603282312130321082959043854282618231213053989364326460838763846342638163
private theorem box11302_13_gram21_checked : box11302_13_gram21.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box11302_13_gram21_run (by decide +kernel)

def box11302_13_gram17 : Tree 12 := .split 10 0x3210829592438540213093643264504284314031 3 6 (124939311285451) box11302_13_gram18 box11302_13_gram21
private theorem box11302_13_gram17_checked : box11302_13_gram17.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box11302_13_gram17_run box11302_13_gram17_left_eq box11302_13_gram17_right_eq box11302_13_gram18_checked box11302_13_gram21_checked

private def box11302_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_13_gram22_run0 : Option (Grid 12) := box11302_13_gram22_run0Rows.map Grid.ofRows
private theorem box11302_13_gram22_run0_eq : (box11302_13_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_13_gram22_run0 := by decide +kernel

private theorem box11302_13_gram22_run : box11302_13_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_13_gram22_run0 :=
  box11302_13_gram22_run0_eq

def box11302_13_gram22 : Tree 12 := .close 3 0x432032644031
private theorem box11302_13_gram22_checked : box11302_13_gram22.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box11302_13_gram22_run (by decide +kernel)

def box11302_13_gram16 : Tree 12 := .split 3 0xa07370636031 3 4 (50707246374803) box11302_13_gram17 box11302_13_gram22
private theorem box11302_13_gram16_checked : box11302_13_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box11302_13_gram16_run box11302_13_gram16_left_eq box11302_13_gram16_right_eq box11302_13_gram17_checked box11302_13_gram22_checked

private def box11302_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram15_right.bind (run row11302Orientation.signs 32 0x31202186829586946194918432649162845285424261824184214321613021303210829532648542603292418241823143212130321085b4326460838463916381632163))).map Grid.toRows)
private def box11302_13_gram23_run0 : Option (Grid 12) := box11302_13_gram23_run0Rows.map Grid.ofRows
private theorem box11302_13_gram23_run0_eq : (box11302_13_gram15_right.bind (run row11302Orientation.signs 32 0x31202186829586946194918432649162845285424261824184214321613021303210829532648542603292418241823143212130321085b4326460838463916381632163)) = box11302_13_gram23_run0 := by decide +kernel

private def box11302_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram23_run0.bind (run row11302Orientation.signs 2 0x31202186))).map Grid.toRows)
private def box11302_13_gram23_run32 : Option (Grid 12) := box11302_13_gram23_run32Rows.map Grid.ofRows
private theorem box11302_13_gram23_run32_eq : (box11302_13_gram23_run0.bind (run row11302Orientation.signs 2 0x31202186)) = box11302_13_gram23_run32 := by decide +kernel

private theorem box11302_13_gram23_run : box11302_13_gram15_right.bind (run row11302Orientation.signs 34 0x31202186829586946194918432649162845285424261824184214321613021303210829532648542603292418241823143212130321085b4326460838463916381632163) = box11302_13_gram23_run32 :=
  run_from_eq row11302Orientation.signs 32 2 0x31202186829586946194918432649162845285424261824184214321613021303210829532648542603292418241823143212130321085b4326460838463916381632163 box11302_13_gram23_run0_eq (box11302_13_gram23_run32_eq)

def box11302_13_gram23 : Tree 12 := .close 34 0x31202186829586946194918432649162845285424261824184214321613021303210829532648542603292418241823143212130321085b4326460838463916381632163
private theorem box11302_13_gram23_checked : box11302_13_gram23.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box11302_13_gram23_run (by decide +kernel)

def box11302_13_gram15 : Tree 12 := .split 10 0x3210213032102130321090832130639493643264 3 6 (137439122353125) box11302_13_gram16 box11302_13_gram23
private theorem box11302_13_gram15_checked : box11302_13_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box11302_13_gram15_run box11302_13_gram15_left_eq box11302_13_gram15_right_eq box11302_13_gram16_checked box11302_13_gram23_checked

private def box11302_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_13_gram14_right.bind (run row11302Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11302_13_gram24_run0 : Option (Grid 12) := box11302_13_gram24_run0Rows.map Grid.ofRows
private theorem box11302_13_gram24_run0_eq : (box11302_13_gram14_right.bind (run row11302Orientation.signs 2 0x31203264)) = box11302_13_gram24_run0 := by decide +kernel

private theorem box11302_13_gram24_run : box11302_13_gram14_right.bind (run row11302Orientation.signs 2 0x31203264) = box11302_13_gram24_run0 :=
  box11302_13_gram24_run0_eq

def box11302_13_gram24 : Tree 12 := .close 2 0x31203264
private theorem box11302_13_gram24_checked : box11302_13_gram24.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box11302_13_gram24_run (by decide +kernel)

def box11302_13_gram14 : Tree 12 := .split 3 0x536263944362 3 4 (73732200647279) box11302_13_gram15 box11302_13_gram24
private theorem box11302_13_gram14_checked : box11302_13_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_13_gram14_run box11302_13_gram14_left_eq box11302_13_gram14_right_eq box11302_13_gram15_checked box11302_13_gram24_checked

def box11302_13_gram0 : Tree 12 := .split 4 0x321084a965422140 3 6 (112439500217778) box11302_13_gram1 box11302_13_gram14
private theorem box11302_13_gram0_checked : box11302_13_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_13_start = true :=
  Tree.checkToFrom_split_eq box11302_13_gram0_run box11302_13_gram0_left_eq box11302_13_gram0_right_eq box11302_13_gram1_checked box11302_13_gram14_checked

def box11302_13 : CoherenceTree 12 := .box box11302_13_gram0

theorem box11302_13_checked : box11302_13.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box11302_13_gram0)
    box11302_13_start_eq box11302_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
