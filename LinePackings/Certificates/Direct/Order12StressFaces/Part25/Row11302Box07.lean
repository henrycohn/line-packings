module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11302_7_start : Option (Grid 12) := box11302_7_startRows.map Grid.ofRows
private theorem box11302_7_start_eq : (some (angleStart row11302Pattern row11302Cuts (206373934487043, 206743370393976))) = box11302_7_start := by decide +kernel

private def box11302_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_start.bind (run row11302Orientation.signs 4 0x5320321065422140))).map Grid.toRows)
private def box11302_7_gram0_run0 : Option (Grid 12) := box11302_7_gram0_run0Rows.map Grid.ofRows
private theorem box11302_7_gram0_run0_eq : (box11302_7_start.bind (run row11302Orientation.signs 4 0x5320321065422140)) = box11302_7_gram0_run0 := by decide +kernel

private theorem box11302_7_gram0_run : box11302_7_start.bind (run row11302Orientation.signs 4 0x5320321065422140) = box11302_7_gram0_run0 :=
  box11302_7_gram0_run0_eq

private def box11302_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram0_run0 0 0 3 6 (113944985933378) false).map Grid.toRows)
private def box11302_7_gram0_left : Option (Grid 12) := box11302_7_gram0_leftRows.map Grid.ofRows
private theorem box11302_7_gram0_left_eq : splitChild? row11302Orientation.signs box11302_7_gram0_run0 0 0 3 6 (113944985933378) false = box11302_7_gram0_left := by decide +kernel

private def box11302_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram0_run0 0 0 3 6 (113944985933378) true).map Grid.toRows)
private def box11302_7_gram0_right : Option (Grid 12) := box11302_7_gram0_rightRows.map Grid.ofRows
private theorem box11302_7_gram0_right_eq : splitChild? row11302Orientation.signs box11302_7_gram0_run0 0 0 3 6 (113944985933378) true = box11302_7_gram0_right := by decide +kernel

private def box11302_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_7_gram1_run0 : Option (Grid 12) := box11302_7_gram1_run0Rows.map Grid.ofRows
private theorem box11302_7_gram1_run0_eq : (box11302_7_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_7_gram1_run0 := by decide +kernel

private theorem box11302_7_gram1_run : box11302_7_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_7_gram1_run0 :=
  box11302_7_gram1_run0_eq

private def box11302_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram1_run0 0 0 3 4 (102186561241324) false).map Grid.toRows)
private def box11302_7_gram1_left : Option (Grid 12) := box11302_7_gram1_leftRows.map Grid.ofRows
private theorem box11302_7_gram1_left_eq : splitChild? row11302Orientation.signs box11302_7_gram1_run0 0 0 3 4 (102186561241324) false = box11302_7_gram1_left := by decide +kernel

private def box11302_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram1_run0 0 0 3 4 (102186561241324) true).map Grid.toRows)
private def box11302_7_gram1_right : Option (Grid 12) := box11302_7_gram1_rightRows.map Grid.ofRows
private theorem box11302_7_gram1_right_eq : splitChild? row11302Orientation.signs box11302_7_gram1_run0 0 0 3 4 (102186561241324) true = box11302_7_gram1_right := by decide +kernel

private def box11302_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram1_left.bind (run row11302Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11302_7_gram2_run0 : Option (Grid 12) := box11302_7_gram2_run0Rows.map Grid.ofRows
private theorem box11302_7_gram2_run0_eq : (box11302_7_gram1_left.bind (run row11302Orientation.signs 1 0x4031)) = box11302_7_gram2_run0 := by decide +kernel

private theorem box11302_7_gram2_run : box11302_7_gram1_left.bind (run row11302Orientation.signs 1 0x4031) = box11302_7_gram2_run0 :=
  box11302_7_gram2_run0_eq

private def box11302_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram2_run0 0 0 3 6 (67545793703079) false).map Grid.toRows)
private def box11302_7_gram2_left : Option (Grid 12) := box11302_7_gram2_leftRows.map Grid.ofRows
private theorem box11302_7_gram2_left_eq : splitChild? row11302Orientation.signs box11302_7_gram2_run0 0 0 3 6 (67545793703079) false = box11302_7_gram2_left := by decide +kernel

private def box11302_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram2_run0 0 0 3 6 (67545793703079) true).map Grid.toRows)
private def box11302_7_gram2_right : Option (Grid 12) := box11302_7_gram2_rightRows.map Grid.ofRows
private theorem box11302_7_gram2_right_eq : splitChild? row11302Orientation.signs box11302_7_gram2_run0 0 0 3 6 (67545793703079) true = box11302_7_gram2_right := by decide +kernel

private def box11302_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram2_left.bind (run row11302Orientation.signs 8 0x53988295854084319364816350626031))).map Grid.toRows)
private def box11302_7_gram3_run0 : Option (Grid 12) := box11302_7_gram3_run0Rows.map Grid.ofRows
private theorem box11302_7_gram3_run0_eq : (box11302_7_gram2_left.bind (run row11302Orientation.signs 8 0x53988295854084319364816350626031)) = box11302_7_gram3_run0 := by decide +kernel

private theorem box11302_7_gram3_run : box11302_7_gram2_left.bind (run row11302Orientation.signs 8 0x53988295854084319364816350626031) = box11302_7_gram3_run0 :=
  box11302_7_gram3_run0_eq

private def box11302_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram3_run0 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11302_7_gram3_left : Option (Grid 12) := box11302_7_gram3_leftRows.map Grid.ofRows
private theorem box11302_7_gram3_left_eq : splitChild? row11302Orientation.signs box11302_7_gram3_run0 0 0 3 4 (61666581357052) false = box11302_7_gram3_left := by decide +kernel

private def box11302_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram3_run0 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11302_7_gram3_right : Option (Grid 12) := box11302_7_gram3_rightRows.map Grid.ofRows
private theorem box11302_7_gram3_right_eq : splitChild? row11302Orientation.signs box11302_7_gram3_run0 0 0 3 4 (61666581357052) true = box11302_7_gram3_right := by decide +kernel

private def box11302_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram3_left.bind (run row11302Orientation.signs 8 0x32103284218482548463854353428431))).map Grid.toRows)
private def box11302_7_gram4_run0 : Option (Grid 12) := box11302_7_gram4_run0Rows.map Grid.ofRows
private theorem box11302_7_gram4_run0_eq : (box11302_7_gram3_left.bind (run row11302Orientation.signs 8 0x32103284218482548463854353428431)) = box11302_7_gram4_run0 := by decide +kernel

private theorem box11302_7_gram4_run : box11302_7_gram3_left.bind (run row11302Orientation.signs 8 0x32103284218482548463854353428431) = box11302_7_gram4_run0 :=
  box11302_7_gram4_run0_eq

def box11302_7_gram4 : Tree 12 := .close 8 0x32103284218482548463854353428431
private theorem box11302_7_gram4_checked : box11302_7_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11302_7_gram4_run (by decide +kernel)

private def box11302_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram3_right.bind (run row11302Orientation.signs 4 0x4310408550424031))).map Grid.toRows)
private def box11302_7_gram5_run0 : Option (Grid 12) := box11302_7_gram5_run0Rows.map Grid.ofRows
private theorem box11302_7_gram5_run0_eq : (box11302_7_gram3_right.bind (run row11302Orientation.signs 4 0x4310408550424031)) = box11302_7_gram5_run0 := by decide +kernel

private theorem box11302_7_gram5_run : box11302_7_gram3_right.bind (run row11302Orientation.signs 4 0x4310408550424031) = box11302_7_gram5_run0 :=
  box11302_7_gram5_run0_eq

def box11302_7_gram5 : Tree 12 := .close 4 0x4310408550424031
private theorem box11302_7_gram5_checked : box11302_7_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box11302_7_gram5_run (by decide +kernel)

def box11302_7_gram3 : Tree 12 := .split 8 0x53988295854084319364816350626031 3 4 (61666581357052) box11302_7_gram4 box11302_7_gram5
private theorem box11302_7_gram3_checked : box11302_7_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11302_7_gram3_run box11302_7_gram3_left_eq box11302_7_gram3_right_eq box11302_7_gram4_checked box11302_7_gram5_checked

private theorem box11302_7_gram6_run : box11302_7_gram2_right.bind (run row11302Orientation.signs 0 0x0) = box11302_7_gram2_right :=
  run_from_zero row11302Orientation.signs 0 box11302_7_gram2_right

private def box11302_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram2_right 0 0 3 4 (61666581357052) false).map Grid.toRows)
private def box11302_7_gram6_left : Option (Grid 12) := box11302_7_gram6_leftRows.map Grid.ofRows
private theorem box11302_7_gram6_left_eq : splitChild? row11302Orientation.signs box11302_7_gram2_right 0 0 3 4 (61666581357052) false = box11302_7_gram6_left := by decide +kernel

private def box11302_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram2_right 0 0 3 4 (61666581357052) true).map Grid.toRows)
private def box11302_7_gram6_right : Option (Grid 12) := box11302_7_gram6_rightRows.map Grid.ofRows
private theorem box11302_7_gram6_right_eq : splitChild? row11302Orientation.signs box11302_7_gram2_right 0 0 3 4 (61666581357052) true = box11302_7_gram6_right := by decide +kernel

private def box11302_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram6_left.bind (run row11302Orientation.signs 20 0x82312130321082953254827353429271726121303210213032545398854032409364814350424031))).map Grid.toRows)
private def box11302_7_gram7_run0 : Option (Grid 12) := box11302_7_gram7_run0Rows.map Grid.ofRows
private theorem box11302_7_gram7_run0_eq : (box11302_7_gram6_left.bind (run row11302Orientation.signs 20 0x82312130321082953254827353429271726121303210213032545398854032409364814350424031)) = box11302_7_gram7_run0 := by decide +kernel

private theorem box11302_7_gram7_run : box11302_7_gram6_left.bind (run row11302Orientation.signs 20 0x82312130321082953254827353429271726121303210213032545398854032409364814350424031) = box11302_7_gram7_run0 :=
  box11302_7_gram7_run0_eq

private def box11302_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram7_run0 0 0 3 6 (90745389818228) false).map Grid.toRows)
private def box11302_7_gram7_left : Option (Grid 12) := box11302_7_gram7_leftRows.map Grid.ofRows
private theorem box11302_7_gram7_left_eq : splitChild? row11302Orientation.signs box11302_7_gram7_run0 0 0 3 6 (90745389818228) false = box11302_7_gram7_left := by decide +kernel

private def box11302_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram7_run0 0 0 3 6 (90745389818228) true).map Grid.toRows)
private def box11302_7_gram7_right : Option (Grid 12) := box11302_7_gram7_rightRows.map Grid.ofRows
private theorem box11302_7_gram7_right_eq : splitChild? row11302Orientation.signs box11302_7_gram7_run0 0 0 3 6 (90745389818228) true = box11302_7_gram7_right := by decide +kernel

private def box11302_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram7_left.bind (run row11302Orientation.signs 7 0x3241213043989364845353423261))).map Grid.toRows)
private def box11302_7_gram8_run0 : Option (Grid 12) := box11302_7_gram8_run0Rows.map Grid.ofRows
private theorem box11302_7_gram8_run0_eq : (box11302_7_gram7_left.bind (run row11302Orientation.signs 7 0x3241213043989364845353423261)) = box11302_7_gram8_run0 := by decide +kernel

private theorem box11302_7_gram8_run : box11302_7_gram7_left.bind (run row11302Orientation.signs 7 0x3241213043989364845353423261) = box11302_7_gram8_run0 :=
  box11302_7_gram8_run0_eq

def box11302_7_gram8 : Tree 12 := .close 7 0x3241213043989364845353423261
private theorem box11302_7_gram8_checked : box11302_7_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box11302_7_gram8_run (by decide +kernel)

private def box11302_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram7_right.bind (run row11302Orientation.signs 31 0x5183815381625342514254324321213051203210539882959364325450438542826192418431403143212130325432105398936491628162534221303210))).map Grid.toRows)
private def box11302_7_gram9_run0 : Option (Grid 12) := box11302_7_gram9_run0Rows.map Grid.ofRows
private theorem box11302_7_gram9_run0_eq : (box11302_7_gram7_right.bind (run row11302Orientation.signs 31 0x5183815381625342514254324321213051203210539882959364325450438542826192418431403143212130325432105398936491628162534221303210)) = box11302_7_gram9_run0 := by decide +kernel

private theorem box11302_7_gram9_run : box11302_7_gram7_right.bind (run row11302Orientation.signs 31 0x5183815381625342514254324321213051203210539882959364325450438542826192418431403143212130325432105398936491628162534221303210) = box11302_7_gram9_run0 :=
  box11302_7_gram9_run0_eq

def box11302_7_gram9 : Tree 12 := .close 31 0x5183815381625342514254324321213051203210539882959364325450438542826192418431403143212130325432105398936491628162534221303210
private theorem box11302_7_gram9_checked : box11302_7_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11302_7_gram9_run (by decide +kernel)

def box11302_7_gram7 : Tree 12 := .split 20 0x82312130321082953254827353429271726121303210213032545398854032409364814350424031 3 6 (90745389818228) box11302_7_gram8 box11302_7_gram9
private theorem box11302_7_gram7_checked : box11302_7_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box11302_7_gram7_run box11302_7_gram7_left_eq box11302_7_gram7_right_eq box11302_7_gram8_checked box11302_7_gram9_checked

private def box11302_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram6_right.bind (run row11302Orientation.signs 11 0x42808240823084208295924385403240936450424031))).map Grid.toRows)
private def box11302_7_gram10_run0 : Option (Grid 12) := box11302_7_gram10_run0Rows.map Grid.ofRows
private theorem box11302_7_gram10_run0_eq : (box11302_7_gram6_right.bind (run row11302Orientation.signs 11 0x42808240823084208295924385403240936450424031)) = box11302_7_gram10_run0 := by decide +kernel

private theorem box11302_7_gram10_run : box11302_7_gram6_right.bind (run row11302Orientation.signs 11 0x42808240823084208295924385403240936450424031) = box11302_7_gram10_run0 :=
  box11302_7_gram10_run0_eq

def box11302_7_gram10 : Tree 12 := .close 11 0x42808240823084208295924385403240936450424031
private theorem box11302_7_gram10_checked : box11302_7_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box11302_7_gram10_run (by decide +kernel)

def box11302_7_gram6 : Tree 12 := .split 0 0x0 3 4 (61666581357052) box11302_7_gram7 box11302_7_gram10
private theorem box11302_7_gram6_checked : box11302_7_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_7_gram6_run box11302_7_gram6_left_eq box11302_7_gram6_right_eq box11302_7_gram7_checked box11302_7_gram10_checked

def box11302_7_gram2 : Tree 12 := .split 1 0x4031 3 6 (67545793703079) box11302_7_gram3 box11302_7_gram6
private theorem box11302_7_gram2_checked : box11302_7_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_7_gram2_run box11302_7_gram2_left_eq box11302_7_gram2_right_eq box11302_7_gram3_checked box11302_7_gram6_checked

private def box11302_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_7_gram11_run0 : Option (Grid 12) := box11302_7_gram11_run0Rows.map Grid.ofRows
private theorem box11302_7_gram11_run0_eq : (box11302_7_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_7_gram11_run0 := by decide +kernel

private theorem box11302_7_gram11_run : box11302_7_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_7_gram11_run0 :=
  box11302_7_gram11_run0_eq

def box11302_7_gram11 : Tree 12 := .close 1 0x3041
private theorem box11302_7_gram11_checked : box11302_7_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_7_gram11_run (by decide +kernel)

def box11302_7_gram1 : Tree 12 := .split 1 0x5362 3 4 (102186561241324) box11302_7_gram2 box11302_7_gram11
private theorem box11302_7_gram1_checked : box11302_7_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_7_gram1_run box11302_7_gram1_left_eq box11302_7_gram1_right_eq box11302_7_gram2_checked box11302_7_gram11_checked

private def box11302_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram0_right.bind (run row11302Orientation.signs 2 0x84634362))).map Grid.toRows)
private def box11302_7_gram12_run0 : Option (Grid 12) := box11302_7_gram12_run0Rows.map Grid.ofRows
private theorem box11302_7_gram12_run0_eq : (box11302_7_gram0_right.bind (run row11302Orientation.signs 2 0x84634362)) = box11302_7_gram12_run0 := by decide +kernel

private theorem box11302_7_gram12_run : box11302_7_gram0_right.bind (run row11302Orientation.signs 2 0x84634362) = box11302_7_gram12_run0 :=
  box11302_7_gram12_run0_eq

private def box11302_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram12_run0 0 0 3 4 (73810739464622) false).map Grid.toRows)
private def box11302_7_gram12_left : Option (Grid 12) := box11302_7_gram12_leftRows.map Grid.ofRows
private theorem box11302_7_gram12_left_eq : splitChild? row11302Orientation.signs box11302_7_gram12_run0 0 0 3 4 (73810739464622) false = box11302_7_gram12_left := by decide +kernel

private def box11302_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram12_run0 0 0 3 4 (73810739464622) true).map Grid.toRows)
private def box11302_7_gram12_right : Option (Grid 12) := box11302_7_gram12_rightRows.map Grid.ofRows
private theorem box11302_7_gram12_right_eq : splitChild? row11302Orientation.signs box11302_7_gram12_run0 0 0 3 4 (73810739464622) true = box11302_7_gram12_right := by decide +kernel

private def box11302_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram12_left.bind (run row11302Orientation.signs 4 0x2130326450424031))).map Grid.toRows)
private def box11302_7_gram13_run0 : Option (Grid 12) := box11302_7_gram13_run0Rows.map Grid.ofRows
private theorem box11302_7_gram13_run0_eq : (box11302_7_gram12_left.bind (run row11302Orientation.signs 4 0x2130326450424031)) = box11302_7_gram13_run0 := by decide +kernel

private theorem box11302_7_gram13_run : box11302_7_gram12_left.bind (run row11302Orientation.signs 4 0x2130326450424031) = box11302_7_gram13_run0 :=
  box11302_7_gram13_run0_eq

private def box11302_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram13_run0 0 0 3 6 (143312871756569) false).map Grid.toRows)
private def box11302_7_gram13_left : Option (Grid 12) := box11302_7_gram13_leftRows.map Grid.ofRows
private theorem box11302_7_gram13_left_eq : splitChild? row11302Orientation.signs box11302_7_gram13_run0 0 0 3 6 (143312871756569) false = box11302_7_gram13_left := by decide +kernel

private def box11302_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram13_run0 0 0 3 6 (143312871756569) true).map Grid.toRows)
private def box11302_7_gram13_right : Option (Grid 12) := box11302_7_gram13_rightRows.map Grid.ofRows
private theorem box11302_7_gram13_right_eq : splitChild? row11302Orientation.signs box11302_7_gram13_run0 0 0 3 6 (143312871756569) true = box11302_7_gram13_right := by decide +kernel

private def box11302_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram13_left.bind (run row11302Orientation.signs 1 0x8163))).map Grid.toRows)
private def box11302_7_gram14_run0 : Option (Grid 12) := box11302_7_gram14_run0Rows.map Grid.ofRows
private theorem box11302_7_gram14_run0_eq : (box11302_7_gram13_left.bind (run row11302Orientation.signs 1 0x8163)) = box11302_7_gram14_run0 := by decide +kernel

private theorem box11302_7_gram14_run : box11302_7_gram13_left.bind (run row11302Orientation.signs 1 0x8163) = box11302_7_gram14_run0 :=
  box11302_7_gram14_run0_eq

private def box11302_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram14_run0 0 0 3 4 (47478670468701) false).map Grid.toRows)
private def box11302_7_gram14_left : Option (Grid 12) := box11302_7_gram14_leftRows.map Grid.ofRows
private theorem box11302_7_gram14_left_eq : splitChild? row11302Orientation.signs box11302_7_gram14_run0 0 0 3 4 (47478670468701) false = box11302_7_gram14_left := by decide +kernel

private def box11302_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram14_run0 0 0 3 4 (47478670468701) true).map Grid.toRows)
private def box11302_7_gram14_right : Option (Grid 12) := box11302_7_gram14_rightRows.map Grid.ofRows
private theorem box11302_7_gram14_right_eq : splitChild? row11302Orientation.signs box11302_7_gram14_run0 0 0 3 4 (47478670468701) true = box11302_7_gram14_right := by decide +kernel

private def box11302_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram14_left.bind (run row11302Orientation.signs 23 0x82612130321032545342213032102130321082312130829532549083924353428540324053989364504284314031))).map Grid.toRows)
private def box11302_7_gram15_run0 : Option (Grid 12) := box11302_7_gram15_run0Rows.map Grid.ofRows
private theorem box11302_7_gram15_run0_eq : (box11302_7_gram14_left.bind (run row11302Orientation.signs 23 0x82612130321032545342213032102130321082312130829532549083924353428540324053989364504284314031)) = box11302_7_gram15_run0 := by decide +kernel

private theorem box11302_7_gram15_run : box11302_7_gram14_left.bind (run row11302Orientation.signs 23 0x82612130321032545342213032102130321082312130829532549083924353428540324053989364504284314031) = box11302_7_gram15_run0 :=
  box11302_7_gram15_run0_eq

private def box11302_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram15_run0 0 0 3 6 (128628928844973) false).map Grid.toRows)
private def box11302_7_gram15_left : Option (Grid 12) := box11302_7_gram15_leftRows.map Grid.ofRows
private theorem box11302_7_gram15_left_eq : splitChild? row11302Orientation.signs box11302_7_gram15_run0 0 0 3 6 (128628928844973) false = box11302_7_gram15_left := by decide +kernel

private def box11302_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_7_gram15_run0 0 0 3 6 (128628928844973) true).map Grid.toRows)
private def box11302_7_gram15_right : Option (Grid 12) := box11302_7_gram15_rightRows.map Grid.ofRows
private theorem box11302_7_gram15_right_eq : splitChild? row11302Orientation.signs box11302_7_gram15_run0 0 0 3 6 (128628928844973) true = box11302_7_gram15_right := by decide +kernel

private def box11302_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram15_left.bind (run row11302Orientation.signs 27 0x854254324281824184214321845021303210829540638043604350436082816285425042603240328261423021303254845353989364))).map Grid.toRows)
private def box11302_7_gram16_run0 : Option (Grid 12) := box11302_7_gram16_run0Rows.map Grid.ofRows
private theorem box11302_7_gram16_run0_eq : (box11302_7_gram15_left.bind (run row11302Orientation.signs 27 0x854254324281824184214321845021303210829540638043604350436082816285425042603240328261423021303254845353989364)) = box11302_7_gram16_run0 := by decide +kernel

private theorem box11302_7_gram16_run : box11302_7_gram15_left.bind (run row11302Orientation.signs 27 0x854254324281824184214321845021303210829540638043604350436082816285425042603240328261423021303254845353989364) = box11302_7_gram16_run0 :=
  box11302_7_gram16_run0_eq

def box11302_7_gram16 : Tree 12 := .close 27 0x854254324281824184214321845021303210829540638043604350436082816285425042603240328261423021303254845353989364
private theorem box11302_7_gram16_checked : box11302_7_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box11302_7_gram16_run (by decide +kernel)

private def box11302_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram15_right.bind (run row11302Orientation.signs 13 0x5098809590439062506265808560508693646083654360826031))).map Grid.toRows)
private def box11302_7_gram17_run0 : Option (Grid 12) := box11302_7_gram17_run0Rows.map Grid.ofRows
private theorem box11302_7_gram17_run0_eq : (box11302_7_gram15_right.bind (run row11302Orientation.signs 13 0x5098809590439062506265808560508693646083654360826031)) = box11302_7_gram17_run0 := by decide +kernel

private theorem box11302_7_gram17_run : box11302_7_gram15_right.bind (run row11302Orientation.signs 13 0x5098809590439062506265808560508693646083654360826031) = box11302_7_gram17_run0 :=
  box11302_7_gram17_run0_eq

def box11302_7_gram17 : Tree 12 := .close 13 0x5098809590439062506265808560508693646083654360826031
private theorem box11302_7_gram17_checked : box11302_7_gram17.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11302_7_gram17_run (by decide +kernel)

def box11302_7_gram15 : Tree 12 := .split 23 0x82612130321032545342213032102130321082312130829532549083924353428540324053989364504284314031 3 6 (128628928844973) box11302_7_gram16 box11302_7_gram17
private theorem box11302_7_gram15_checked : box11302_7_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box11302_7_gram15_run box11302_7_gram15_left_eq box11302_7_gram15_right_eq box11302_7_gram16_checked box11302_7_gram17_checked

private def box11302_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram14_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_7_gram18_run0 : Option (Grid 12) := box11302_7_gram18_run0Rows.map Grid.ofRows
private theorem box11302_7_gram18_run0_eq : (box11302_7_gram14_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_7_gram18_run0 := by decide +kernel

private theorem box11302_7_gram18_run : box11302_7_gram14_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_7_gram18_run0 :=
  box11302_7_gram18_run0_eq

def box11302_7_gram18 : Tree 12 := .close 3 0x432032644031
private theorem box11302_7_gram18_checked : box11302_7_gram18.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box11302_7_gram18_run (by decide +kernel)

def box11302_7_gram14 : Tree 12 := .split 1 0x8163 3 4 (47478670468701) box11302_7_gram15 box11302_7_gram18
private theorem box11302_7_gram14_checked : box11302_7_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box11302_7_gram14_run box11302_7_gram14_left_eq box11302_7_gram14_right_eq box11302_7_gram15_checked box11302_7_gram18_checked

private def box11302_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram13_right.bind (run row11302Orientation.signs 31 0x8542824184215421423021305120321050988295326490439062854260329241824182318031403143218540213032106394936432646083846391638163))).map Grid.toRows)
private def box11302_7_gram19_run0 : Option (Grid 12) := box11302_7_gram19_run0Rows.map Grid.ofRows
private theorem box11302_7_gram19_run0_eq : (box11302_7_gram13_right.bind (run row11302Orientation.signs 31 0x8542824184215421423021305120321050988295326490439062854260329241824182318031403143218540213032106394936432646083846391638163)) = box11302_7_gram19_run0 := by decide +kernel

private theorem box11302_7_gram19_run : box11302_7_gram13_right.bind (run row11302Orientation.signs 31 0x8542824184215421423021305120321050988295326490439062854260329241824182318031403143218540213032106394936432646083846391638163) = box11302_7_gram19_run0 :=
  box11302_7_gram19_run0_eq

def box11302_7_gram19 : Tree 12 := .close 31 0x8542824184215421423021305120321050988295326490439062854260329241824182318031403143218540213032106394936432646083846391638163
private theorem box11302_7_gram19_checked : box11302_7_gram19.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box11302_7_gram19_run (by decide +kernel)

def box11302_7_gram13 : Tree 12 := .split 4 0x2130326450424031 3 6 (143312871756569) box11302_7_gram14 box11302_7_gram19
private theorem box11302_7_gram13_checked : box11302_7_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box11302_7_gram13_run box11302_7_gram13_left_eq box11302_7_gram13_right_eq box11302_7_gram14_checked box11302_7_gram19_checked

private def box11302_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_7_gram12_right.bind (run row11302Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11302_7_gram20_run0 : Option (Grid 12) := box11302_7_gram20_run0Rows.map Grid.ofRows
private theorem box11302_7_gram20_run0_eq : (box11302_7_gram12_right.bind (run row11302Orientation.signs 2 0x31203264)) = box11302_7_gram20_run0 := by decide +kernel

private theorem box11302_7_gram20_run : box11302_7_gram12_right.bind (run row11302Orientation.signs 2 0x31203264) = box11302_7_gram20_run0 :=
  box11302_7_gram20_run0_eq

def box11302_7_gram20 : Tree 12 := .close 2 0x31203264
private theorem box11302_7_gram20_checked : box11302_7_gram20.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box11302_7_gram20_run (by decide +kernel)

def box11302_7_gram12 : Tree 12 := .split 2 0x84634362 3 4 (73810739464622) box11302_7_gram13 box11302_7_gram20
private theorem box11302_7_gram12_checked : box11302_7_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_7_gram12_run box11302_7_gram12_left_eq box11302_7_gram12_right_eq box11302_7_gram13_checked box11302_7_gram20_checked

def box11302_7_gram0 : Tree 12 := .split 4 0x5320321065422140 3 6 (113944985933378) box11302_7_gram1 box11302_7_gram12
private theorem box11302_7_gram0_checked : box11302_7_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_7_start = true :=
  Tree.checkToFrom_split_eq box11302_7_gram0_run box11302_7_gram0_left_eq box11302_7_gram0_right_eq box11302_7_gram1_checked box11302_7_gram12_checked

def box11302_7 : CoherenceTree 12 := .box box11302_7_gram0

theorem box11302_7_checked : box11302_7.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11302_7_gram0)
    box11302_7_start_eq box11302_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
