module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box10672_1_start : Option (Grid 12) := box10672_1_startRows.map Grid.ofRows
private theorem box10672_1_start_eq : (some (angleStart row10672Pattern row10672Cuts (204157319045446, 204526754952379))) = box10672_1_start := by decide +kernel

private def box10672_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_start.bind (run row10672Orientation.signs 9 0x903140312130431032104391904140312130))).map Grid.toRows)
private def box10672_1_gram0_run0 : Option (Grid 12) := box10672_1_gram0_run0Rows.map Grid.ofRows
private theorem box10672_1_gram0_run0_eq : (box10672_1_start.bind (run row10672Orientation.signs 9 0x903140312130431032104391904140312130)) = box10672_1_gram0_run0 := by decide +kernel

private theorem box10672_1_gram0_run : box10672_1_start.bind (run row10672Orientation.signs 9 0x903140312130431032104391904140312130) = box10672_1_gram0_run0 :=
  box10672_1_gram0_run0_eq

private def box10672_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram0_run0 0 0 1 10 (112005162850217) false).map Grid.toRows)
private def box10672_1_gram0_left : Option (Grid 12) := box10672_1_gram0_leftRows.map Grid.ofRows
private theorem box10672_1_gram0_left_eq : splitChild? row10672Orientation.signs box10672_1_gram0_run0 0 0 1 10 (112005162850217) false = box10672_1_gram0_left := by decide +kernel

private def box10672_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram0_run0 0 0 1 10 (112005162850217) true).map Grid.toRows)
private def box10672_1_gram0_right : Option (Grid 12) := box10672_1_gram0_rightRows.map Grid.ofRows
private theorem box10672_1_gram0_right_eq : splitChild? row10672Orientation.signs box10672_1_gram0_run0 0 0 1 10 (112005162850217) true = box10672_1_gram0_right := by decide +kernel

private def box10672_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram0_left.bind (run row10672Orientation.signs 14 0xa093a3948143a97143104031431040314310a791a971a34140314310))).map Grid.toRows)
private def box10672_1_gram1_run0 : Option (Grid 12) := box10672_1_gram1_run0Rows.map Grid.ofRows
private theorem box10672_1_gram1_run0_eq : (box10672_1_gram0_left.bind (run row10672Orientation.signs 14 0xa093a3948143a97143104031431040314310a791a971a34140314310)) = box10672_1_gram1_run0 := by decide +kernel

private theorem box10672_1_gram1_run : box10672_1_gram0_left.bind (run row10672Orientation.signs 14 0xa093a3948143a97143104031431040314310a791a971a34140314310) = box10672_1_gram1_run0 :=
  box10672_1_gram1_run0_eq

private def box10672_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram1_run0 0 0 1 8 (147893724525307) false).map Grid.toRows)
private def box10672_1_gram1_left : Option (Grid 12) := box10672_1_gram1_leftRows.map Grid.ofRows
private theorem box10672_1_gram1_left_eq : splitChild? row10672Orientation.signs box10672_1_gram1_run0 0 0 1 8 (147893724525307) false = box10672_1_gram1_left := by decide +kernel

private def box10672_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram1_run0 0 0 1 8 (147893724525307) true).map Grid.toRows)
private def box10672_1_gram1_right : Option (Grid 12) := box10672_1_gram1_rightRows.map Grid.ofRows
private theorem box10672_1_gram1_right_eq : splitChild? row10672Orientation.signs box10672_1_gram1_run0 0 0 1 8 (147893724525307) true = box10672_1_gram1_right := by decide +kernel

private def box10672_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram1_left.bind (run row10672Orientation.signs 10 0x9084906292a1804140319184814360a24381a081))).map Grid.toRows)
private def box10672_1_gram2_run0 : Option (Grid 12) := box10672_1_gram2_run0Rows.map Grid.ofRows
private theorem box10672_1_gram2_run0_eq : (box10672_1_gram1_left.bind (run row10672Orientation.signs 10 0x9084906292a1804140319184814360a24381a081)) = box10672_1_gram2_run0 := by decide +kernel

private theorem box10672_1_gram2_run : box10672_1_gram1_left.bind (run row10672Orientation.signs 10 0x9084906292a1804140319184814360a24381a081) = box10672_1_gram2_run0 :=
  box10672_1_gram2_run0_eq

def box10672_1_gram2 : Tree 12 := .close 10 0x9084906292a1804140319184814360a24381a081
private theorem box10672_1_gram2_checked : box10672_1_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_1_gram2_run (by decide +kernel)

private def box10672_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram1_right.bind (run row10672Orientation.signs 2 0x71939184))).map Grid.toRows)
private def box10672_1_gram3_run0 : Option (Grid 12) := box10672_1_gram3_run0Rows.map Grid.ofRows
private theorem box10672_1_gram3_run0_eq : (box10672_1_gram1_right.bind (run row10672Orientation.signs 2 0x71939184)) = box10672_1_gram3_run0 := by decide +kernel

private theorem box10672_1_gram3_run : box10672_1_gram1_right.bind (run row10672Orientation.signs 2 0x71939184) = box10672_1_gram3_run0 :=
  box10672_1_gram3_run0_eq

private def box10672_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram3_run0 0 0 1 10 (65744366799136) false).map Grid.toRows)
private def box10672_1_gram3_left : Option (Grid 12) := box10672_1_gram3_leftRows.map Grid.ofRows
private theorem box10672_1_gram3_left_eq : splitChild? row10672Orientation.signs box10672_1_gram3_run0 0 0 1 10 (65744366799136) false = box10672_1_gram3_left := by decide +kernel

private def box10672_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram3_run0 0 0 1 10 (65744366799136) true).map Grid.toRows)
private def box10672_1_gram3_right : Option (Grid 12) := box10672_1_gram3_rightRows.map Grid.ofRows
private theorem box10672_1_gram3_right_eq : splitChild? row10672Orientation.signs box10672_1_gram3_run0 0 0 1 10 (65744366799136) true = box10672_1_gram3_right := by decide +kernel

private def box10672_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram3_left.bind (run row10672Orientation.signs 15 0x726172312130321061a76197217661a497a172a1a79164a964a86197a971))).map Grid.toRows)
private def box10672_1_gram4_run0 : Option (Grid 12) := box10672_1_gram4_run0Rows.map Grid.ofRows
private theorem box10672_1_gram4_run0_eq : (box10672_1_gram3_left.bind (run row10672Orientation.signs 15 0x726172312130321061a76197217661a497a172a1a79164a964a86197a971)) = box10672_1_gram4_run0 := by decide +kernel

private theorem box10672_1_gram4_run : box10672_1_gram3_left.bind (run row10672Orientation.signs 15 0x726172312130321061a76197217661a497a172a1a79164a964a86197a971) = box10672_1_gram4_run0 :=
  box10672_1_gram4_run0_eq

def box10672_1_gram4 : Tree 12 := .close 15 0x726172312130321061a76197217661a497a172a1a79164a964a86197a971
private theorem box10672_1_gram4_checked : box10672_1_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box10672_1_gram4_run (by decide +kernel)

private def box10672_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram3_right.bind (run row10672Orientation.signs 2 0xa971a041))).map Grid.toRows)
private def box10672_1_gram5_run0 : Option (Grid 12) := box10672_1_gram5_run0Rows.map Grid.ofRows
private theorem box10672_1_gram5_run0_eq : (box10672_1_gram3_right.bind (run row10672Orientation.signs 2 0xa971a041)) = box10672_1_gram5_run0 := by decide +kernel

private theorem box10672_1_gram5_run : box10672_1_gram3_right.bind (run row10672Orientation.signs 2 0xa971a041) = box10672_1_gram5_run0 :=
  box10672_1_gram5_run0_eq

private def box10672_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram5_run0 0 0 1 8 (176210239738843) false).map Grid.toRows)
private def box10672_1_gram5_left : Option (Grid 12) := box10672_1_gram5_leftRows.map Grid.ofRows
private theorem box10672_1_gram5_left_eq : splitChild? row10672Orientation.signs box10672_1_gram5_run0 0 0 1 8 (176210239738843) false = box10672_1_gram5_left := by decide +kernel

private def box10672_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram5_run0 0 0 1 8 (176210239738843) true).map Grid.toRows)
private def box10672_1_gram5_right : Option (Grid 12) := box10672_1_gram5_rightRows.map Grid.ofRows
private theorem box10672_1_gram5_right_eq : splitChild? row10672Orientation.signs box10672_1_gram5_run0 0 0 1 8 (176210239738843) true = box10672_1_gram5_right := by decide +kernel

private def box10672_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram5_left.bind (run row10672Orientation.signs 21 0x90629231213060a8869493849084403132a064a8a296a89492a1a3914391a971a94191844381a0818031))).map Grid.toRows)
private def box10672_1_gram6_run0 : Option (Grid 12) := box10672_1_gram6_run0Rows.map Grid.ofRows
private theorem box10672_1_gram6_run0_eq : (box10672_1_gram5_left.bind (run row10672Orientation.signs 21 0x90629231213060a8869493849084403132a064a8a296a89492a1a3914391a971a94191844381a0818031)) = box10672_1_gram6_run0 := by decide +kernel

private theorem box10672_1_gram6_run : box10672_1_gram5_left.bind (run row10672Orientation.signs 21 0x90629231213060a8869493849084403132a064a8a296a89492a1a3914391a971a94191844381a0818031) = box10672_1_gram6_run0 :=
  box10672_1_gram6_run0_eq

def box10672_1_gram6 : Tree 12 := .close 21 0x90629231213060a8869493849084403132a064a8a296a89492a1a3914391a971a94191844381a0818031
private theorem box10672_1_gram6_checked : box10672_1_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box10672_1_gram6_run (by decide +kernel)

private def box10672_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram5_right.bind (run row10672Orientation.signs 8 0x91a7a194719397a1a971a941a1949184))).map Grid.toRows)
private def box10672_1_gram7_run0 : Option (Grid 12) := box10672_1_gram7_run0Rows.map Grid.ofRows
private theorem box10672_1_gram7_run0_eq : (box10672_1_gram5_right.bind (run row10672Orientation.signs 8 0x91a7a194719397a1a971a941a1949184)) = box10672_1_gram7_run0 := by decide +kernel

private theorem box10672_1_gram7_run : box10672_1_gram5_right.bind (run row10672Orientation.signs 8 0x91a7a194719397a1a971a941a1949184) = box10672_1_gram7_run0 :=
  box10672_1_gram7_run0_eq

def box10672_1_gram7 : Tree 12 := .close 8 0x91a7a194719397a1a971a941a1949184
private theorem box10672_1_gram7_checked : box10672_1_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box10672_1_gram7_run (by decide +kernel)

def box10672_1_gram5 : Tree 12 := .split 2 0xa971a041 1 8 (176210239738843) box10672_1_gram6 box10672_1_gram7
private theorem box10672_1_gram5_checked : box10672_1_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_1_gram5_run box10672_1_gram5_left_eq box10672_1_gram5_right_eq box10672_1_gram6_checked box10672_1_gram7_checked

def box10672_1_gram3 : Tree 12 := .split 2 0x71939184 1 10 (65744366799136) box10672_1_gram4 box10672_1_gram5
private theorem box10672_1_gram3_checked : box10672_1_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_1_gram3_run box10672_1_gram3_left_eq box10672_1_gram3_right_eq box10672_1_gram4_checked box10672_1_gram5_checked

def box10672_1_gram1 : Tree 12 := .split 14 0xa093a3948143a97143104031431040314310a791a971a34140314310 1 8 (147893724525307) box10672_1_gram2 box10672_1_gram3
private theorem box10672_1_gram1_checked : box10672_1_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_1_gram1_run box10672_1_gram1_left_eq box10672_1_gram1_right_eq box10672_1_gram2_checked box10672_1_gram3_checked

private def box10672_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram0_right.bind (run row10672Orientation.signs 8 0x43108143403143104031431040314310))).map Grid.toRows)
private def box10672_1_gram8_run0 : Option (Grid 12) := box10672_1_gram8_run0Rows.map Grid.ofRows
private theorem box10672_1_gram8_run0_eq : (box10672_1_gram0_right.bind (run row10672Orientation.signs 8 0x43108143403143104031431040314310)) = box10672_1_gram8_run0 := by decide +kernel

private theorem box10672_1_gram8_run : box10672_1_gram0_right.bind (run row10672Orientation.signs 8 0x43108143403143104031431040314310) = box10672_1_gram8_run0 :=
  box10672_1_gram8_run0_eq

private def box10672_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram8_run0 0 0 1 8 (147893724525307) false).map Grid.toRows)
private def box10672_1_gram8_left : Option (Grid 12) := box10672_1_gram8_leftRows.map Grid.ofRows
private theorem box10672_1_gram8_left_eq : splitChild? row10672Orientation.signs box10672_1_gram8_run0 0 0 1 8 (147893724525307) false = box10672_1_gram8_left := by decide +kernel

private def box10672_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram8_run0 0 0 1 8 (147893724525307) true).map Grid.toRows)
private def box10672_1_gram8_right : Option (Grid 12) := box10672_1_gram8_rightRows.map Grid.ofRows
private theorem box10672_1_gram8_right_eq : splitChild? row10672Orientation.signs box10672_1_gram8_run0 0 0 1 8 (147893724525307) true = box10672_1_gram8_right := by decide +kernel

private def box10672_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_1_gram9_run0 : Option (Grid 12) := box10672_1_gram9_run0Rows.map Grid.ofRows
private theorem box10672_1_gram9_run0_eq : (box10672_1_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_1_gram9_run0 := by decide +kernel

private theorem box10672_1_gram9_run : box10672_1_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_1_gram9_run0 :=
  box10672_1_gram9_run0_eq

def box10672_1_gram9 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_1_gram9_checked : box10672_1_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box10672_1_gram9_run (by decide +kernel)

private def box10672_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram8_right.bind (run row10672Orientation.signs 2 0x71939184))).map Grid.toRows)
private def box10672_1_gram10_run0 : Option (Grid 12) := box10672_1_gram10_run0Rows.map Grid.ofRows
private theorem box10672_1_gram10_run0_eq : (box10672_1_gram8_right.bind (run row10672Orientation.signs 2 0x71939184)) = box10672_1_gram10_run0 := by decide +kernel

private theorem box10672_1_gram10_run : box10672_1_gram8_right.bind (run row10672Orientation.signs 2 0x71939184) = box10672_1_gram10_run0 :=
  box10672_1_gram10_run0_eq

private def box10672_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram10_run0 0 0 1 10 (158265958901298) false).map Grid.toRows)
private def box10672_1_gram10_left : Option (Grid 12) := box10672_1_gram10_leftRows.map Grid.ofRows
private theorem box10672_1_gram10_left_eq : splitChild? row10672Orientation.signs box10672_1_gram10_run0 0 0 1 10 (158265958901298) false = box10672_1_gram10_left := by decide +kernel

private def box10672_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram10_run0 0 0 1 10 (158265958901298) true).map Grid.toRows)
private def box10672_1_gram10_right : Option (Grid 12) := box10672_1_gram10_rightRows.map Grid.ofRows
private theorem box10672_1_gram10_right_eq : splitChild? row10672Orientation.signs box10672_1_gram10_run0 0 0 1 10 (158265958901298) true = box10672_1_gram10_right := by decide +kernel

private theorem box10672_1_gram11_run : box10672_1_gram10_left.bind (run row10672Orientation.signs 0 0x0) = box10672_1_gram10_left :=
  run_from_zero row10672Orientation.signs 0 box10672_1_gram10_left

private def box10672_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram10_left 0 0 1 8 (176210239738843) false).map Grid.toRows)
private def box10672_1_gram11_left : Option (Grid 12) := box10672_1_gram11_leftRows.map Grid.ofRows
private theorem box10672_1_gram11_left_eq : splitChild? row10672Orientation.signs box10672_1_gram10_left 0 0 1 8 (176210239738843) false = box10672_1_gram11_left := by decide +kernel

private def box10672_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram10_left 0 0 1 8 (176210239738843) true).map Grid.toRows)
private def box10672_1_gram11_right : Option (Grid 12) := box10672_1_gram11_rightRows.map Grid.ofRows
private theorem box10672_1_gram11_right_eq : splitChild? row10672Orientation.signs box10672_1_gram10_left 0 0 1 8 (176210239738843) true = box10672_1_gram11_right := by decide +kernel

private def box10672_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram11_left.bind (run row10672Orientation.signs 29 0x32103276217661a463949384719364a2729142a02140431061a8649842968694938464a29271403142a043104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_1_gram12_run0 : Option (Grid 12) := box10672_1_gram12_run0Rows.map Grid.ofRows
private theorem box10672_1_gram12_run0_eq : (box10672_1_gram11_left.bind (run row10672Orientation.signs 29 0x32103276217661a463949384719364a2729142a02140431061a8649842968694938464a29271403142a043104391a081a0414031918443818031)) = box10672_1_gram12_run0 := by decide +kernel

private theorem box10672_1_gram12_run : box10672_1_gram11_left.bind (run row10672Orientation.signs 29 0x32103276217661a463949384719364a2729142a02140431061a8649842968694938464a29271403142a043104391a081a0414031918443818031) = box10672_1_gram12_run0 :=
  box10672_1_gram12_run0_eq

def box10672_1_gram12 : Tree 12 := .close 29 0x32103276217661a463949384719364a2729142a02140431061a8649842968694938464a29271403142a043104391a081a0414031918443818031
private theorem box10672_1_gram12_checked : box10672_1_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box10672_1_gram12_run (by decide +kernel)

private def box10672_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram11_right.bind (run row10672Orientation.signs 2 0x71939184))).map Grid.toRows)
private def box10672_1_gram13_run0 : Option (Grid 12) := box10672_1_gram13_run0Rows.map Grid.ofRows
private theorem box10672_1_gram13_run0_eq : (box10672_1_gram11_right.bind (run row10672Orientation.signs 2 0x71939184)) = box10672_1_gram13_run0 := by decide +kernel

private theorem box10672_1_gram13_run : box10672_1_gram11_right.bind (run row10672Orientation.signs 2 0x71939184) = box10672_1_gram13_run0 :=
  box10672_1_gram13_run0_eq

private def box10672_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram13_run0 0 0 1 10 (135135560875757) false).map Grid.toRows)
private def box10672_1_gram13_left : Option (Grid 12) := box10672_1_gram13_leftRows.map Grid.ofRows
private theorem box10672_1_gram13_left_eq : splitChild? row10672Orientation.signs box10672_1_gram13_run0 0 0 1 10 (135135560875757) false = box10672_1_gram13_left := by decide +kernel

private def box10672_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram13_run0 0 0 1 10 (135135560875757) true).map Grid.toRows)
private def box10672_1_gram13_right : Option (Grid 12) := box10672_1_gram13_rightRows.map Grid.ofRows
private theorem box10672_1_gram13_right_eq : splitChild? row10672Orientation.signs box10672_1_gram13_run0 0 0 1 10 (135135560875757) true = box10672_1_gram13_right := by decide +kernel

private def box10672_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram13_left.bind (run row10672Orientation.signs 6 0xa19791a4a19497a1a971a941))).map Grid.toRows)
private def box10672_1_gram14_run0 : Option (Grid 12) := box10672_1_gram14_run0Rows.map Grid.ofRows
private theorem box10672_1_gram14_run0_eq : (box10672_1_gram13_left.bind (run row10672Orientation.signs 6 0xa19791a4a19497a1a971a941)) = box10672_1_gram14_run0 := by decide +kernel

private theorem box10672_1_gram14_run : box10672_1_gram13_left.bind (run row10672Orientation.signs 6 0xa19791a4a19497a1a971a941) = box10672_1_gram14_run0 :=
  box10672_1_gram14_run0_eq

def box10672_1_gram14 : Tree 12 := .close 6 0xa19791a4a19497a1a971a941
private theorem box10672_1_gram14_checked : box10672_1_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box10672_1_gram14_run (by decide +kernel)

private def box10672_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram13_right.bind (run row10672Orientation.signs 7 0x321032a921a9a391a941a981a841))).map Grid.toRows)
private def box10672_1_gram15_run0 : Option (Grid 12) := box10672_1_gram15_run0Rows.map Grid.ofRows
private theorem box10672_1_gram15_run0_eq : (box10672_1_gram13_right.bind (run row10672Orientation.signs 7 0x321032a921a9a391a941a981a841)) = box10672_1_gram15_run0 := by decide +kernel

private theorem box10672_1_gram15_run : box10672_1_gram13_right.bind (run row10672Orientation.signs 7 0x321032a921a9a391a941a981a841) = box10672_1_gram15_run0 :=
  box10672_1_gram15_run0_eq

def box10672_1_gram15 : Tree 12 := .close 7 0x321032a921a9a391a941a981a841
private theorem box10672_1_gram15_checked : box10672_1_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box10672_1_gram15_run (by decide +kernel)

def box10672_1_gram13 : Tree 12 := .split 2 0x71939184 1 10 (135135560875757) box10672_1_gram14 box10672_1_gram15
private theorem box10672_1_gram13_checked : box10672_1_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box10672_1_gram13_run box10672_1_gram13_left_eq box10672_1_gram13_right_eq box10672_1_gram14_checked box10672_1_gram15_checked

def box10672_1_gram11 : Tree 12 := .split 0 0x0 1 8 (176210239738843) box10672_1_gram12 box10672_1_gram13
private theorem box10672_1_gram11_checked : box10672_1_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box10672_1_gram11_run box10672_1_gram11_left_eq box10672_1_gram11_right_eq box10672_1_gram12_checked box10672_1_gram13_checked

private def box10672_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram10_right.bind (run row10672Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box10672_1_gram16_run0 : Option (Grid 12) := box10672_1_gram16_run0Rows.map Grid.ofRows
private theorem box10672_1_gram16_run0_eq : (box10672_1_gram10_right.bind (run row10672Orientation.signs 2 0x51a4a041)) = box10672_1_gram16_run0 := by decide +kernel

private theorem box10672_1_gram16_run : box10672_1_gram10_right.bind (run row10672Orientation.signs 2 0x51a4a041) = box10672_1_gram16_run0 :=
  box10672_1_gram16_run0_eq

private def box10672_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram16_run0 0 0 1 8 (176210239738843) false).map Grid.toRows)
private def box10672_1_gram16_left : Option (Grid 12) := box10672_1_gram16_leftRows.map Grid.ofRows
private theorem box10672_1_gram16_left_eq : splitChild? row10672Orientation.signs box10672_1_gram16_run0 0 0 1 8 (176210239738843) false = box10672_1_gram16_left := by decide +kernel

private def box10672_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_1_gram16_run0 0 0 1 8 (176210239738843) true).map Grid.toRows)
private def box10672_1_gram16_right : Option (Grid 12) := box10672_1_gram16_rightRows.map Grid.ofRows
private theorem box10672_1_gram16_right_eq : splitChild? row10672Orientation.signs box10672_1_gram16_run0 0 0 1 8 (176210239738843) true = box10672_1_gram16_right := by decide +kernel

private def box10672_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram16_left.bind (run row10672Orientation.signs 13 0x312032a921a9938492a3a943a391a341431040314391a9819184))).map Grid.toRows)
private def box10672_1_gram17_run0 : Option (Grid 12) := box10672_1_gram17_run0Rows.map Grid.ofRows
private theorem box10672_1_gram17_run0_eq : (box10672_1_gram16_left.bind (run row10672Orientation.signs 13 0x312032a921a9938492a3a943a391a341431040314391a9819184)) = box10672_1_gram17_run0 := by decide +kernel

private theorem box10672_1_gram17_run : box10672_1_gram16_left.bind (run row10672Orientation.signs 13 0x312032a921a9938492a3a943a391a341431040314391a9819184) = box10672_1_gram17_run0 :=
  box10672_1_gram17_run0_eq

def box10672_1_gram17 : Tree 12 := .close 13 0x312032a921a9938492a3a943a391a341431040314391a9819184
private theorem box10672_1_gram17_checked : box10672_1_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box10672_1_gram17_run (by decide +kernel)

private def box10672_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_1_gram16_right.bind (run row10672Orientation.signs 25 0xa031a394a194a932923121303210219792717251a34121a051a47193a0937591a3914391a541a341903151989184a9814381))).map Grid.toRows)
private def box10672_1_gram18_run0 : Option (Grid 12) := box10672_1_gram18_run0Rows.map Grid.ofRows
private theorem box10672_1_gram18_run0_eq : (box10672_1_gram16_right.bind (run row10672Orientation.signs 25 0xa031a394a194a932923121303210219792717251a34121a051a47193a0937591a3914391a541a341903151989184a9814381)) = box10672_1_gram18_run0 := by decide +kernel

private theorem box10672_1_gram18_run : box10672_1_gram16_right.bind (run row10672Orientation.signs 25 0xa031a394a194a932923121303210219792717251a34121a051a47193a0937591a3914391a541a341903151989184a9814381) = box10672_1_gram18_run0 :=
  box10672_1_gram18_run0_eq

def box10672_1_gram18 : Tree 12 := .close 25 0xa031a394a194a932923121303210219792717251a34121a051a47193a0937591a3914391a541a341903151989184a9814381
private theorem box10672_1_gram18_checked : box10672_1_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box10672_1_gram18_run (by decide +kernel)

def box10672_1_gram16 : Tree 12 := .split 2 0x51a4a041 1 8 (176210239738843) box10672_1_gram17 box10672_1_gram18
private theorem box10672_1_gram16_checked : box10672_1_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box10672_1_gram16_run box10672_1_gram16_left_eq box10672_1_gram16_right_eq box10672_1_gram17_checked box10672_1_gram18_checked

def box10672_1_gram10 : Tree 12 := .split 2 0x71939184 1 10 (158265958901298) box10672_1_gram11 box10672_1_gram16
private theorem box10672_1_gram10_checked : box10672_1_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box10672_1_gram10_run box10672_1_gram10_left_eq box10672_1_gram10_right_eq box10672_1_gram11_checked box10672_1_gram16_checked

def box10672_1_gram8 : Tree 12 := .split 8 0x43108143403143104031431040314310 1 8 (147893724525307) box10672_1_gram9 box10672_1_gram10
private theorem box10672_1_gram8_checked : box10672_1_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_1_gram8_run box10672_1_gram8_left_eq box10672_1_gram8_right_eq box10672_1_gram9_checked box10672_1_gram10_checked

def box10672_1_gram0 : Tree 12 := .split 9 0x903140312130431032104391904140312130 1 10 (112005162850217) box10672_1_gram1 box10672_1_gram8
private theorem box10672_1_gram0_checked : box10672_1_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_1_start = true :=
  Tree.checkToFrom_split_eq box10672_1_gram0_run box10672_1_gram0_left_eq box10672_1_gram0_right_eq box10672_1_gram1_checked box10672_1_gram8_checked

def box10672_1 : CoherenceTree 12 := .box box10672_1_gram0

theorem box10672_1_checked : box10672_1.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box10672_1_gram0)
    box10672_1_start_eq box10672_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
