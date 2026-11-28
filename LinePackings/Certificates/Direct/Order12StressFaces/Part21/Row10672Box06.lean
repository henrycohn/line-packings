module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10672Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10672 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10672_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10672Pattern row10672Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box10672_6_start : Option (Grid 12) := box10672_6_startRows.map Grid.ofRows
private theorem box10672_6_start_eq : (some (angleStart row10672Pattern row10672Cuts (206004498580110, 206373934487043))) = box10672_6_start := by decide +kernel

private def box10672_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_start.bind (run row10672Orientation.signs 7 0x2130321043919041403121303210))).map Grid.toRows)
private def box10672_6_gram0_run0 : Option (Grid 12) := box10672_6_gram0_run0Rows.map Grid.ofRows
private theorem box10672_6_gram0_run0_eq : (box10672_6_start.bind (run row10672Orientation.signs 7 0x2130321043919041403121303210)) = box10672_6_gram0_run0 := by decide +kernel

private theorem box10672_6_gram0_run : box10672_6_start.bind (run row10672Orientation.signs 7 0x2130321043919041403121303210) = box10672_6_gram0_run0 :=
  box10672_6_gram0_run0_eq

private def box10672_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram0_run0 0 0 1 10 (115447380884958) false).map Grid.toRows)
private def box10672_6_gram0_left : Option (Grid 12) := box10672_6_gram0_leftRows.map Grid.ofRows
private theorem box10672_6_gram0_left_eq : splitChild? row10672Orientation.signs box10672_6_gram0_run0 0 0 1 10 (115447380884958) false = box10672_6_gram0_left := by decide +kernel

private def box10672_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram0_run0 0 0 1 10 (115447380884958) true).map Grid.toRows)
private def box10672_6_gram0_right : Option (Grid 12) := box10672_6_gram0_rightRows.map Grid.ofRows
private theorem box10672_6_gram0_right_eq : splitChild? row10672Orientation.signs box10672_6_gram0_run0 0 0 1 10 (115447380884958) true = box10672_6_gram0_right := by decide +kernel

private def box10672_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram0_left.bind (run row10672Orientation.signs 8 0x814343104031431040314310a3414031))).map Grid.toRows)
private def box10672_6_gram1_run0 : Option (Grid 12) := box10672_6_gram1_run0Rows.map Grid.ofRows
private theorem box10672_6_gram1_run0_eq : (box10672_6_gram0_left.bind (run row10672Orientation.signs 8 0x814343104031431040314310a3414031)) = box10672_6_gram1_run0 := by decide +kernel

private theorem box10672_6_gram1_run : box10672_6_gram0_left.bind (run row10672Orientation.signs 8 0x814343104031431040314310a3414031) = box10672_6_gram1_run0 :=
  box10672_6_gram1_run0_eq

private def box10672_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram1_run0 0 0 1 8 (150201746031237) false).map Grid.toRows)
private def box10672_6_gram1_left : Option (Grid 12) := box10672_6_gram1_leftRows.map Grid.ofRows
private theorem box10672_6_gram1_left_eq : splitChild? row10672Orientation.signs box10672_6_gram1_run0 0 0 1 8 (150201746031237) false = box10672_6_gram1_left := by decide +kernel

private def box10672_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram1_run0 0 0 1 8 (150201746031237) true).map Grid.toRows)
private def box10672_6_gram1_right : Option (Grid 12) := box10672_6_gram1_rightRows.map Grid.ofRows
private theorem box10672_6_gram1_right_eq : splitChild? row10672Orientation.signs box10672_6_gram1_run0 0 0 1 8 (150201746031237) true = box10672_6_gram1_right := by decide +kernel

private def box10672_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_6_gram2_run0 : Option (Grid 12) := box10672_6_gram2_run0Rows.map Grid.ofRows
private theorem box10672_6_gram2_run0_eq : (box10672_6_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_6_gram2_run0 := by decide +kernel

private theorem box10672_6_gram2_run : box10672_6_gram1_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_6_gram2_run0 :=
  box10672_6_gram2_run0_eq

def box10672_6_gram2 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_6_gram2_checked : box10672_6_gram2.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box10672_6_gram2_run (by decide +kernel)

private def box10672_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram1_right.bind (run row10672Orientation.signs 3 0x719361979184))).map Grid.toRows)
private def box10672_6_gram3_run0 : Option (Grid 12) := box10672_6_gram3_run0Rows.map Grid.ofRows
private theorem box10672_6_gram3_run0_eq : (box10672_6_gram1_right.bind (run row10672Orientation.signs 3 0x719361979184)) = box10672_6_gram3_run0 := by decide +kernel

private theorem box10672_6_gram3_run : box10672_6_gram1_right.bind (run row10672Orientation.signs 3 0x719361979184) = box10672_6_gram3_run0 :=
  box10672_6_gram3_run0_eq

private def box10672_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram3_run0 0 0 1 10 (69984104083915) false).map Grid.toRows)
private def box10672_6_gram3_left : Option (Grid 12) := box10672_6_gram3_leftRows.map Grid.ofRows
private theorem box10672_6_gram3_left_eq : splitChild? row10672Orientation.signs box10672_6_gram3_run0 0 0 1 10 (69984104083915) false = box10672_6_gram3_left := by decide +kernel

private def box10672_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram3_run0 0 0 1 10 (69984104083915) true).map Grid.toRows)
private def box10672_6_gram3_right : Option (Grid 12) := box10672_6_gram3_rightRows.map Grid.ofRows
private theorem box10672_6_gram3_right_eq : splitChild? row10672Orientation.signs box10672_6_gram3_run0 0 0 1 10 (69984104083915) true = box10672_6_gram3_right := by decide +kernel

private def box10672_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram3_left.bind (run row10672Orientation.signs 13 0xa271723121303210217661a961a472a164a964a8a971a791a971))).map Grid.toRows)
private def box10672_6_gram4_run0 : Option (Grid 12) := box10672_6_gram4_run0Rows.map Grid.ofRows
private theorem box10672_6_gram4_run0_eq : (box10672_6_gram3_left.bind (run row10672Orientation.signs 13 0xa271723121303210217661a961a472a164a964a8a971a791a971)) = box10672_6_gram4_run0 := by decide +kernel

private theorem box10672_6_gram4_run : box10672_6_gram3_left.bind (run row10672Orientation.signs 13 0xa271723121303210217661a961a472a164a964a8a971a791a971) = box10672_6_gram4_run0 :=
  box10672_6_gram4_run0_eq

def box10672_6_gram4 : Tree 12 := .close 13 0xa271723121303210217661a961a472a164a964a8a971a791a971
private theorem box10672_6_gram4_checked : box10672_6_gram4.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box10672_6_gram4_run (by decide +kernel)

private def box10672_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram3_right.bind (run row10672Orientation.signs 4 0xa791a971a791a041))).map Grid.toRows)
private def box10672_6_gram5_run0 : Option (Grid 12) := box10672_6_gram5_run0Rows.map Grid.ofRows
private theorem box10672_6_gram5_run0_eq : (box10672_6_gram3_right.bind (run row10672Orientation.signs 4 0xa791a971a791a041)) = box10672_6_gram5_run0 := by decide +kernel

private theorem box10672_6_gram5_run : box10672_6_gram3_right.bind (run row10672Orientation.signs 4 0xa791a971a791a041) = box10672_6_gram5_run0 :=
  box10672_6_gram5_run0_eq

private def box10672_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram5_run0 0 0 1 8 (178287840259140) false).map Grid.toRows)
private def box10672_6_gram5_left : Option (Grid 12) := box10672_6_gram5_leftRows.map Grid.ofRows
private theorem box10672_6_gram5_left_eq : splitChild? row10672Orientation.signs box10672_6_gram5_run0 0 0 1 8 (178287840259140) false = box10672_6_gram5_left := by decide +kernel

private def box10672_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram5_run0 0 0 1 8 (178287840259140) true).map Grid.toRows)
private def box10672_6_gram5_right : Option (Grid 12) := box10672_6_gram5_rightRows.map Grid.ofRows
private theorem box10672_6_gram5_right_eq : splitChild? row10672Orientation.signs box10672_6_gram5_run0 0 0 1 8 (178287840259140) true = box10672_6_gram5_right := by decide +kernel

private def box10672_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram5_left.bind (run row10672Orientation.signs 32 0x4098809490629231403132a0214060a88694a394938442a0431064977493a391a9714031431093844031431071937483879174914391403191844381a0818031))).map Grid.toRows)
private def box10672_6_gram6_run0 : Option (Grid 12) := box10672_6_gram6_run0Rows.map Grid.ofRows
private theorem box10672_6_gram6_run0_eq : (box10672_6_gram5_left.bind (run row10672Orientation.signs 32 0x4098809490629231403132a0214060a88694a394938442a0431064977493a391a9714031431093844031431071937483879174914391403191844381a0818031)) = box10672_6_gram6_run0 := by decide +kernel

private theorem box10672_6_gram6_run : box10672_6_gram5_left.bind (run row10672Orientation.signs 32 0x4098809490629231403132a0214060a88694a394938442a0431064977493a391a9714031431093844031431071937483879174914391403191844381a0818031) = box10672_6_gram6_run0 :=
  box10672_6_gram6_run0_eq

def box10672_6_gram6 : Tree 12 := .close 32 0x4098809490629231403132a0214060a88694a394938442a0431064977493a391a9714031431093844031431071937483879174914391403191844381a0818031
private theorem box10672_6_gram6_checked : box10672_6_gram6.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box10672_6_gram6_run (by decide +kernel)

private def box10672_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram5_right.bind (run row10672Orientation.signs 32 0x9271726121306120321071a921a960a891a761a797a6a296a8948694a1947193a093a791a971a94192312130321061a921a964a8649897a6a29661a4a8948694a394a194719392a1a791a97164a897a6a296a894719392a1a791a971a9419031918443818031))).map Grid.toRows)
private def box10672_6_gram7_run0 : Option (Grid 12) := box10672_6_gram7_run0Rows.map Grid.ofRows
private theorem box10672_6_gram7_run0_eq : (box10672_6_gram5_right.bind (run row10672Orientation.signs 32 0x9271726121306120321071a921a960a891a761a797a6a296a8948694a1947193a093a791a971a94192312130321061a921a964a8649897a6a29661a4a8948694a394a194719392a1a791a97164a897a6a296a894719392a1a791a971a9419031918443818031)) = box10672_6_gram7_run0 := by decide +kernel

private def box10672_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram7_run0.bind (run row10672Orientation.signs 19 0x9271726121306120321071a921a960a891a761a797a6a296a8948694a1947193a093a791a971))).map Grid.toRows)
private def box10672_6_gram7_run32 : Option (Grid 12) := box10672_6_gram7_run32Rows.map Grid.ofRows
private theorem box10672_6_gram7_run32_eq : (box10672_6_gram7_run0.bind (run row10672Orientation.signs 19 0x9271726121306120321071a921a960a891a761a797a6a296a8948694a1947193a093a791a971)) = box10672_6_gram7_run32 := by decide +kernel

private theorem box10672_6_gram7_run : box10672_6_gram5_right.bind (run row10672Orientation.signs 51 0x9271726121306120321071a921a960a891a761a797a6a296a8948694a1947193a093a791a971a94192312130321061a921a964a8649897a6a29661a4a8948694a394a194719392a1a791a97164a897a6a296a894719392a1a791a971a9419031918443818031) = box10672_6_gram7_run32 :=
  run_from_eq row10672Orientation.signs 32 19 0x9271726121306120321071a921a960a891a761a797a6a296a8948694a1947193a093a791a971a94192312130321061a921a964a8649897a6a29661a4a8948694a394a194719392a1a791a97164a897a6a296a894719392a1a791a971a9419031918443818031 box10672_6_gram7_run0_eq (box10672_6_gram7_run32_eq)

def box10672_6_gram7 : Tree 12 := .close 51 0x9271726121306120321071a921a960a891a761a797a6a296a8948694a1947193a093a791a971a94192312130321061a921a964a8649897a6a29661a4a8948694a394a194719392a1a791a97164a897a6a296a894719392a1a791a971a9419031918443818031
private theorem box10672_6_gram7_checked : box10672_6_gram7.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box10672_6_gram7_run (by decide +kernel)

def box10672_6_gram5 : Tree 12 := .split 4 0xa791a971a791a041 1 8 (178287840259140) box10672_6_gram6 box10672_6_gram7
private theorem box10672_6_gram5_checked : box10672_6_gram5.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box10672_6_gram5_run box10672_6_gram5_left_eq box10672_6_gram5_right_eq box10672_6_gram6_checked box10672_6_gram7_checked

def box10672_6_gram3 : Tree 12 := .split 3 0x719361979184 1 10 (69984104083915) box10672_6_gram4 box10672_6_gram5
private theorem box10672_6_gram3_checked : box10672_6_gram3.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box10672_6_gram3_run box10672_6_gram3_left_eq box10672_6_gram3_right_eq box10672_6_gram4_checked box10672_6_gram5_checked

def box10672_6_gram1 : Tree 12 := .split 8 0x814343104031431040314310a3414031 1 8 (150201746031237) box10672_6_gram2 box10672_6_gram3
private theorem box10672_6_gram1_checked : box10672_6_gram1.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box10672_6_gram1_run box10672_6_gram1_left_eq box10672_6_gram1_right_eq box10672_6_gram2_checked box10672_6_gram3_checked

private def box10672_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031))).map Grid.toRows)
private def box10672_6_gram8_run0 : Option (Grid 12) := box10672_6_gram8_run0Rows.map Grid.ofRows
private theorem box10672_6_gram8_run0_eq : (box10672_6_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031)) = box10672_6_gram8_run0 := by decide +kernel

private theorem box10672_6_gram8_run : box10672_6_gram0_right.bind (run row10672Orientation.signs 7 0x8143431040314310403143104031) = box10672_6_gram8_run0 :=
  box10672_6_gram8_run0_eq

private def box10672_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram8_run0 0 0 1 8 (150201746031237) false).map Grid.toRows)
private def box10672_6_gram8_left : Option (Grid 12) := box10672_6_gram8_leftRows.map Grid.ofRows
private theorem box10672_6_gram8_left_eq : splitChild? row10672Orientation.signs box10672_6_gram8_run0 0 0 1 8 (150201746031237) false = box10672_6_gram8_left := by decide +kernel

private def box10672_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram8_run0 0 0 1 8 (150201746031237) true).map Grid.toRows)
private def box10672_6_gram8_right : Option (Grid 12) := box10672_6_gram8_rightRows.map Grid.ofRows
private theorem box10672_6_gram8_right_eq : splitChild? row10672Orientation.signs box10672_6_gram8_run0 0 0 1 8 (150201746031237) true = box10672_6_gram8_right := by decide +kernel

private def box10672_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381))).map Grid.toRows)
private def box10672_6_gram9_run0 : Option (Grid 12) := box10672_6_gram9_run0Rows.map Grid.ofRows
private theorem box10672_6_gram9_run0_eq : (box10672_6_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381)) = box10672_6_gram9_run0 := by decide +kernel

private theorem box10672_6_gram9_run : box10672_6_gram8_left.bind (run row10672Orientation.signs 5 0x30414380804140314381) = box10672_6_gram9_run0 :=
  box10672_6_gram9_run0_eq

def box10672_6_gram9 : Tree 12 := .close 5 0x30414380804140314381
private theorem box10672_6_gram9_checked : box10672_6_gram9.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box10672_6_gram9_run (by decide +kernel)

private theorem box10672_6_gram10_run : box10672_6_gram8_right.bind (run row10672Orientation.signs 0 0x0) = box10672_6_gram8_right :=
  run_from_zero row10672Orientation.signs 0 box10672_6_gram8_right

private def box10672_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram8_right 0 0 1 10 (160910657686000) false).map Grid.toRows)
private def box10672_6_gram10_left : Option (Grid 12) := box10672_6_gram10_leftRows.map Grid.ofRows
private theorem box10672_6_gram10_left_eq : splitChild? row10672Orientation.signs box10672_6_gram8_right 0 0 1 10 (160910657686000) false = box10672_6_gram10_left := by decide +kernel

private def box10672_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram8_right 0 0 1 10 (160910657686000) true).map Grid.toRows)
private def box10672_6_gram10_right : Option (Grid 12) := box10672_6_gram10_rightRows.map Grid.ofRows
private theorem box10672_6_gram10_right_eq : splitChild? row10672Orientation.signs box10672_6_gram8_right 0 0 1 10 (160910657686000) true = box10672_6_gram10_right := by decide +kernel

private theorem box10672_6_gram11_run : box10672_6_gram10_left.bind (run row10672Orientation.signs 0 0x0) = box10672_6_gram10_left :=
  run_from_zero row10672Orientation.signs 0 box10672_6_gram10_left

private def box10672_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram10_left 0 0 1 8 (178287840259140) false).map Grid.toRows)
private def box10672_6_gram11_left : Option (Grid 12) := box10672_6_gram11_leftRows.map Grid.ofRows
private theorem box10672_6_gram11_left_eq : splitChild? row10672Orientation.signs box10672_6_gram10_left 0 0 1 8 (178287840259140) false = box10672_6_gram11_left := by decide +kernel

private def box10672_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram10_left 0 0 1 8 (178287840259140) true).map Grid.toRows)
private def box10672_6_gram11_right : Option (Grid 12) := box10672_6_gram11_rightRows.map Grid.ofRows
private theorem box10672_6_gram11_right_eq : splitChild? row10672Orientation.signs box10672_6_gram10_left 0 0 1 8 (178287840259140) true = box10672_6_gram11_right := by decide +kernel

private def box10672_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram11_left.bind (run row10672Orientation.signs 32 0x3120217661a43294719364a27291923142a021404310321061a8649842968694938464a29231403142a021404310403142a043104391a081a0414031918443818031))).map Grid.toRows)
private def box10672_6_gram12_run0 : Option (Grid 12) := box10672_6_gram12_run0Rows.map Grid.ofRows
private theorem box10672_6_gram12_run0_eq : (box10672_6_gram11_left.bind (run row10672Orientation.signs 32 0x3120217661a43294719364a27291923142a021404310321061a8649842968694938464a29231403142a021404310403142a043104391a081a0414031918443818031)) = box10672_6_gram12_run0 := by decide +kernel

private def box10672_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram12_run0.bind (run row10672Orientation.signs 1 0x3120))).map Grid.toRows)
private def box10672_6_gram12_run32 : Option (Grid 12) := box10672_6_gram12_run32Rows.map Grid.ofRows
private theorem box10672_6_gram12_run32_eq : (box10672_6_gram12_run0.bind (run row10672Orientation.signs 1 0x3120)) = box10672_6_gram12_run32 := by decide +kernel

private theorem box10672_6_gram12_run : box10672_6_gram11_left.bind (run row10672Orientation.signs 33 0x3120217661a43294719364a27291923142a021404310321061a8649842968694938464a29231403142a021404310403142a043104391a081a0414031918443818031) = box10672_6_gram12_run32 :=
  run_from_eq row10672Orientation.signs 32 1 0x3120217661a43294719364a27291923142a021404310321061a8649842968694938464a29231403142a021404310403142a043104391a081a0414031918443818031 box10672_6_gram12_run0_eq (box10672_6_gram12_run32_eq)

def box10672_6_gram12 : Tree 12 := .close 33 0x3120217661a43294719364a27291923142a021404310321061a8649842968694938464a29231403142a021404310403142a043104391a081a0414031918443818031
private theorem box10672_6_gram12_checked : box10672_6_gram12.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box10672_6_gram12_run (by decide +kernel)

private def box10672_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram11_right.bind (run row10672Orientation.signs 1 0x9184))).map Grid.toRows)
private def box10672_6_gram13_run0 : Option (Grid 12) := box10672_6_gram13_run0Rows.map Grid.ofRows
private theorem box10672_6_gram13_run0_eq : (box10672_6_gram11_right.bind (run row10672Orientation.signs 1 0x9184)) = box10672_6_gram13_run0 := by decide +kernel

private theorem box10672_6_gram13_run : box10672_6_gram11_right.bind (run row10672Orientation.signs 1 0x9184) = box10672_6_gram13_run0 :=
  box10672_6_gram13_run0_eq

private def box10672_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram13_run0 0 0 1 10 (138179019285479) false).map Grid.toRows)
private def box10672_6_gram13_left : Option (Grid 12) := box10672_6_gram13_leftRows.map Grid.ofRows
private theorem box10672_6_gram13_left_eq : splitChild? row10672Orientation.signs box10672_6_gram13_run0 0 0 1 10 (138179019285479) false = box10672_6_gram13_left := by decide +kernel

private def box10672_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram13_run0 0 0 1 10 (138179019285479) true).map Grid.toRows)
private def box10672_6_gram13_right : Option (Grid 12) := box10672_6_gram13_rightRows.map Grid.ofRows
private theorem box10672_6_gram13_right_eq : splitChild? row10672Orientation.signs box10672_6_gram13_run0 0 0 1 10 (138179019285479) true = box10672_6_gram13_right := by decide +kernel

private def box10672_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram13_left.bind (run row10672Orientation.signs 7 0x312032a921a9a397a791a391a941))).map Grid.toRows)
private def box10672_6_gram14_run0 : Option (Grid 12) := box10672_6_gram14_run0Rows.map Grid.ofRows
private theorem box10672_6_gram14_run0_eq : (box10672_6_gram13_left.bind (run row10672Orientation.signs 7 0x312032a921a9a397a791a391a941)) = box10672_6_gram14_run0 := by decide +kernel

private theorem box10672_6_gram14_run : box10672_6_gram13_left.bind (run row10672Orientation.signs 7 0x312032a921a9a397a791a391a941) = box10672_6_gram14_run0 :=
  box10672_6_gram14_run0_eq

def box10672_6_gram14 : Tree 12 := .close 7 0x312032a921a9a397a791a391a941
private theorem box10672_6_gram14_checked : box10672_6_gram14.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box10672_6_gram14_run (by decide +kernel)

private def box10672_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram13_right.bind (run row10672Orientation.signs 7 0x312032a921a9a391a941a984a841))).map Grid.toRows)
private def box10672_6_gram15_run0 : Option (Grid 12) := box10672_6_gram15_run0Rows.map Grid.ofRows
private theorem box10672_6_gram15_run0_eq : (box10672_6_gram13_right.bind (run row10672Orientation.signs 7 0x312032a921a9a391a941a984a841)) = box10672_6_gram15_run0 := by decide +kernel

private theorem box10672_6_gram15_run : box10672_6_gram13_right.bind (run row10672Orientation.signs 7 0x312032a921a9a391a941a984a841) = box10672_6_gram15_run0 :=
  box10672_6_gram15_run0_eq

def box10672_6_gram15 : Tree 12 := .close 7 0x312032a921a9a391a941a984a841
private theorem box10672_6_gram15_checked : box10672_6_gram15.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box10672_6_gram15_run (by decide +kernel)

def box10672_6_gram13 : Tree 12 := .split 1 0x9184 1 10 (138179019285479) box10672_6_gram14 box10672_6_gram15
private theorem box10672_6_gram13_checked : box10672_6_gram13.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box10672_6_gram13_run box10672_6_gram13_left_eq box10672_6_gram13_right_eq box10672_6_gram14_checked box10672_6_gram15_checked

def box10672_6_gram11 : Tree 12 := .split 0 0x0 1 8 (178287840259140) box10672_6_gram12 box10672_6_gram13
private theorem box10672_6_gram11_checked : box10672_6_gram11.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box10672_6_gram11_run box10672_6_gram11_left_eq box10672_6_gram11_right_eq box10672_6_gram12_checked box10672_6_gram13_checked

private theorem box10672_6_gram16_run : box10672_6_gram10_right.bind (run row10672Orientation.signs 0 0x0) = box10672_6_gram10_right :=
  run_from_zero row10672Orientation.signs 0 box10672_6_gram10_right

private def box10672_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram10_right 0 0 1 8 (178287840259140) false).map Grid.toRows)
private def box10672_6_gram16_left : Option (Grid 12) := box10672_6_gram16_leftRows.map Grid.ofRows
private theorem box10672_6_gram16_left_eq : splitChild? row10672Orientation.signs box10672_6_gram10_right 0 0 1 8 (178287840259140) false = box10672_6_gram16_left := by decide +kernel

private def box10672_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram10_right 0 0 1 8 (178287840259140) true).map Grid.toRows)
private def box10672_6_gram16_right : Option (Grid 12) := box10672_6_gram16_rightRows.map Grid.ofRows
private theorem box10672_6_gram16_right_eq : splitChild? row10672Orientation.signs box10672_6_gram10_right 0 0 1 8 (178287840259140) true = box10672_6_gram16_right := by decide +kernel

private def box10672_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram16_left.bind (run row10672Orientation.signs 22 0xa9212130321032a9938492a3a943a391a34121a0a980431093849084403143104391a0414031918443818031))).map Grid.toRows)
private def box10672_6_gram17_run0 : Option (Grid 12) := box10672_6_gram17_run0Rows.map Grid.ofRows
private theorem box10672_6_gram17_run0_eq : (box10672_6_gram16_left.bind (run row10672Orientation.signs 22 0xa9212130321032a9938492a3a943a391a34121a0a980431093849084403143104391a0414031918443818031)) = box10672_6_gram17_run0 := by decide +kernel

private theorem box10672_6_gram17_run : box10672_6_gram16_left.bind (run row10672Orientation.signs 22 0xa9212130321032a9938492a3a943a391a34121a0a980431093849084403143104391a0414031918443818031) = box10672_6_gram17_run0 :=
  box10672_6_gram17_run0_eq

def box10672_6_gram17 : Tree 12 := .close 22 0xa9212130321032a9938492a3a943a391a34121a0a980431093849084403143104391a0414031918443818031
private theorem box10672_6_gram17_checked : box10672_6_gram17.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box10672_6_gram17_run (by decide +kernel)

private def box10672_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram16_right.bind (run row10672Orientation.signs 7 0x51a4439190315198918443818031))).map Grid.toRows)
private def box10672_6_gram18_run0 : Option (Grid 12) := box10672_6_gram18_run0Rows.map Grid.ofRows
private theorem box10672_6_gram18_run0_eq : (box10672_6_gram16_right.bind (run row10672Orientation.signs 7 0x51a4439190315198918443818031)) = box10672_6_gram18_run0 := by decide +kernel

private theorem box10672_6_gram18_run : box10672_6_gram16_right.bind (run row10672Orientation.signs 7 0x51a4439190315198918443818031) = box10672_6_gram18_run0 :=
  box10672_6_gram18_run0_eq

private def box10672_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram18_run0 0 0 1 10 (183642296086521) false).map Grid.toRows)
private def box10672_6_gram18_left : Option (Grid 12) := box10672_6_gram18_leftRows.map Grid.ofRows
private theorem box10672_6_gram18_left_eq : splitChild? row10672Orientation.signs box10672_6_gram18_run0 0 0 1 10 (183642296086521) false = box10672_6_gram18_left := by decide +kernel

private def box10672_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram18_run0 0 0 1 10 (183642296086521) true).map Grid.toRows)
private def box10672_6_gram18_right : Option (Grid 12) := box10672_6_gram18_rightRows.map Grid.ofRows
private theorem box10672_6_gram18_right_eq : splitChild? row10672Orientation.signs box10672_6_gram18_run0 0 0 1 10 (183642296086521) true = box10672_6_gram18_right := by decide +kernel

private theorem box10672_6_gram19_run : box10672_6_gram18_left.bind (run row10672Orientation.signs 0 0x0) = box10672_6_gram18_left :=
  run_from_zero row10672Orientation.signs 0 box10672_6_gram18_left

private def box10672_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram18_left 0 0 1 8 (192330887373091) false).map Grid.toRows)
private def box10672_6_gram19_left : Option (Grid 12) := box10672_6_gram19_leftRows.map Grid.ofRows
private theorem box10672_6_gram19_left_eq : splitChild? row10672Orientation.signs box10672_6_gram18_left 0 0 1 8 (192330887373091) false = box10672_6_gram19_left := by decide +kernel

private def box10672_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10672Orientation.signs box10672_6_gram18_left 0 0 1 8 (192330887373091) true).map Grid.toRows)
private def box10672_6_gram19_right : Option (Grid 12) := box10672_6_gram19_rightRows.map Grid.ofRows
private theorem box10672_6_gram19_right_eq : splitChild? row10672Orientation.signs box10672_6_gram18_left 0 0 1 8 (192330887373091) true = box10672_6_gram19_right := by decide +kernel

private def box10672_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram19_left.bind (run row10672Orientation.signs 10 0x312032a921a9918492a3a943a391a9814381a841))).map Grid.toRows)
private def box10672_6_gram20_run0 : Option (Grid 12) := box10672_6_gram20_run0Rows.map Grid.ofRows
private theorem box10672_6_gram20_run0_eq : (box10672_6_gram19_left.bind (run row10672Orientation.signs 10 0x312032a921a9918492a3a943a391a9814381a841)) = box10672_6_gram20_run0 := by decide +kernel

private theorem box10672_6_gram20_run : box10672_6_gram19_left.bind (run row10672Orientation.signs 10 0x312032a921a9918492a3a943a391a9814381a841) = box10672_6_gram20_run0 :=
  box10672_6_gram20_run0_eq

def box10672_6_gram20 : Tree 12 := .close 10 0x312032a921a9918492a3a943a391a9814381a841
private theorem box10672_6_gram20_checked : box10672_6_gram20.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box10672_6_gram20_run (by decide +kernel)

private def box10672_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram19_right.bind (run row10672Orientation.signs 9 0x312032a921a99384a943a391a98143819271))).map Grid.toRows)
private def box10672_6_gram21_run0 : Option (Grid 12) := box10672_6_gram21_run0Rows.map Grid.ofRows
private theorem box10672_6_gram21_run0_eq : (box10672_6_gram19_right.bind (run row10672Orientation.signs 9 0x312032a921a99384a943a391a98143819271)) = box10672_6_gram21_run0 := by decide +kernel

private theorem box10672_6_gram21_run : box10672_6_gram19_right.bind (run row10672Orientation.signs 9 0x312032a921a99384a943a391a98143819271) = box10672_6_gram21_run0 :=
  box10672_6_gram21_run0_eq

def box10672_6_gram21 : Tree 12 := .close 9 0x312032a921a99384a943a391a98143819271
private theorem box10672_6_gram21_checked : box10672_6_gram21.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box10672_6_gram21_run (by decide +kernel)

def box10672_6_gram19 : Tree 12 := .split 0 0x0 1 8 (192330887373091) box10672_6_gram20 box10672_6_gram21
private theorem box10672_6_gram19_checked : box10672_6_gram19.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box10672_6_gram19_run box10672_6_gram19_left_eq box10672_6_gram19_right_eq box10672_6_gram20_checked box10672_6_gram21_checked

private def box10672_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10672_6_gram18_right.bind (run row10672Orientation.signs 16 0x52919251952195802130321032a951a492a3a94350a2a391a981a541a341a041))).map Grid.toRows)
private def box10672_6_gram22_run0 : Option (Grid 12) := box10672_6_gram22_run0Rows.map Grid.ofRows
private theorem box10672_6_gram22_run0_eq : (box10672_6_gram18_right.bind (run row10672Orientation.signs 16 0x52919251952195802130321032a951a492a3a94350a2a391a981a541a341a041)) = box10672_6_gram22_run0 := by decide +kernel

private theorem box10672_6_gram22_run : box10672_6_gram18_right.bind (run row10672Orientation.signs 16 0x52919251952195802130321032a951a492a3a94350a2a391a981a541a341a041) = box10672_6_gram22_run0 :=
  box10672_6_gram22_run0_eq

def box10672_6_gram22 : Tree 12 := .close 16 0x52919251952195802130321032a951a492a3a94350a2a391a981a541a341a041
private theorem box10672_6_gram22_checked : box10672_6_gram22.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram18_right = true :=
  Tree.checkToFrom_close_eq box10672_6_gram22_run (by decide +kernel)

def box10672_6_gram18 : Tree 12 := .split 7 0x51a4439190315198918443818031 1 10 (183642296086521) box10672_6_gram19 box10672_6_gram22
private theorem box10672_6_gram18_checked : box10672_6_gram18.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box10672_6_gram18_run box10672_6_gram18_left_eq box10672_6_gram18_right_eq box10672_6_gram19_checked box10672_6_gram22_checked

def box10672_6_gram16 : Tree 12 := .split 0 0x0 1 8 (178287840259140) box10672_6_gram17 box10672_6_gram18
private theorem box10672_6_gram16_checked : box10672_6_gram16.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box10672_6_gram16_run box10672_6_gram16_left_eq box10672_6_gram16_right_eq box10672_6_gram17_checked box10672_6_gram18_checked

def box10672_6_gram10 : Tree 12 := .split 0 0x0 1 10 (160910657686000) box10672_6_gram11 box10672_6_gram16
private theorem box10672_6_gram10_checked : box10672_6_gram10.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box10672_6_gram10_run box10672_6_gram10_left_eq box10672_6_gram10_right_eq box10672_6_gram11_checked box10672_6_gram16_checked

def box10672_6_gram8 : Tree 12 := .split 7 0x8143431040314310403143104031 1 8 (150201746031237) box10672_6_gram9 box10672_6_gram10
private theorem box10672_6_gram8_checked : box10672_6_gram8.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box10672_6_gram8_run box10672_6_gram8_left_eq box10672_6_gram8_right_eq box10672_6_gram9_checked box10672_6_gram10_checked

def box10672_6_gram0 : Tree 12 := .split 7 0x2130321043919041403121303210 1 10 (115447380884958) box10672_6_gram1 box10672_6_gram8
private theorem box10672_6_gram0_checked : box10672_6_gram0.checkToFrom row10672Orientation.signs (fun _ => false) box10672_6_start = true :=
  Tree.checkToFrom_split_eq box10672_6_gram0_run box10672_6_gram0_left_eq box10672_6_gram0_right_eq box10672_6_gram1_checked box10672_6_gram8_checked

def box10672_6 : CoherenceTree 12 := .box box10672_6_gram0

theorem box10672_6_checked : box10672_6.withAngles row10672Pattern row10672Orientation.signs row10672Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10672Pattern) (s := row10672Orientation.signs) (cuts := row10672Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box10672_6_gram0)
    box10672_6_start_eq box10672_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
