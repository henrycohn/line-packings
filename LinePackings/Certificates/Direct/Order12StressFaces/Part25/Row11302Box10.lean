module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11302_10_start : Option (Grid 12) := box11302_10_startRows.map Grid.ofRows
private theorem box11302_10_start_eq : (some (angleStart row11302Pattern row11302Cuts (207482242207841, 207851678114774))) = box11302_10_start := by decide +kernel

private def box11302_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_start.bind (run row11302Orientation.signs 3 0x321065422140))).map Grid.toRows)
private def box11302_10_gram0_run0 : Option (Grid 12) := box11302_10_gram0_run0Rows.map Grid.ofRows
private theorem box11302_10_gram0_run0_eq : (box11302_10_start.bind (run row11302Orientation.signs 3 0x321065422140)) = box11302_10_gram0_run0 := by decide +kernel

private theorem box11302_10_gram0_run : box11302_10_start.bind (run row11302Orientation.signs 3 0x321065422140) = box11302_10_gram0_run0 :=
  box11302_10_gram0_run0_eq

private def box11302_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram0_run0 0 0 3 6 (113293481361525) false).map Grid.toRows)
private def box11302_10_gram0_left : Option (Grid 12) := box11302_10_gram0_leftRows.map Grid.ofRows
private theorem box11302_10_gram0_left_eq : splitChild? row11302Orientation.signs box11302_10_gram0_run0 0 0 3 6 (113293481361525) false = box11302_10_gram0_left := by decide +kernel

private def box11302_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram0_run0 0 0 3 6 (113293481361525) true).map Grid.toRows)
private def box11302_10_gram0_right : Option (Grid 12) := box11302_10_gram0_rightRows.map Grid.ofRows
private theorem box11302_10_gram0_right_eq : splitChild? row11302Orientation.signs box11302_10_gram0_run0 0 0 3 6 (113293481361525) true = box11302_10_gram0_right := by decide +kernel

private def box11302_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_10_gram1_run0 : Option (Grid 12) := box11302_10_gram1_run0Rows.map Grid.ofRows
private theorem box11302_10_gram1_run0_eq : (box11302_10_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_10_gram1_run0 := by decide +kernel

private theorem box11302_10_gram1_run : box11302_10_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_10_gram1_run0 :=
  box11302_10_gram1_run0_eq

private def box11302_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram1_run0 0 0 3 4 (103659857800506) false).map Grid.toRows)
private def box11302_10_gram1_left : Option (Grid 12) := box11302_10_gram1_leftRows.map Grid.ofRows
private theorem box11302_10_gram1_left_eq : splitChild? row11302Orientation.signs box11302_10_gram1_run0 0 0 3 4 (103659857800506) false = box11302_10_gram1_left := by decide +kernel

private def box11302_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram1_run0 0 0 3 4 (103659857800506) true).map Grid.toRows)
private def box11302_10_gram1_right : Option (Grid 12) := box11302_10_gram1_rightRows.map Grid.ofRows
private theorem box11302_10_gram1_right_eq : splitChild? row11302Orientation.signs box11302_10_gram1_run0 0 0 3 4 (103659857800506) true = box11302_10_gram1_right := by decide +kernel

private def box11302_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram1_left.bind (run row11302Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11302_10_gram2_run0 : Option (Grid 12) := box11302_10_gram2_run0Rows.map Grid.ofRows
private theorem box11302_10_gram2_run0_eq : (box11302_10_gram1_left.bind (run row11302Orientation.signs 1 0x4031)) = box11302_10_gram2_run0 := by decide +kernel

private theorem box11302_10_gram2_run : box11302_10_gram1_left.bind (run row11302Orientation.signs 1 0x4031) = box11302_10_gram2_run0 :=
  box11302_10_gram2_run0_eq

private def box11302_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram2_run0 0 0 3 6 (68849600112887) false).map Grid.toRows)
private def box11302_10_gram2_left : Option (Grid 12) := box11302_10_gram2_leftRows.map Grid.ofRows
private theorem box11302_10_gram2_left_eq : splitChild? row11302Orientation.signs box11302_10_gram2_run0 0 0 3 6 (68849600112887) false = box11302_10_gram2_left := by decide +kernel

private def box11302_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram2_run0 0 0 3 6 (68849600112887) true).map Grid.toRows)
private def box11302_10_gram2_right : Option (Grid 12) := box11302_10_gram2_rightRows.map Grid.ofRows
private theorem box11302_10_gram2_right_eq : splitChild? row11302Orientation.signs box11302_10_gram2_run0 0 0 3 6 (68849600112887) true = box11302_10_gram2_right := by decide +kernel

private def box11302_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram2_left.bind (run row11302Orientation.signs 7 0x5398843185409364816350626031))).map Grid.toRows)
private def box11302_10_gram3_run0 : Option (Grid 12) := box11302_10_gram3_run0Rows.map Grid.ofRows
private theorem box11302_10_gram3_run0_eq : (box11302_10_gram2_left.bind (run row11302Orientation.signs 7 0x5398843185409364816350626031)) = box11302_10_gram3_run0 := by decide +kernel

private theorem box11302_10_gram3_run : box11302_10_gram2_left.bind (run row11302Orientation.signs 7 0x5398843185409364816350626031) = box11302_10_gram3_run0 :=
  box11302_10_gram3_run0_eq

private def box11302_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram3_run0 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11302_10_gram3_left : Option (Grid 12) := box11302_10_gram3_leftRows.map Grid.ofRows
private theorem box11302_10_gram3_left_eq : splitChild? row11302Orientation.signs box11302_10_gram3_run0 0 0 3 4 (64032788332378) false = box11302_10_gram3_left := by decide +kernel

private def box11302_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram3_run0 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11302_10_gram3_right : Option (Grid 12) := box11302_10_gram3_rightRows.map Grid.ofRows
private theorem box11302_10_gram3_right_eq : splitChild? row11302Orientation.signs box11302_10_gram3_run0 0 0 3 4 (64032788332378) true = box11302_10_gram3_right := by decide +kernel

private def box11302_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram3_left.bind (run row11302Orientation.signs 11 0x32612130632032543240539893648543534240818431))).map Grid.toRows)
private def box11302_10_gram4_run0 : Option (Grid 12) := box11302_10_gram4_run0Rows.map Grid.ofRows
private theorem box11302_10_gram4_run0_eq : (box11302_10_gram3_left.bind (run row11302Orientation.signs 11 0x32612130632032543240539893648543534240818431)) = box11302_10_gram4_run0 := by decide +kernel

private theorem box11302_10_gram4_run : box11302_10_gram3_left.bind (run row11302Orientation.signs 11 0x32612130632032543240539893648543534240818431) = box11302_10_gram4_run0 :=
  box11302_10_gram4_run0_eq

def box11302_10_gram4 : Tree 12 := .close 11 0x32612130632032543240539893648543534240818431
private theorem box11302_10_gram4_checked : box11302_10_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11302_10_gram4_run (by decide +kernel)

private def box11302_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram3_right.bind (run row11302Orientation.signs 8 0x81949183814384508540936450424031))).map Grid.toRows)
private def box11302_10_gram5_run0 : Option (Grid 12) := box11302_10_gram5_run0Rows.map Grid.ofRows
private theorem box11302_10_gram5_run0_eq : (box11302_10_gram3_right.bind (run row11302Orientation.signs 8 0x81949183814384508540936450424031)) = box11302_10_gram5_run0 := by decide +kernel

private theorem box11302_10_gram5_run : box11302_10_gram3_right.bind (run row11302Orientation.signs 8 0x81949183814384508540936450424031) = box11302_10_gram5_run0 :=
  box11302_10_gram5_run0_eq

def box11302_10_gram5 : Tree 12 := .close 8 0x81949183814384508540936450424031
private theorem box11302_10_gram5_checked : box11302_10_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box11302_10_gram5_run (by decide +kernel)

def box11302_10_gram3 : Tree 12 := .split 7 0x5398843185409364816350626031 3 4 (64032788332378) box11302_10_gram4 box11302_10_gram5
private theorem box11302_10_gram3_checked : box11302_10_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11302_10_gram3_run box11302_10_gram3_left_eq box11302_10_gram3_right_eq box11302_10_gram4_checked box11302_10_gram5_checked

private theorem box11302_10_gram6_run : box11302_10_gram2_right.bind (run row11302Orientation.signs 0 0x0) = box11302_10_gram2_right :=
  run_from_zero row11302Orientation.signs 0 box11302_10_gram2_right

private def box11302_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram2_right 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11302_10_gram6_left : Option (Grid 12) := box11302_10_gram6_leftRows.map Grid.ofRows
private theorem box11302_10_gram6_left_eq : splitChild? row11302Orientation.signs box11302_10_gram2_right 0 0 3 4 (64032788332378) false = box11302_10_gram6_left := by decide +kernel

private def box11302_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram2_right 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11302_10_gram6_right : Option (Grid 12) := box11302_10_gram6_rightRows.map Grid.ofRows
private theorem box11302_10_gram6_right_eq : splitChild? row11302Orientation.signs box11302_10_gram2_right 0 0 3 4 (64032788332378) true = box11302_10_gram6_right := by decide +kernel

private def box11302_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram6_left.bind (run row11302Orientation.signs 6 0x539885403240936450424031))).map Grid.toRows)
private def box11302_10_gram7_run0 : Option (Grid 12) := box11302_10_gram7_run0Rows.map Grid.ofRows
private theorem box11302_10_gram7_run0_eq : (box11302_10_gram6_left.bind (run row11302Orientation.signs 6 0x539885403240936450424031)) = box11302_10_gram7_run0 := by decide +kernel

private theorem box11302_10_gram7_run : box11302_10_gram6_left.bind (run row11302Orientation.signs 6 0x539885403240936450424031) = box11302_10_gram7_run0 :=
  box11302_10_gram7_run0_eq

private def box11302_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram7_run0 0 0 3 6 (91071540737206) false).map Grid.toRows)
private def box11302_10_gram7_left : Option (Grid 12) := box11302_10_gram7_leftRows.map Grid.ofRows
private theorem box11302_10_gram7_left_eq : splitChild? row11302Orientation.signs box11302_10_gram7_run0 0 0 3 6 (91071540737206) false = box11302_10_gram7_left := by decide +kernel

private def box11302_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram7_run0 0 0 3 6 (91071540737206) true).map Grid.toRows)
private def box11302_10_gram7_right : Option (Grid 12) := box11302_10_gram7_rightRows.map Grid.ofRows
private theorem box11302_10_gram7_right_eq : splitChild? row11302Orientation.signs box11302_10_gram7_run0 0 0 3 6 (91071540737206) true = box11302_10_gram7_right := by decide +kernel

private def box11302_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram7_left.bind (run row11302Orientation.signs 14 0x54323261213032105398325485435342843121305398936432548163))).map Grid.toRows)
private def box11302_10_gram8_run0 : Option (Grid 12) := box11302_10_gram8_run0Rows.map Grid.ofRows
private theorem box11302_10_gram8_run0_eq : (box11302_10_gram7_left.bind (run row11302Orientation.signs 14 0x54323261213032105398325485435342843121305398936432548163)) = box11302_10_gram8_run0 := by decide +kernel

private theorem box11302_10_gram8_run : box11302_10_gram7_left.bind (run row11302Orientation.signs 14 0x54323261213032105398325485435342843121305398936432548163) = box11302_10_gram8_run0 :=
  box11302_10_gram8_run0_eq

def box11302_10_gram8 : Tree 12 := .close 14 0x54323261213032105398325485435342843121305398936432548163
private theorem box11302_10_gram8_checked : box11302_10_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box11302_10_gram8_run (by decide +kernel)

private def box11302_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram7_right.bind (run row11302Orientation.signs 10 0x2130325453423210213032102130325453989364))).map Grid.toRows)
private def box11302_10_gram9_run0 : Option (Grid 12) := box11302_10_gram9_run0Rows.map Grid.ofRows
private theorem box11302_10_gram9_run0_eq : (box11302_10_gram7_right.bind (run row11302Orientation.signs 10 0x2130325453423210213032102130325453989364)) = box11302_10_gram9_run0 := by decide +kernel

private theorem box11302_10_gram9_run : box11302_10_gram7_right.bind (run row11302Orientation.signs 10 0x2130325453423210213032102130325453989364) = box11302_10_gram9_run0 :=
  box11302_10_gram9_run0_eq

private def box11302_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram9_run0 0 0 3 4 (44219253598314) false).map Grid.toRows)
private def box11302_10_gram9_left : Option (Grid 12) := box11302_10_gram9_leftRows.map Grid.ofRows
private theorem box11302_10_gram9_left_eq : splitChild? row11302Orientation.signs box11302_10_gram9_run0 0 0 3 4 (44219253598314) false = box11302_10_gram9_left := by decide +kernel

private def box11302_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram9_run0 0 0 3 4 (44219253598314) true).map Grid.toRows)
private def box11302_10_gram9_right : Option (Grid 12) := box11302_10_gram9_rightRows.map Grid.ofRows
private theorem box11302_10_gram9_right_eq : splitChild? row11302Orientation.signs box11302_10_gram9_run0 0 0 3 4 (44219253598314) true = box11302_10_gram9_right := by decide +kernel

private def box11302_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram9_left.bind (run row11302Orientation.signs 9 0x543232105398936432548543843121303210))).map Grid.toRows)
private def box11302_10_gram10_run0 : Option (Grid 12) := box11302_10_gram10_run0Rows.map Grid.ofRows
private theorem box11302_10_gram10_run0_eq : (box11302_10_gram9_left.bind (run row11302Orientation.signs 9 0x543232105398936432548543843121303210)) = box11302_10_gram10_run0 := by decide +kernel

private theorem box11302_10_gram10_run : box11302_10_gram9_left.bind (run row11302Orientation.signs 9 0x543232105398936432548543843121303210) = box11302_10_gram10_run0 :=
  box11302_10_gram10_run0_eq

def box11302_10_gram10 : Tree 12 := .close 9 0x543232105398936432548543843121303210
private theorem box11302_10_gram10_checked : box11302_10_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box11302_10_gram10_run (by decide +kernel)

private def box11302_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram9_right.bind (run row11302Orientation.signs 5 0x40535342504232414031))).map Grid.toRows)
private def box11302_10_gram11_run0 : Option (Grid 12) := box11302_10_gram11_run0Rows.map Grid.ofRows
private theorem box11302_10_gram11_run0_eq : (box11302_10_gram9_right.bind (run row11302Orientation.signs 5 0x40535342504232414031)) = box11302_10_gram11_run0 := by decide +kernel

private theorem box11302_10_gram11_run : box11302_10_gram9_right.bind (run row11302Orientation.signs 5 0x40535342504232414031) = box11302_10_gram11_run0 :=
  box11302_10_gram11_run0_eq

def box11302_10_gram11 : Tree 12 := .close 5 0x40535342504232414031
private theorem box11302_10_gram11_checked : box11302_10_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box11302_10_gram11_run (by decide +kernel)

def box11302_10_gram9 : Tree 12 := .split 10 0x2130325453423210213032102130325453989364 3 4 (44219253598314) box11302_10_gram10 box11302_10_gram11
private theorem box11302_10_gram9_checked : box11302_10_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box11302_10_gram9_run box11302_10_gram9_left_eq box11302_10_gram9_right_eq box11302_10_gram10_checked box11302_10_gram11_checked

def box11302_10_gram7 : Tree 12 := .split 6 0x539885403240936450424031 3 6 (91071540737206) box11302_10_gram8 box11302_10_gram9
private theorem box11302_10_gram7_checked : box11302_10_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box11302_10_gram7_run box11302_10_gram7_left_eq box11302_10_gram7_right_eq box11302_10_gram8_checked box11302_10_gram9_checked

private def box11302_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram6_right.bind (run row11302Orientation.signs 12 0x428082408230829542639243845085403240936450424031))).map Grid.toRows)
private def box11302_10_gram12_run0 : Option (Grid 12) := box11302_10_gram12_run0Rows.map Grid.ofRows
private theorem box11302_10_gram12_run0_eq : (box11302_10_gram6_right.bind (run row11302Orientation.signs 12 0x428082408230829542639243845085403240936450424031)) = box11302_10_gram12_run0 := by decide +kernel

private theorem box11302_10_gram12_run : box11302_10_gram6_right.bind (run row11302Orientation.signs 12 0x428082408230829542639243845085403240936450424031) = box11302_10_gram12_run0 :=
  box11302_10_gram12_run0_eq

def box11302_10_gram12 : Tree 12 := .close 12 0x428082408230829542639243845085403240936450424031
private theorem box11302_10_gram12_checked : box11302_10_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box11302_10_gram12_run (by decide +kernel)

def box11302_10_gram6 : Tree 12 := .split 0 0x0 3 4 (64032788332378) box11302_10_gram7 box11302_10_gram12
private theorem box11302_10_gram6_checked : box11302_10_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_10_gram6_run box11302_10_gram6_left_eq box11302_10_gram6_right_eq box11302_10_gram7_checked box11302_10_gram12_checked

def box11302_10_gram2 : Tree 12 := .split 1 0x4031 3 6 (68849600112887) box11302_10_gram3 box11302_10_gram6
private theorem box11302_10_gram2_checked : box11302_10_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_10_gram2_run box11302_10_gram2_left_eq box11302_10_gram2_right_eq box11302_10_gram3_checked box11302_10_gram6_checked

private def box11302_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_10_gram13_run0 : Option (Grid 12) := box11302_10_gram13_run0Rows.map Grid.ofRows
private theorem box11302_10_gram13_run0_eq : (box11302_10_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_10_gram13_run0 := by decide +kernel

private theorem box11302_10_gram13_run : box11302_10_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_10_gram13_run0 :=
  box11302_10_gram13_run0_eq

def box11302_10_gram13 : Tree 12 := .close 1 0x3041
private theorem box11302_10_gram13_checked : box11302_10_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_10_gram13_run (by decide +kernel)

def box11302_10_gram1 : Tree 12 := .split 1 0x5362 3 4 (103659857800506) box11302_10_gram2 box11302_10_gram13
private theorem box11302_10_gram1_checked : box11302_10_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_10_gram1_run box11302_10_gram1_left_eq box11302_10_gram1_right_eq box11302_10_gram2_checked box11302_10_gram13_checked

private def box11302_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362))).map Grid.toRows)
private def box11302_10_gram14_run0 : Option (Grid 12) := box11302_10_gram14_run0Rows.map Grid.ofRows
private theorem box11302_10_gram14_run0_eq : (box11302_10_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362)) = box11302_10_gram14_run0 := by decide +kernel

private theorem box11302_10_gram14_run : box11302_10_gram0_right.bind (run row11302Orientation.signs 3 0x536263944362) = box11302_10_gram14_run0 :=
  box11302_10_gram14_run0_eq

private def box11302_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram14_run0 0 0 3 4 (75928306209008) false).map Grid.toRows)
private def box11302_10_gram14_left : Option (Grid 12) := box11302_10_gram14_leftRows.map Grid.ofRows
private theorem box11302_10_gram14_left_eq : splitChild? row11302Orientation.signs box11302_10_gram14_run0 0 0 3 4 (75928306209008) false = box11302_10_gram14_left := by decide +kernel

private def box11302_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram14_run0 0 0 3 4 (75928306209008) true).map Grid.toRows)
private def box11302_10_gram14_right : Option (Grid 12) := box11302_10_gram14_rightRows.map Grid.ofRows
private theorem box11302_10_gram14_right_eq : splitChild? row11302Orientation.signs box11302_10_gram14_run0 0 0 3 4 (75928306209008) true = box11302_10_gram14_right := by decide +kernel

private def box11302_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram14_left.bind (run row11302Orientation.signs 3 0x321021303264))).map Grid.toRows)
private def box11302_10_gram15_run0 : Option (Grid 12) := box11302_10_gram15_run0Rows.map Grid.ofRows
private theorem box11302_10_gram15_run0_eq : (box11302_10_gram14_left.bind (run row11302Orientation.signs 3 0x321021303264)) = box11302_10_gram15_run0 := by decide +kernel

private theorem box11302_10_gram15_run : box11302_10_gram14_left.bind (run row11302Orientation.signs 3 0x321021303264) = box11302_10_gram15_run0 :=
  box11302_10_gram15_run0_eq

private def box11302_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram15_run0 0 0 3 6 (140790197758522) false).map Grid.toRows)
private def box11302_10_gram15_left : Option (Grid 12) := box11302_10_gram15_leftRows.map Grid.ofRows
private theorem box11302_10_gram15_left_eq : splitChild? row11302Orientation.signs box11302_10_gram15_run0 0 0 3 6 (140790197758522) false = box11302_10_gram15_left := by decide +kernel

private def box11302_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram15_run0 0 0 3 6 (140790197758522) true).map Grid.toRows)
private def box11302_10_gram15_right : Option (Grid 12) := box11302_10_gram15_rightRows.map Grid.ofRows
private theorem box11302_10_gram15_right_eq : splitChild? row11302Orientation.signs box11302_10_gram15_run0 0 0 3 6 (140790197758522) true = box11302_10_gram15_right := by decide +kernel

private theorem box11302_10_gram16_run : box11302_10_gram15_left.bind (run row11302Orientation.signs 0 0x0) = box11302_10_gram15_left :=
  run_from_zero row11302Orientation.signs 0 box11302_10_gram15_left

private def box11302_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram15_left 0 0 3 4 (50167012536629) false).map Grid.toRows)
private def box11302_10_gram16_left : Option (Grid 12) := box11302_10_gram16_leftRows.map Grid.ofRows
private theorem box11302_10_gram16_left_eq : splitChild? row11302Orientation.signs box11302_10_gram15_left 0 0 3 4 (50167012536629) false = box11302_10_gram16_left := by decide +kernel

private def box11302_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram15_left 0 0 3 4 (50167012536629) true).map Grid.toRows)
private def box11302_10_gram16_right : Option (Grid 12) := box11302_10_gram16_rightRows.map Grid.ofRows
private theorem box11302_10_gram16_right_eq : splitChild? row11302Orientation.signs box11302_10_gram15_left 0 0 3 4 (50167012536629) true = box11302_10_gram16_right := by decide +kernel

private def box11302_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram16_left.bind (run row11302Orientation.signs 11 0x32108295908392438540213093643264504284314031))).map Grid.toRows)
private def box11302_10_gram17_run0 : Option (Grid 12) := box11302_10_gram17_run0Rows.map Grid.ofRows
private theorem box11302_10_gram17_run0_eq : (box11302_10_gram16_left.bind (run row11302Orientation.signs 11 0x32108295908392438540213093643264504284314031)) = box11302_10_gram17_run0 := by decide +kernel

private theorem box11302_10_gram17_run : box11302_10_gram16_left.bind (run row11302Orientation.signs 11 0x32108295908392438540213093643264504284314031) = box11302_10_gram17_run0 :=
  box11302_10_gram17_run0_eq

private def box11302_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram17_run0 0 0 3 6 (127041839560023) false).map Grid.toRows)
private def box11302_10_gram17_left : Option (Grid 12) := box11302_10_gram17_leftRows.map Grid.ofRows
private theorem box11302_10_gram17_left_eq : splitChild? row11302Orientation.signs box11302_10_gram17_run0 0 0 3 6 (127041839560023) false = box11302_10_gram17_left := by decide +kernel

private def box11302_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram17_run0 0 0 3 6 (127041839560023) true).map Grid.toRows)
private def box11302_10_gram17_right : Option (Grid 12) := box11302_10_gram17_rightRows.map Grid.ofRows
private theorem box11302_10_gram17_right_eq : splitChild? row11302Orientation.signs box11302_10_gram17_run0 0 0 3 6 (127041839560023) true = box11302_10_gram17_right := by decide +kernel

private def box11302_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram17_left.bind (run row11302Orientation.signs 5 0x21303254534253989364))).map Grid.toRows)
private def box11302_10_gram18_run0 : Option (Grid 12) := box11302_10_gram18_run0Rows.map Grid.ofRows
private theorem box11302_10_gram18_run0_eq : (box11302_10_gram17_left.bind (run row11302Orientation.signs 5 0x21303254534253989364)) = box11302_10_gram18_run0 := by decide +kernel

private theorem box11302_10_gram18_run : box11302_10_gram17_left.bind (run row11302Orientation.signs 5 0x21303254534253989364) = box11302_10_gram18_run0 :=
  box11302_10_gram18_run0_eq

private def box11302_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram18_run0 0 0 3 4 (37286365700439) false).map Grid.toRows)
private def box11302_10_gram18_left : Option (Grid 12) := box11302_10_gram18_leftRows.map Grid.ofRows
private theorem box11302_10_gram18_left_eq : splitChild? row11302Orientation.signs box11302_10_gram18_run0 0 0 3 4 (37286365700439) false = box11302_10_gram18_left := by decide +kernel

private def box11302_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_10_gram18_run0 0 0 3 4 (37286365700439) true).map Grid.toRows)
private def box11302_10_gram18_right : Option (Grid 12) := box11302_10_gram18_rightRows.map Grid.ofRows
private theorem box11302_10_gram18_right_eq : splitChild? row11302Orientation.signs box11302_10_gram18_run0 0 0 3 4 (37286365700439) true = box11302_10_gram18_right := by decide +kernel

private def box11302_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram18_left.bind (run row11302Orientation.signs 4 0x5432539893643210))).map Grid.toRows)
private def box11302_10_gram19_run0 : Option (Grid 12) := box11302_10_gram19_run0Rows.map Grid.ofRows
private theorem box11302_10_gram19_run0_eq : (box11302_10_gram18_left.bind (run row11302Orientation.signs 4 0x5432539893643210)) = box11302_10_gram19_run0 := by decide +kernel

private theorem box11302_10_gram19_run : box11302_10_gram18_left.bind (run row11302Orientation.signs 4 0x5432539893643210) = box11302_10_gram19_run0 :=
  box11302_10_gram19_run0_eq

def box11302_10_gram19 : Tree 12 := .close 4 0x5432539893643210
private theorem box11302_10_gram19_checked : box11302_10_gram19.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box11302_10_gram19_run (by decide +kernel)

private def box11302_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram18_right.bind (run row11302Orientation.signs 6 0x504353425042324142314031))).map Grid.toRows)
private def box11302_10_gram20_run0 : Option (Grid 12) := box11302_10_gram20_run0Rows.map Grid.ofRows
private theorem box11302_10_gram20_run0_eq : (box11302_10_gram18_right.bind (run row11302Orientation.signs 6 0x504353425042324142314031)) = box11302_10_gram20_run0 := by decide +kernel

private theorem box11302_10_gram20_run : box11302_10_gram18_right.bind (run row11302Orientation.signs 6 0x504353425042324142314031) = box11302_10_gram20_run0 :=
  box11302_10_gram20_run0_eq

def box11302_10_gram20 : Tree 12 := .close 6 0x504353425042324142314031
private theorem box11302_10_gram20_checked : box11302_10_gram20.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box11302_10_gram20_run (by decide +kernel)

def box11302_10_gram18 : Tree 12 := .split 5 0x21303254534253989364 3 4 (37286365700439) box11302_10_gram19 box11302_10_gram20
private theorem box11302_10_gram18_checked : box11302_10_gram18.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box11302_10_gram18_run box11302_10_gram18_left_eq box11302_10_gram18_right_eq box11302_10_gram19_checked box11302_10_gram20_checked

private def box11302_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram17_right.bind (run row11302Orientation.signs 32 0x3210329593855384215454835183426384538543534251428432842154212130321082955384518342635342842185908490213051203210509882954263924390628542823121303210904360828261823121305398936432646083846381636031))).map Grid.toRows)
private def box11302_10_gram21_run0 : Option (Grid 12) := box11302_10_gram21_run0Rows.map Grid.ofRows
private theorem box11302_10_gram21_run0_eq : (box11302_10_gram17_right.bind (run row11302Orientation.signs 32 0x3210329593855384215454835183426384538543534251428432842154212130321082955384518342635342842185908490213051203210509882954263924390628542823121303210904360828261823121305398936432646083846381636031)) = box11302_10_gram21_run0 := by decide +kernel

private def box11302_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram21_run0.bind (run row11302Orientation.signs 17 0x32103295938553842154548351834263845385435342514284328421542121303210))).map Grid.toRows)
private def box11302_10_gram21_run32 : Option (Grid 12) := box11302_10_gram21_run32Rows.map Grid.ofRows
private theorem box11302_10_gram21_run32_eq : (box11302_10_gram21_run0.bind (run row11302Orientation.signs 17 0x32103295938553842154548351834263845385435342514284328421542121303210)) = box11302_10_gram21_run32 := by decide +kernel

private theorem box11302_10_gram21_run : box11302_10_gram17_right.bind (run row11302Orientation.signs 49 0x3210329593855384215454835183426384538543534251428432842154212130321082955384518342635342842185908490213051203210509882954263924390628542823121303210904360828261823121305398936432646083846381636031) = box11302_10_gram21_run32 :=
  run_from_eq row11302Orientation.signs 32 17 0x3210329593855384215454835183426384538543534251428432842154212130321082955384518342635342842185908490213051203210509882954263924390628542823121303210904360828261823121305398936432646083846381636031 box11302_10_gram21_run0_eq (box11302_10_gram21_run32_eq)

def box11302_10_gram21 : Tree 12 := .close 49 0x3210329593855384215454835183426384538543534251428432842154212130321082955384518342635342842185908490213051203210509882954263924390628542823121303210904360828261823121305398936432646083846381636031
private theorem box11302_10_gram21_checked : box11302_10_gram21.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box11302_10_gram21_run (by decide +kernel)

def box11302_10_gram17 : Tree 12 := .split 11 0x32108295908392438540213093643264504284314031 3 6 (127041839560023) box11302_10_gram18 box11302_10_gram21
private theorem box11302_10_gram17_checked : box11302_10_gram17.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box11302_10_gram17_run box11302_10_gram17_left_eq box11302_10_gram17_right_eq box11302_10_gram18_checked box11302_10_gram21_checked

private def box11302_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_10_gram22_run0 : Option (Grid 12) := box11302_10_gram22_run0Rows.map Grid.ofRows
private theorem box11302_10_gram22_run0_eq : (box11302_10_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_10_gram22_run0 := by decide +kernel

private theorem box11302_10_gram22_run : box11302_10_gram16_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_10_gram22_run0 :=
  box11302_10_gram22_run0_eq

def box11302_10_gram22 : Tree 12 := .close 3 0x432032644031
private theorem box11302_10_gram22_checked : box11302_10_gram22.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box11302_10_gram22_run (by decide +kernel)

def box11302_10_gram16 : Tree 12 := .split 0 0x0 3 4 (50167012536629) box11302_10_gram17 box11302_10_gram22
private theorem box11302_10_gram16_checked : box11302_10_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box11302_10_gram16_run box11302_10_gram16_left_eq box11302_10_gram16_right_eq box11302_10_gram17_checked box11302_10_gram22_checked

private def box11302_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram15_right.bind (run row11302Orientation.signs 18 0x845282418421213032108295326485429241824182314321213085b43264846391638163))).map Grid.toRows)
private def box11302_10_gram23_run0 : Option (Grid 12) := box11302_10_gram23_run0Rows.map Grid.ofRows
private theorem box11302_10_gram23_run0_eq : (box11302_10_gram15_right.bind (run row11302Orientation.signs 18 0x845282418421213032108295326485429241824182314321213085b43264846391638163)) = box11302_10_gram23_run0 := by decide +kernel

private theorem box11302_10_gram23_run : box11302_10_gram15_right.bind (run row11302Orientation.signs 18 0x845282418421213032108295326485429241824182314321213085b43264846391638163) = box11302_10_gram23_run0 :=
  box11302_10_gram23_run0_eq

def box11302_10_gram23 : Tree 12 := .close 18 0x845282418421213032108295326485429241824182314321213085b43264846391638163
private theorem box11302_10_gram23_checked : box11302_10_gram23.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box11302_10_gram23_run (by decide +kernel)

def box11302_10_gram15 : Tree 12 := .split 3 0x321021303264 3 6 (140790197758522) box11302_10_gram16 box11302_10_gram23
private theorem box11302_10_gram15_checked : box11302_10_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box11302_10_gram15_run box11302_10_gram15_left_eq box11302_10_gram15_right_eq box11302_10_gram16_checked box11302_10_gram23_checked

private def box11302_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_10_gram14_right.bind (run row11302Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11302_10_gram24_run0 : Option (Grid 12) := box11302_10_gram24_run0Rows.map Grid.ofRows
private theorem box11302_10_gram24_run0_eq : (box11302_10_gram14_right.bind (run row11302Orientation.signs 2 0x31203264)) = box11302_10_gram24_run0 := by decide +kernel

private theorem box11302_10_gram24_run : box11302_10_gram14_right.bind (run row11302Orientation.signs 2 0x31203264) = box11302_10_gram24_run0 :=
  box11302_10_gram24_run0_eq

def box11302_10_gram24 : Tree 12 := .close 2 0x31203264
private theorem box11302_10_gram24_checked : box11302_10_gram24.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box11302_10_gram24_run (by decide +kernel)

def box11302_10_gram14 : Tree 12 := .split 3 0x536263944362 3 4 (75928306209008) box11302_10_gram15 box11302_10_gram24
private theorem box11302_10_gram14_checked : box11302_10_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_10_gram14_run box11302_10_gram14_left_eq box11302_10_gram14_right_eq box11302_10_gram15_checked box11302_10_gram24_checked

def box11302_10_gram0 : Tree 12 := .split 3 0x321065422140 3 6 (113293481361525) box11302_10_gram1 box11302_10_gram14
private theorem box11302_10_gram0_checked : box11302_10_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_10_start = true :=
  Tree.checkToFrom_split_eq box11302_10_gram0_run box11302_10_gram0_left_eq box11302_10_gram0_right_eq box11302_10_gram1_checked box11302_10_gram14_checked

def box11302_10 : CoherenceTree 12 := .box box11302_10_gram0

theorem box11302_10_checked : box11302_10.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11302_10_gram0)
    box11302_10_start_eq box11302_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
