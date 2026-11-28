module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27938_10_start : Option (Grid 12) := box27938_10_startRows.map Grid.ofRows
private theorem box27938_10_start_eq : (some (angleStart row27938Pattern row27938Cuts (208221114021707, 208590549928640))) = box27938_10_start := by decide +kernel

private def box27938_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_start.bind (run row27938Orientation.signs 17 0x2130321021303210213032107184964021303210827194602160a264764270426042))).map Grid.toRows)
private def box27938_10_gram0_run0 : Option (Grid 12) := box27938_10_gram0_run0Rows.map Grid.ofRows
private theorem box27938_10_gram0_run0_eq : (box27938_10_start.bind (run row27938Orientation.signs 17 0x2130321021303210213032107184964021303210827194602160a264764270426042)) = box27938_10_gram0_run0 := by decide +kernel

private theorem box27938_10_gram0_run : box27938_10_start.bind (run row27938Orientation.signs 17 0x2130321021303210213032107184964021303210827194602160a264764270426042) = box27938_10_gram0_run0 :=
  box27938_10_gram0_run0_eq

private def box27938_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram0_run0 0 0 0 7 (115134239152676) false).map Grid.toRows)
private def box27938_10_gram0_left : Option (Grid 12) := box27938_10_gram0_leftRows.map Grid.ofRows
private theorem box27938_10_gram0_left_eq : splitChild? row27938Orientation.signs box27938_10_gram0_run0 0 0 0 7 (115134239152676) false = box27938_10_gram0_left := by decide +kernel

private def box27938_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram0_run0 0 0 0 7 (115134239152676) true).map Grid.toRows)
private def box27938_10_gram0_right : Option (Grid 12) := box27938_10_gram0_rightRows.map Grid.ofRows
private theorem box27938_10_gram0_right_eq : splitChild? row27938Orientation.signs box27938_10_gram0_run0 0 0 0 7 (115134239152676) true = box27938_10_gram0_right := by decide +kernel

private def box27938_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram0_left.bind (run row27938Orientation.signs 4 0x6310769073206120))).map Grid.toRows)
private def box27938_10_gram1_run0 : Option (Grid 12) := box27938_10_gram1_run0Rows.map Grid.ofRows
private theorem box27938_10_gram1_run0_eq : (box27938_10_gram0_left.bind (run row27938Orientation.signs 4 0x6310769073206120)) = box27938_10_gram1_run0 := by decide +kernel

private theorem box27938_10_gram1_run : box27938_10_gram0_left.bind (run row27938Orientation.signs 4 0x6310769073206120) = box27938_10_gram1_run0 :=
  box27938_10_gram1_run0_eq

private def box27938_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram1_run0 0 0 1 7 (-85600631550061) false).map Grid.toRows)
private def box27938_10_gram1_left : Option (Grid 12) := box27938_10_gram1_leftRows.map Grid.ofRows
private theorem box27938_10_gram1_left_eq : splitChild? row27938Orientation.signs box27938_10_gram1_run0 0 0 1 7 (-85600631550061) false = box27938_10_gram1_left := by decide +kernel

private def box27938_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram1_run0 0 0 1 7 (-85600631550061) true).map Grid.toRows)
private def box27938_10_gram1_right : Option (Grid 12) := box27938_10_gram1_rightRows.map Grid.ofRows
private theorem box27938_10_gram1_right_eq : splitChild? row27938Orientation.signs box27938_10_gram1_run0 0 0 1 7 (-85600631550061) true = box27938_10_gram1_right := by decide +kernel

private def box27938_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram1_left.bind (run row27938Orientation.signs 9 0x76326371327173617631216061a771a4a174))).map Grid.toRows)
private def box27938_10_gram2_run0 : Option (Grid 12) := box27938_10_gram2_run0Rows.map Grid.ofRows
private theorem box27938_10_gram2_run0_eq : (box27938_10_gram1_left.bind (run row27938Orientation.signs 9 0x76326371327173617631216061a771a4a174)) = box27938_10_gram2_run0 := by decide +kernel

private theorem box27938_10_gram2_run : box27938_10_gram1_left.bind (run row27938Orientation.signs 9 0x76326371327173617631216061a771a4a174) = box27938_10_gram2_run0 :=
  box27938_10_gram2_run0_eq

def box27938_10_gram2 : Tree 12 := .close 9 0x76326371327173617631216061a771a4a174
private theorem box27938_10_gram2_checked : box27938_10_gram2.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27938_10_gram2_run (by decide +kernel)

private theorem box27938_10_gram3_run : box27938_10_gram1_right.bind (run row27938Orientation.signs 0 0x0) = box27938_10_gram1_right :=
  run_from_zero row27938Orientation.signs 0 box27938_10_gram1_right

private def box27938_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram1_right 0 0 0 7 (70861200318567) false).map Grid.toRows)
private def box27938_10_gram3_left : Option (Grid 12) := box27938_10_gram3_leftRows.map Grid.ofRows
private theorem box27938_10_gram3_left_eq : splitChild? row27938Orientation.signs box27938_10_gram1_right 0 0 0 7 (70861200318567) false = box27938_10_gram3_left := by decide +kernel

private def box27938_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram1_right 0 0 0 7 (70861200318567) true).map Grid.toRows)
private def box27938_10_gram3_right : Option (Grid 12) := box27938_10_gram3_rightRows.map Grid.ofRows
private theorem box27938_10_gram3_right_eq : splitChild? row27938Orientation.signs box27938_10_gram1_right 0 0 0 7 (70861200318567) true = box27938_10_gram3_right := by decide +kernel

private def box27938_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram3_left.bind (run row27938Orientation.signs 4 0x7031713073207310))).map Grid.toRows)
private def box27938_10_gram4_run0 : Option (Grid 12) := box27938_10_gram4_run0Rows.map Grid.ofRows
private theorem box27938_10_gram4_run0_eq : (box27938_10_gram3_left.bind (run row27938Orientation.signs 4 0x7031713073207310)) = box27938_10_gram4_run0 := by decide +kernel

private theorem box27938_10_gram4_run : box27938_10_gram3_left.bind (run row27938Orientation.signs 4 0x7031713073207310) = box27938_10_gram4_run0 :=
  box27938_10_gram4_run0_eq

def box27938_10_gram4 : Tree 12 := .close 4 0x7031713073207310
private theorem box27938_10_gram4_checked : box27938_10_gram4.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box27938_10_gram4_run (by decide +kernel)

private theorem box27938_10_gram5_run : box27938_10_gram3_right.bind (run row27938Orientation.signs 0 0x0) = box27938_10_gram3_right :=
  run_from_zero row27938Orientation.signs 0 box27938_10_gram3_right

private def box27938_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram3_right 0 0 1 7 (-56094396517260) false).map Grid.toRows)
private def box27938_10_gram5_left : Option (Grid 12) := box27938_10_gram5_leftRows.map Grid.ofRows
private theorem box27938_10_gram5_left_eq : splitChild? row27938Orientation.signs box27938_10_gram3_right 0 0 1 7 (-56094396517260) false = box27938_10_gram5_left := by decide +kernel

private def box27938_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram3_right 0 0 1 7 (-56094396517260) true).map Grid.toRows)
private def box27938_10_gram5_right : Option (Grid 12) := box27938_10_gram5_rightRows.map Grid.ofRows
private theorem box27938_10_gram5_right_eq : splitChild? row27938Orientation.signs box27938_10_gram3_right 0 0 1 7 (-56094396517260) true = box27938_10_gram5_right := by decide +kernel

private def box27938_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram5_left.bind (run row27938Orientation.signs 10 0x763273a163717631321061a721a7a284a1748471))).map Grid.toRows)
private def box27938_10_gram6_run0 : Option (Grid 12) := box27938_10_gram6_run0Rows.map Grid.ofRows
private theorem box27938_10_gram6_run0_eq : (box27938_10_gram5_left.bind (run row27938Orientation.signs 10 0x763273a163717631321061a721a7a284a1748471)) = box27938_10_gram6_run0 := by decide +kernel

private theorem box27938_10_gram6_run : box27938_10_gram5_left.bind (run row27938Orientation.signs 10 0x763273a163717631321061a721a7a284a1748471) = box27938_10_gram6_run0 :=
  box27938_10_gram6_run0_eq

def box27938_10_gram6 : Tree 12 := .close 10 0x763273a163717631321061a721a7a284a1748471
private theorem box27938_10_gram6_checked : box27938_10_gram6.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box27938_10_gram6_run (by decide +kernel)

private def box27938_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram5_right.bind (run row27938Orientation.signs 10 0x8610806461738073865363428671847143717310))).map Grid.toRows)
private def box27938_10_gram7_run0 : Option (Grid 12) := box27938_10_gram7_run0Rows.map Grid.ofRows
private theorem box27938_10_gram7_run0_eq : (box27938_10_gram5_right.bind (run row27938Orientation.signs 10 0x8610806461738073865363428671847143717310)) = box27938_10_gram7_run0 := by decide +kernel

private theorem box27938_10_gram7_run : box27938_10_gram5_right.bind (run row27938Orientation.signs 10 0x8610806461738073865363428671847143717310) = box27938_10_gram7_run0 :=
  box27938_10_gram7_run0_eq

def box27938_10_gram7 : Tree 12 := .close 10 0x8610806461738073865363428671847143717310
private theorem box27938_10_gram7_checked : box27938_10_gram7.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box27938_10_gram7_run (by decide +kernel)

def box27938_10_gram5 : Tree 12 := .split 0 0x0 1 7 (-56094396517260) box27938_10_gram6 box27938_10_gram7
private theorem box27938_10_gram5_checked : box27938_10_gram5.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27938_10_gram5_run box27938_10_gram5_left_eq box27938_10_gram5_right_eq box27938_10_gram6_checked box27938_10_gram7_checked

def box27938_10_gram3 : Tree 12 := .split 0 0x0 0 7 (70861200318567) box27938_10_gram4 box27938_10_gram5
private theorem box27938_10_gram3_checked : box27938_10_gram3.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27938_10_gram3_run box27938_10_gram3_left_eq box27938_10_gram3_right_eq box27938_10_gram4_checked box27938_10_gram5_checked

def box27938_10_gram1 : Tree 12 := .split 4 0x6310769073206120 1 7 (-85600631550061) box27938_10_gram2 box27938_10_gram3
private theorem box27938_10_gram1_checked : box27938_10_gram1.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27938_10_gram1_run box27938_10_gram1_left_eq box27938_10_gram1_right_eq box27938_10_gram2_checked box27938_10_gram3_checked

private def box27938_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram0_right.bind (run row27938Orientation.signs 3 0x631071306120))).map Grid.toRows)
private def box27938_10_gram8_run0 : Option (Grid 12) := box27938_10_gram8_run0Rows.map Grid.ofRows
private theorem box27938_10_gram8_run0_eq : (box27938_10_gram0_right.bind (run row27938Orientation.signs 3 0x631071306120)) = box27938_10_gram8_run0 := by decide +kernel

private theorem box27938_10_gram8_run : box27938_10_gram0_right.bind (run row27938Orientation.signs 3 0x631071306120) = box27938_10_gram8_run0 :=
  box27938_10_gram8_run0_eq

private def box27938_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram8_run0 0 0 1 7 (-76166429403436) false).map Grid.toRows)
private def box27938_10_gram8_left : Option (Grid 12) := box27938_10_gram8_leftRows.map Grid.ofRows
private theorem box27938_10_gram8_left_eq : splitChild? row27938Orientation.signs box27938_10_gram8_run0 0 0 1 7 (-76166429403436) false = box27938_10_gram8_left := by decide +kernel

private def box27938_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram8_run0 0 0 1 7 (-76166429403436) true).map Grid.toRows)
private def box27938_10_gram8_right : Option (Grid 12) := box27938_10_gram8_rightRows.map Grid.ofRows
private theorem box27938_10_gram8_right_eq : splitChild? row27938Orientation.signs box27938_10_gram8_run0 0 0 1 7 (-76166429403436) true = box27938_10_gram8_right := by decide +kernel

private def box27938_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram8_left.bind (run row27938Orientation.signs 12 0x60a990a6a072a281a0717031731071a4a174827170317310))).map Grid.toRows)
private def box27938_10_gram9_run0 : Option (Grid 12) := box27938_10_gram9_run0Rows.map Grid.ofRows
private theorem box27938_10_gram9_run0_eq : (box27938_10_gram8_left.bind (run row27938Orientation.signs 12 0x60a990a6a072a281a0717031731071a4a174827170317310)) = box27938_10_gram9_run0 := by decide +kernel

private theorem box27938_10_gram9_run : box27938_10_gram8_left.bind (run row27938Orientation.signs 12 0x60a990a6a072a281a0717031731071a4a174827170317310) = box27938_10_gram9_run0 :=
  box27938_10_gram9_run0_eq

def box27938_10_gram9 : Tree 12 := .close 12 0x60a990a6a072a281a0717031731071a4a174827170317310
private theorem box27938_10_gram9_checked : box27938_10_gram9.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27938_10_gram9_run (by decide +kernel)

private def box27938_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram8_right.bind (run row27938Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27938_10_gram10_run0 : Option (Grid 12) := box27938_10_gram10_run0Rows.map Grid.ofRows
private theorem box27938_10_gram10_run0_eq : (box27938_10_gram8_right.bind (run row27938Orientation.signs 1 0xa174)) = box27938_10_gram10_run0 := by decide +kernel

private theorem box27938_10_gram10_run : box27938_10_gram8_right.bind (run row27938Orientation.signs 1 0xa174) = box27938_10_gram10_run0 :=
  box27938_10_gram10_run0_eq

private def box27938_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram10_run0 0 0 0 7 (159407277986785) false).map Grid.toRows)
private def box27938_10_gram10_left : Option (Grid 12) := box27938_10_gram10_leftRows.map Grid.ofRows
private theorem box27938_10_gram10_left_eq : splitChild? row27938Orientation.signs box27938_10_gram10_run0 0 0 0 7 (159407277986785) false = box27938_10_gram10_left := by decide +kernel

private def box27938_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram10_run0 0 0 0 7 (159407277986785) true).map Grid.toRows)
private def box27938_10_gram10_right : Option (Grid 12) := box27938_10_gram10_rightRows.map Grid.ofRows
private theorem box27938_10_gram10_right_eq : splitChild? row27938Orientation.signs box27938_10_gram10_run0 0 0 0 7 (159407277986785) true = box27938_10_gram10_right := by decide +kernel

private def box27938_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram10_left.bind (run row27938Orientation.signs 1 0xa072))).map Grid.toRows)
private def box27938_10_gram11_run0 : Option (Grid 12) := box27938_10_gram11_run0Rows.map Grid.ofRows
private theorem box27938_10_gram11_run0_eq : (box27938_10_gram10_left.bind (run row27938Orientation.signs 1 0xa072)) = box27938_10_gram11_run0 := by decide +kernel

private theorem box27938_10_gram11_run : box27938_10_gram10_left.bind (run row27938Orientation.signs 1 0xa072) = box27938_10_gram11_run0 :=
  box27938_10_gram11_run0_eq

private def box27938_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram11_run0 0 0 1 7 (-51377295443947) false).map Grid.toRows)
private def box27938_10_gram11_left : Option (Grid 12) := box27938_10_gram11_leftRows.map Grid.ofRows
private theorem box27938_10_gram11_left_eq : splitChild? row27938Orientation.signs box27938_10_gram11_run0 0 0 1 7 (-51377295443947) false = box27938_10_gram11_left := by decide +kernel

private def box27938_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram11_run0 0 0 1 7 (-51377295443947) true).map Grid.toRows)
private def box27938_10_gram11_right : Option (Grid 12) := box27938_10_gram11_rightRows.map Grid.ofRows
private theorem box27938_10_gram11_right_eq : splitChild? row27938Orientation.signs box27938_10_gram11_run0 0 0 1 7 (-51377295443947) true = box27938_10_gram11_right := by decide +kernel

private def box27938_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram11_left.bind (run row27938Orientation.signs 18 0x973273a132a1a341a3214321924092302130a310321021a792a6a284a17484714371a071))).map Grid.toRows)
private def box27938_10_gram12_run0 : Option (Grid 12) := box27938_10_gram12_run0Rows.map Grid.ofRows
private theorem box27938_10_gram12_run0_eq : (box27938_10_gram11_left.bind (run row27938Orientation.signs 18 0x973273a132a1a341a3214321924092302130a310321021a792a6a284a17484714371a071)) = box27938_10_gram12_run0 := by decide +kernel

private theorem box27938_10_gram12_run : box27938_10_gram11_left.bind (run row27938Orientation.signs 18 0x973273a132a1a341a3214321924092302130a310321021a792a6a284a17484714371a071) = box27938_10_gram12_run0 :=
  box27938_10_gram12_run0_eq

def box27938_10_gram12 : Tree 12 := .close 18 0x973273a132a1a341a3214321924092302130a310321021a792a6a284a17484714371a071
private theorem box27938_10_gram12_checked : box27938_10_gram12.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27938_10_gram12_run (by decide +kernel)

private def box27938_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram11_right.bind (run row27938Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27938_10_gram13_run0 : Option (Grid 12) := box27938_10_gram13_run0Rows.map Grid.ofRows
private theorem box27938_10_gram13_run0_eq : (box27938_10_gram11_right.bind (run row27938Orientation.signs 1 0xa174)) = box27938_10_gram13_run0 := by decide +kernel

private theorem box27938_10_gram13_run : box27938_10_gram11_right.bind (run row27938Orientation.signs 1 0xa174) = box27938_10_gram13_run0 :=
  box27938_10_gram13_run0_eq

private def box27938_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram13_run0 0 0 0 7 (137270758569730) false).map Grid.toRows)
private def box27938_10_gram13_left : Option (Grid 12) := box27938_10_gram13_leftRows.map Grid.ofRows
private theorem box27938_10_gram13_left_eq : splitChild? row27938Orientation.signs box27938_10_gram13_run0 0 0 0 7 (137270758569730) false = box27938_10_gram13_left := by decide +kernel

private def box27938_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram13_run0 0 0 0 7 (137270758569730) true).map Grid.toRows)
private def box27938_10_gram13_right : Option (Grid 12) := box27938_10_gram13_rightRows.map Grid.ofRows
private theorem box27938_10_gram13_right_eq : splitChild? row27938Orientation.signs box27938_10_gram13_run0 0 0 0 7 (137270758569730) true = box27938_10_gram13_right := by decide +kernel

private def box27938_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram13_left.bind (run row27938Orientation.signs 6 0x406360726371437176907310))).map Grid.toRows)
private def box27938_10_gram14_run0 : Option (Grid 12) := box27938_10_gram14_run0Rows.map Grid.ofRows
private theorem box27938_10_gram14_run0_eq : (box27938_10_gram13_left.bind (run row27938Orientation.signs 6 0x406360726371437176907310)) = box27938_10_gram14_run0 := by decide +kernel

private theorem box27938_10_gram14_run : box27938_10_gram13_left.bind (run row27938Orientation.signs 6 0x406360726371437176907310) = box27938_10_gram14_run0 :=
  box27938_10_gram14_run0_eq

def box27938_10_gram14 : Tree 12 := .close 6 0x406360726371437176907310
private theorem box27938_10_gram14_checked : box27938_10_gram14.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27938_10_gram14_run (by decide +kernel)

private def box27938_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram13_right.bind (run row27938Orientation.signs 14 0x90729270976092307620321060a921a792a6a072a2818271a0718270))).map Grid.toRows)
private def box27938_10_gram15_run0 : Option (Grid 12) := box27938_10_gram15_run0Rows.map Grid.ofRows
private theorem box27938_10_gram15_run0_eq : (box27938_10_gram13_right.bind (run row27938Orientation.signs 14 0x90729270976092307620321060a921a792a6a072a2818271a0718270)) = box27938_10_gram15_run0 := by decide +kernel

private theorem box27938_10_gram15_run : box27938_10_gram13_right.bind (run row27938Orientation.signs 14 0x90729270976092307620321060a921a792a6a072a2818271a0718270) = box27938_10_gram15_run0 :=
  box27938_10_gram15_run0_eq

def box27938_10_gram15 : Tree 12 := .close 14 0x90729270976092307620321060a921a792a6a072a2818271a0718270
private theorem box27938_10_gram15_checked : box27938_10_gram15.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27938_10_gram15_run (by decide +kernel)

def box27938_10_gram13 : Tree 12 := .split 1 0xa174 0 7 (137270758569730) box27938_10_gram14 box27938_10_gram15
private theorem box27938_10_gram13_checked : box27938_10_gram13.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27938_10_gram13_run box27938_10_gram13_left_eq box27938_10_gram13_right_eq box27938_10_gram14_checked box27938_10_gram15_checked

def box27938_10_gram11 : Tree 12 := .split 1 0xa072 1 7 (-51377295443947) box27938_10_gram12 box27938_10_gram13
private theorem box27938_10_gram11_checked : box27938_10_gram11.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box27938_10_gram11_run box27938_10_gram11_left_eq box27938_10_gram11_right_eq box27938_10_gram12_checked box27938_10_gram13_checked

private def box27938_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram10_right.bind (run row27938Orientation.signs 3 0xa28182708071))).map Grid.toRows)
private def box27938_10_gram16_run0 : Option (Grid 12) := box27938_10_gram16_run0Rows.map Grid.ofRows
private theorem box27938_10_gram16_run0_eq : (box27938_10_gram10_right.bind (run row27938Orientation.signs 3 0xa28182708071)) = box27938_10_gram16_run0 := by decide +kernel

private theorem box27938_10_gram16_run : box27938_10_gram10_right.bind (run row27938Orientation.signs 3 0xa28182708071) = box27938_10_gram16_run0 :=
  box27938_10_gram16_run0_eq

private def box27938_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram16_run0 0 0 1 7 (-51377295443947) false).map Grid.toRows)
private def box27938_10_gram16_left : Option (Grid 12) := box27938_10_gram16_leftRows.map Grid.ofRows
private theorem box27938_10_gram16_left_eq : splitChild? row27938Orientation.signs box27938_10_gram16_run0 0 0 1 7 (-51377295443947) false = box27938_10_gram16_left := by decide +kernel

private def box27938_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_10_gram16_run0 0 0 1 7 (-51377295443947) true).map Grid.toRows)
private def box27938_10_gram16_right : Option (Grid 12) := box27938_10_gram16_rightRows.map Grid.ofRows
private theorem box27938_10_gram16_right_eq : splitChild? row27938Orientation.signs box27938_10_gram16_run0 0 0 1 7 (-51377295443947) true = box27938_10_gram16_right := by decide +kernel

private def box27938_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram16_left.bind (run row27938Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27938_10_gram17_run0 : Option (Grid 12) := box27938_10_gram17_run0Rows.map Grid.ofRows
private theorem box27938_10_gram17_run0_eq : (box27938_10_gram16_left.bind (run row27938Orientation.signs 1 0x7210)) = box27938_10_gram17_run0 := by decide +kernel

private theorem box27938_10_gram17_run : box27938_10_gram16_left.bind (run row27938Orientation.signs 1 0x7210) = box27938_10_gram17_run0 :=
  box27938_10_gram17_run0_eq

def box27938_10_gram17 : Tree 12 := .close 1 0x7210
private theorem box27938_10_gram17_checked : box27938_10_gram17.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27938_10_gram17_run (by decide +kernel)

private def box27938_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_10_gram16_right.bind (run row27938Orientation.signs 17 0x1074709292409230321021a792a6a2818271946021602130321021a7a17460424071))).map Grid.toRows)
private def box27938_10_gram18_run0 : Option (Grid 12) := box27938_10_gram18_run0Rows.map Grid.ofRows
private theorem box27938_10_gram18_run0_eq : (box27938_10_gram16_right.bind (run row27938Orientation.signs 17 0x1074709292409230321021a792a6a2818271946021602130321021a7a17460424071)) = box27938_10_gram18_run0 := by decide +kernel

private theorem box27938_10_gram18_run : box27938_10_gram16_right.bind (run row27938Orientation.signs 17 0x1074709292409230321021a792a6a2818271946021602130321021a7a17460424071) = box27938_10_gram18_run0 :=
  box27938_10_gram18_run0_eq

def box27938_10_gram18 : Tree 12 := .close 17 0x1074709292409230321021a792a6a2818271946021602130321021a7a17460424071
private theorem box27938_10_gram18_checked : box27938_10_gram18.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box27938_10_gram18_run (by decide +kernel)

def box27938_10_gram16 : Tree 12 := .split 3 0xa28182708071 1 7 (-51377295443947) box27938_10_gram17 box27938_10_gram18
private theorem box27938_10_gram16_checked : box27938_10_gram16.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27938_10_gram16_run box27938_10_gram16_left_eq box27938_10_gram16_right_eq box27938_10_gram17_checked box27938_10_gram18_checked

def box27938_10_gram10 : Tree 12 := .split 1 0xa174 0 7 (159407277986785) box27938_10_gram11 box27938_10_gram16
private theorem box27938_10_gram10_checked : box27938_10_gram10.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27938_10_gram10_run box27938_10_gram10_left_eq box27938_10_gram10_right_eq box27938_10_gram11_checked box27938_10_gram16_checked

def box27938_10_gram8 : Tree 12 := .split 3 0x631071306120 1 7 (-76166429403436) box27938_10_gram9 box27938_10_gram10
private theorem box27938_10_gram8_checked : box27938_10_gram8.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27938_10_gram8_run box27938_10_gram8_left_eq box27938_10_gram8_right_eq box27938_10_gram9_checked box27938_10_gram10_checked

def box27938_10_gram0 : Tree 12 := .split 17 0x2130321021303210213032107184964021303210827194602160a264764270426042 0 7 (115134239152676) box27938_10_gram1 box27938_10_gram8
private theorem box27938_10_gram0_checked : box27938_10_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_10_start = true :=
  Tree.checkToFrom_split_eq box27938_10_gram0_run box27938_10_gram0_left_eq box27938_10_gram0_right_eq box27938_10_gram1_checked box27938_10_gram8_checked

def box27938_10 : CoherenceTree 12 := .box box27938_10_gram0

theorem box27938_10_checked : box27938_10.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27938_10_gram0)
    box27938_10_start_eq box27938_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
