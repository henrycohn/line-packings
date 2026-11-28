module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11134_6_start : Option (Grid 12) := box11134_6_startRows.map Grid.ofRows
private theorem box11134_6_start_eq : (some (angleStart row11134Pattern row11134Cuts (206004498580110, 206373934487043))) = box11134_6_start := by decide +kernel

private def box11134_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_start.bind (run row11134Orientation.signs 3 0xb39893b8b398))).map Grid.toRows)
private def box11134_6_gram0_run0 : Option (Grid 12) := box11134_6_gram0_run0Rows.map Grid.ofRows
private theorem box11134_6_gram0_run0_eq : (box11134_6_start.bind (run row11134Orientation.signs 3 0xb39893b8b398)) = box11134_6_gram0_run0 := by decide +kernel

private theorem box11134_6_gram0_run : box11134_6_start.bind (run row11134Orientation.signs 3 0xb39893b8b398) = box11134_6_gram0_run0 :=
  box11134_6_gram0_run0_eq

private def box11134_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram0_run0 0 0 3 6 (112405390788571) false).map Grid.toRows)
private def box11134_6_gram0_left : Option (Grid 12) := box11134_6_gram0_leftRows.map Grid.ofRows
private theorem box11134_6_gram0_left_eq : splitChild? row11134Orientation.signs box11134_6_gram0_run0 0 0 3 6 (112405390788571) false = box11134_6_gram0_left := by decide +kernel

private def box11134_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram0_run0 0 0 3 6 (112405390788571) true).map Grid.toRows)
private def box11134_6_gram0_right : Option (Grid 12) := box11134_6_gram0_rightRows.map Grid.ofRows
private theorem box11134_6_gram0_right_eq : splitChild? row11134Orientation.signs box11134_6_gram0_run0 0 0 3 6 (112405390788571) true = box11134_6_gram0_right := by decide +kernel

private theorem box11134_6_gram1_run : box11134_6_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_6_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_6_gram0_left

private def box11134_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram0_left 0 0 3 4 (101688156262597) false).map Grid.toRows)
private def box11134_6_gram1_left : Option (Grid 12) := box11134_6_gram1_leftRows.map Grid.ofRows
private theorem box11134_6_gram1_left_eq : splitChild? row11134Orientation.signs box11134_6_gram0_left 0 0 3 4 (101688156262597) false = box11134_6_gram1_left := by decide +kernel

private def box11134_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram0_left 0 0 3 4 (101688156262597) true).map Grid.toRows)
private def box11134_6_gram1_right : Option (Grid 12) := box11134_6_gram1_rightRows.map Grid.ofRows
private theorem box11134_6_gram1_right_eq : splitChild? row11134Orientation.signs box11134_6_gram0_left 0 0 3 4 (101688156262597) true = box11134_6_gram1_right := by decide +kernel

private def box11134_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram1_left.bind (run row11134Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11134_6_gram2_run0 : Option (Grid 12) := box11134_6_gram2_run0Rows.map Grid.ofRows
private theorem box11134_6_gram2_run0_eq : (box11134_6_gram1_left.bind (run row11134Orientation.signs 2 0x32102140)) = box11134_6_gram2_run0 := by decide +kernel

private theorem box11134_6_gram2_run : box11134_6_gram1_left.bind (run row11134Orientation.signs 2 0x32102140) = box11134_6_gram2_run0 :=
  box11134_6_gram2_run0_eq

private def box11134_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram2_run0 0 0 3 6 (66234749437274) false).map Grid.toRows)
private def box11134_6_gram2_left : Option (Grid 12) := box11134_6_gram2_leftRows.map Grid.ofRows
private theorem box11134_6_gram2_left_eq : splitChild? row11134Orientation.signs box11134_6_gram2_run0 0 0 3 6 (66234749437274) false = box11134_6_gram2_left := by decide +kernel

private def box11134_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram2_run0 0 0 3 6 (66234749437274) true).map Grid.toRows)
private def box11134_6_gram2_right : Option (Grid 12) := box11134_6_gram2_rightRows.map Grid.ofRows
private theorem box11134_6_gram2_right_eq : splitChild? row11134Orientation.signs box11134_6_gram2_run0 0 0 3 6 (66234749437274) true = box11134_6_gram2_right := by decide +kernel

private def box11134_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram2_left.bind (run row11134Orientation.signs 5 0x632032b4b39893646031))).map Grid.toRows)
private def box11134_6_gram3_run0 : Option (Grid 12) := box11134_6_gram3_run0Rows.map Grid.ofRows
private theorem box11134_6_gram3_run0_eq : (box11134_6_gram2_left.bind (run row11134Orientation.signs 5 0x632032b4b39893646031)) = box11134_6_gram3_run0 := by decide +kernel

private theorem box11134_6_gram3_run : box11134_6_gram2_left.bind (run row11134Orientation.signs 5 0x632032b4b39893646031) = box11134_6_gram3_run0 :=
  box11134_6_gram3_run0_eq

def box11134_6_gram3 : Tree 12 := .close 5 0x632032b4b39893646031
private theorem box11134_6_gram3_checked : box11134_6_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box11134_6_gram3_run (by decide +kernel)

private theorem box11134_6_gram4_run : box11134_6_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_6_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_6_gram2_right

private def box11134_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram2_right 0 0 3 4 (60876132174287) false).map Grid.toRows)
private def box11134_6_gram4_left : Option (Grid 12) := box11134_6_gram4_leftRows.map Grid.ofRows
private theorem box11134_6_gram4_left_eq : splitChild? row11134Orientation.signs box11134_6_gram2_right 0 0 3 4 (60876132174287) false = box11134_6_gram4_left := by decide +kernel

private def box11134_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram2_right 0 0 3 4 (60876132174287) true).map Grid.toRows)
private def box11134_6_gram4_right : Option (Grid 12) := box11134_6_gram4_rightRows.map Grid.ofRows
private theorem box11134_6_gram4_right_eq : splitChild? row11134Orientation.signs box11134_6_gram2_right 0 0 3 4 (60876132174287) true = box11134_6_gram4_right := by decide +kernel

private def box11134_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram4_left.bind (run row11134Orientation.signs 18 0x324121303210439632b46394b493213093b8b39832b4b342324093b8b3989364b2434031))).map Grid.toRows)
private def box11134_6_gram5_run0 : Option (Grid 12) := box11134_6_gram5_run0Rows.map Grid.ofRows
private theorem box11134_6_gram5_run0_eq : (box11134_6_gram4_left.bind (run row11134Orientation.signs 18 0x324121303210439632b46394b493213093b8b39832b4b342324093b8b3989364b2434031)) = box11134_6_gram5_run0 := by decide +kernel

private theorem box11134_6_gram5_run : box11134_6_gram4_left.bind (run row11134Orientation.signs 18 0x324121303210439632b46394b493213093b8b39832b4b342324093b8b3989364b2434031) = box11134_6_gram5_run0 :=
  box11134_6_gram5_run0_eq

def box11134_6_gram5 : Tree 12 := .close 18 0x324121303210439632b46394b493213093b8b39832b4b342324093b8b3989364b2434031
private theorem box11134_6_gram5_checked : box11134_6_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box11134_6_gram5_run (by decide +kernel)

private def box11134_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram4_right.bind (run row11134Orientation.signs 8 0x926393b8926442639243b34232404031))).map Grid.toRows)
private def box11134_6_gram6_run0 : Option (Grid 12) := box11134_6_gram6_run0Rows.map Grid.ofRows
private theorem box11134_6_gram6_run0_eq : (box11134_6_gram4_right.bind (run row11134Orientation.signs 8 0x926393b8926442639243b34232404031)) = box11134_6_gram6_run0 := by decide +kernel

private theorem box11134_6_gram6_run : box11134_6_gram4_right.bind (run row11134Orientation.signs 8 0x926393b8926442639243b34232404031) = box11134_6_gram6_run0 :=
  box11134_6_gram6_run0_eq

def box11134_6_gram6 : Tree 12 := .close 8 0x926393b8926442639243b34232404031
private theorem box11134_6_gram6_checked : box11134_6_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box11134_6_gram6_run (by decide +kernel)

def box11134_6_gram4 : Tree 12 := .split 0 0x0 3 4 (60876132174287) box11134_6_gram5 box11134_6_gram6
private theorem box11134_6_gram4_checked : box11134_6_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_6_gram4_run box11134_6_gram4_left_eq box11134_6_gram4_right_eq box11134_6_gram5_checked box11134_6_gram6_checked

def box11134_6_gram2 : Tree 12 := .split 2 0x32102140 3 6 (66234749437274) box11134_6_gram3 box11134_6_gram4
private theorem box11134_6_gram2_checked : box11134_6_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_6_gram2_run box11134_6_gram2_left_eq box11134_6_gram2_right_eq box11134_6_gram3_checked box11134_6_gram4_checked

private def box11134_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_6_gram7_run0 : Option (Grid 12) := box11134_6_gram7_run0Rows.map Grid.ofRows
private theorem box11134_6_gram7_run0_eq : (box11134_6_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_6_gram7_run0 := by decide +kernel

private theorem box11134_6_gram7_run : box11134_6_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_6_gram7_run0 :=
  box11134_6_gram7_run0_eq

def box11134_6_gram7 : Tree 12 := .close 1 0x3041
private theorem box11134_6_gram7_checked : box11134_6_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_6_gram7_run (by decide +kernel)

def box11134_6_gram1 : Tree 12 := .split 0 0x0 3 4 (101688156262597) box11134_6_gram2 box11134_6_gram7
private theorem box11134_6_gram1_checked : box11134_6_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_6_gram1_run box11134_6_gram1_left_eq box11134_6_gram1_right_eq box11134_6_gram2_checked box11134_6_gram7_checked

private def box11134_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram0_right.bind (run row11134Orientation.signs 1 0x4361))).map Grid.toRows)
private def box11134_6_gram8_run0 : Option (Grid 12) := box11134_6_gram8_run0Rows.map Grid.ofRows
private theorem box11134_6_gram8_run0_eq : (box11134_6_gram0_right.bind (run row11134Orientation.signs 1 0x4361)) = box11134_6_gram8_run0 := by decide +kernel

private theorem box11134_6_gram8_run : box11134_6_gram0_right.bind (run row11134Orientation.signs 1 0x4361) = box11134_6_gram8_run0 :=
  box11134_6_gram8_run0_eq

private def box11134_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram8_run0 0 0 3 4 (74329293562848) false).map Grid.toRows)
private def box11134_6_gram8_left : Option (Grid 12) := box11134_6_gram8_leftRows.map Grid.ofRows
private theorem box11134_6_gram8_left_eq : splitChild? row11134Orientation.signs box11134_6_gram8_run0 0 0 3 4 (74329293562848) false = box11134_6_gram8_left := by decide +kernel

private def box11134_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram8_run0 0 0 3 4 (74329293562848) true).map Grid.toRows)
private def box11134_6_gram8_right : Option (Grid 12) := box11134_6_gram8_rightRows.map Grid.ofRows
private theorem box11134_6_gram8_right_eq : splitChild? row11134Orientation.signs box11134_6_gram8_run0 0 0 3 4 (74329293562848) true = box11134_6_gram8_right := by decide +kernel

private def box11134_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram8_left.bind (run row11134Orientation.signs 10 0x3210b24321303210213032102130b39893643264))).map Grid.toRows)
private def box11134_6_gram9_run0 : Option (Grid 12) := box11134_6_gram9_run0Rows.map Grid.ofRows
private theorem box11134_6_gram9_run0_eq : (box11134_6_gram8_left.bind (run row11134Orientation.signs 10 0x3210b24321303210213032102130b39893643264)) = box11134_6_gram9_run0 := by decide +kernel

private theorem box11134_6_gram9_run : box11134_6_gram8_left.bind (run row11134Orientation.signs 10 0x3210b24321303210213032102130b39893643264) = box11134_6_gram9_run0 :=
  box11134_6_gram9_run0_eq

private def box11134_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram9_run0 0 0 3 6 (143458710419295) false).map Grid.toRows)
private def box11134_6_gram9_left : Option (Grid 12) := box11134_6_gram9_leftRows.map Grid.ofRows
private theorem box11134_6_gram9_left_eq : splitChild? row11134Orientation.signs box11134_6_gram9_run0 0 0 3 6 (143458710419295) false = box11134_6_gram9_left := by decide +kernel

private def box11134_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram9_run0 0 0 3 6 (143458710419295) true).map Grid.toRows)
private def box11134_6_gram9_right : Option (Grid 12) := box11134_6_gram9_rightRows.map Grid.ofRows
private theorem box11134_6_gram9_right_eq : splitChild? row11134Orientation.signs box11134_6_gram9_run0 0 0 3 6 (143458710419295) true = box11134_6_gram9_right := by decide +kernel

private def box11134_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram9_left.bind (run row11134Orientation.signs 1 0x8163))).map Grid.toRows)
private def box11134_6_gram10_run0 : Option (Grid 12) := box11134_6_gram10_run0Rows.map Grid.ofRows
private theorem box11134_6_gram10_run0_eq : (box11134_6_gram9_left.bind (run row11134Orientation.signs 1 0x8163)) = box11134_6_gram10_run0 := by decide +kernel

private theorem box11134_6_gram10_run : box11134_6_gram9_left.bind (run row11134Orientation.signs 1 0x8163) = box11134_6_gram10_run0 :=
  box11134_6_gram10_run0_eq

private def box11134_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram10_run0 0 0 3 4 (47196700824413) false).map Grid.toRows)
private def box11134_6_gram10_left : Option (Grid 12) := box11134_6_gram10_leftRows.map Grid.ofRows
private theorem box11134_6_gram10_left_eq : splitChild? row11134Orientation.signs box11134_6_gram10_run0 0 0 3 4 (47196700824413) false = box11134_6_gram10_left := by decide +kernel

private def box11134_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_6_gram10_run0 0 0 3 4 (47196700824413) true).map Grid.toRows)
private def box11134_6_gram10_right : Option (Grid 12) := box11134_6_gram10_rightRows.map Grid.ofRows
private theorem box11134_6_gram10_right_eq : splitChild? row11134Orientation.signs box11134_6_gram10_run0 0 0 3 4 (47196700824413) true = box11134_6_gram10_right := by decide +kernel

private def box11134_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram10_left.bind (run row11134Orientation.signs 32 0xb1a2ba52a142b241b421213032a993b8b398a397a2b5b2a5b183ba43a943a243b143b342321093b8b398a39742969243213093b8b39832b4b243b342324093b8b3989364b243b3424031))).map Grid.toRows)
private def box11134_6_gram11_run0 : Option (Grid 12) := box11134_6_gram11_run0Rows.map Grid.ofRows
private theorem box11134_6_gram11_run0_eq : (box11134_6_gram10_left.bind (run row11134Orientation.signs 32 0xb1a2ba52a142b241b421213032a993b8b398a397a2b5b2a5b183ba43a943a243b143b342321093b8b398a39742969243213093b8b39832b4b243b342324093b8b3989364b243b3424031)) = box11134_6_gram11_run0 := by decide +kernel

private def box11134_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram11_run0.bind (run row11134Orientation.signs 5 0xb1a2ba52a142b241b421))).map Grid.toRows)
private def box11134_6_gram11_run32 : Option (Grid 12) := box11134_6_gram11_run32Rows.map Grid.ofRows
private theorem box11134_6_gram11_run32_eq : (box11134_6_gram11_run0.bind (run row11134Orientation.signs 5 0xb1a2ba52a142b241b421)) = box11134_6_gram11_run32 := by decide +kernel

private theorem box11134_6_gram11_run : box11134_6_gram10_left.bind (run row11134Orientation.signs 37 0xb1a2ba52a142b241b421213032a993b8b398a397a2b5b2a5b183ba43a943a243b143b342321093b8b398a39742969243213093b8b39832b4b243b342324093b8b3989364b243b3424031) = box11134_6_gram11_run32 :=
  run_from_eq row11134Orientation.signs 32 5 0xb1a2ba52a142b241b421213032a993b8b398a397a2b5b2a5b183ba43a943a243b143b342321093b8b398a39742969243213093b8b39832b4b243b342324093b8b3989364b243b3424031 box11134_6_gram11_run0_eq (box11134_6_gram11_run32_eq)

def box11134_6_gram11 : Tree 12 := .close 37 0xb1a2ba52a142b241b421213032a993b8b398a397a2b5b2a5b183ba43a943a243b143b342321093b8b398a39742969243213093b8b39832b4b243b342324093b8b3989364b243b3424031
private theorem box11134_6_gram11_checked : box11134_6_gram11.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box11134_6_gram11_run (by decide +kernel)

private def box11134_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11134_6_gram12_run0 : Option (Grid 12) := box11134_6_gram12_run0Rows.map Grid.ofRows
private theorem box11134_6_gram12_run0_eq : (box11134_6_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031)) = box11134_6_gram12_run0 := by decide +kernel

private theorem box11134_6_gram12_run : box11134_6_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031) = box11134_6_gram12_run0 :=
  box11134_6_gram12_run0_eq

def box11134_6_gram12 : Tree 12 := .close 3 0x432032644031
private theorem box11134_6_gram12_checked : box11134_6_gram12.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box11134_6_gram12_run (by decide +kernel)

def box11134_6_gram10 : Tree 12 := .split 1 0x8163 3 4 (47196700824413) box11134_6_gram11 box11134_6_gram12
private theorem box11134_6_gram10_checked : box11134_6_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box11134_6_gram10_run box11134_6_gram10_left_eq box11134_6_gram10_right_eq box11134_6_gram11_checked box11134_6_gram12_checked

private def box11134_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram9_right.bind (run row11134Orientation.signs 15 0xb183b342b14242b1b421432121303210b3982130b1989364326491638163))).map Grid.toRows)
private def box11134_6_gram13_run0 : Option (Grid 12) := box11134_6_gram13_run0Rows.map Grid.ofRows
private theorem box11134_6_gram13_run0_eq : (box11134_6_gram9_right.bind (run row11134Orientation.signs 15 0xb183b342b14242b1b421432121303210b3982130b1989364326491638163)) = box11134_6_gram13_run0 := by decide +kernel

private theorem box11134_6_gram13_run : box11134_6_gram9_right.bind (run row11134Orientation.signs 15 0xb183b342b14242b1b421432121303210b3982130b1989364326491638163) = box11134_6_gram13_run0 :=
  box11134_6_gram13_run0_eq

def box11134_6_gram13 : Tree 12 := .close 15 0xb183b342b14242b1b421432121303210b3982130b1989364326491638163
private theorem box11134_6_gram13_checked : box11134_6_gram13.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box11134_6_gram13_run (by decide +kernel)

def box11134_6_gram9 : Tree 12 := .split 10 0x3210b24321303210213032102130b39893643264 3 6 (143458710419295) box11134_6_gram10 box11134_6_gram13
private theorem box11134_6_gram9_checked : box11134_6_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box11134_6_gram9_run box11134_6_gram9_left_eq box11134_6_gram9_right_eq box11134_6_gram10_checked box11134_6_gram13_checked

private def box11134_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_6_gram8_right.bind (run row11134Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11134_6_gram14_run0 : Option (Grid 12) := box11134_6_gram14_run0Rows.map Grid.ofRows
private theorem box11134_6_gram14_run0_eq : (box11134_6_gram8_right.bind (run row11134Orientation.signs 2 0x31203264)) = box11134_6_gram14_run0 := by decide +kernel

private theorem box11134_6_gram14_run : box11134_6_gram8_right.bind (run row11134Orientation.signs 2 0x31203264) = box11134_6_gram14_run0 :=
  box11134_6_gram14_run0_eq

def box11134_6_gram14 : Tree 12 := .close 2 0x31203264
private theorem box11134_6_gram14_checked : box11134_6_gram14.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box11134_6_gram14_run (by decide +kernel)

def box11134_6_gram8 : Tree 12 := .split 1 0x4361 3 4 (74329293562848) box11134_6_gram9 box11134_6_gram14
private theorem box11134_6_gram8_checked : box11134_6_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_6_gram8_run box11134_6_gram8_left_eq box11134_6_gram8_right_eq box11134_6_gram9_checked box11134_6_gram14_checked

def box11134_6_gram0 : Tree 12 := .split 3 0xb39893b8b398 3 6 (112405390788571) box11134_6_gram1 box11134_6_gram8
private theorem box11134_6_gram0_checked : box11134_6_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_6_start = true :=
  Tree.checkToFrom_split_eq box11134_6_gram0_run box11134_6_gram0_left_eq box11134_6_gram0_right_eq box11134_6_gram1_checked box11134_6_gram8_checked

def box11134_6 : CoherenceTree 12 := .box box11134_6_gram0

theorem box11134_6_checked : box11134_6.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11134_6_gram0)
    box11134_6_start_eq box11134_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
