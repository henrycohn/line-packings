module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11134_10_start : Option (Grid 12) := box11134_10_startRows.map Grid.ofRows
private theorem box11134_10_start_eq : (some (angleStart row11134Pattern row11134Cuts (207482242207841, 207851678114774))) = box11134_10_start := by decide +kernel

private def box11134_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_start.bind (run row11134Orientation.signs 3 0x93b8b39893b8))).map Grid.toRows)
private def box11134_10_gram0_run0 : Option (Grid 12) := box11134_10_gram0_run0Rows.map Grid.ofRows
private theorem box11134_10_gram0_run0_eq : (box11134_10_start.bind (run row11134Orientation.signs 3 0x93b8b39893b8)) = box11134_10_gram0_run0 := by decide +kernel

private theorem box11134_10_gram0_run : box11134_10_start.bind (run row11134Orientation.signs 3 0x93b8b39893b8) = box11134_10_gram0_run0 :=
  box11134_10_gram0_run0_eq

private def box11134_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram0_run0 0 0 3 6 (111761108563082) false).map Grid.toRows)
private def box11134_10_gram0_left : Option (Grid 12) := box11134_10_gram0_leftRows.map Grid.ofRows
private theorem box11134_10_gram0_left_eq : splitChild? row11134Orientation.signs box11134_10_gram0_run0 0 0 3 6 (111761108563082) false = box11134_10_gram0_left := by decide +kernel

private def box11134_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram0_run0 0 0 3 6 (111761108563082) true).map Grid.toRows)
private def box11134_10_gram0_right : Option (Grid 12) := box11134_10_gram0_rightRows.map Grid.ofRows
private theorem box11134_10_gram0_right_eq : splitChild? row11134Orientation.signs box11134_10_gram0_run0 0 0 3 6 (111761108563082) true = box11134_10_gram0_right := by decide +kernel

private theorem box11134_10_gram1_run : box11134_10_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_10_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_10_gram0_left

private def box11134_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram0_left 0 0 3 4 (103659857800506) false).map Grid.toRows)
private def box11134_10_gram1_left : Option (Grid 12) := box11134_10_gram1_leftRows.map Grid.ofRows
private theorem box11134_10_gram1_left_eq : splitChild? row11134Orientation.signs box11134_10_gram0_left 0 0 3 4 (103659857800506) false = box11134_10_gram1_left := by decide +kernel

private def box11134_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram0_left 0 0 3 4 (103659857800506) true).map Grid.toRows)
private def box11134_10_gram1_right : Option (Grid 12) := box11134_10_gram1_rightRows.map Grid.ofRows
private theorem box11134_10_gram1_right_eq : splitChild? row11134Orientation.signs box11134_10_gram0_left 0 0 3 4 (103659857800506) true = box11134_10_gram1_right := by decide +kernel

private def box11134_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11134_10_gram2_run0 : Option (Grid 12) := box11134_10_gram2_run0Rows.map Grid.ofRows
private theorem box11134_10_gram2_run0_eq : (box11134_10_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031)) = box11134_10_gram2_run0 := by decide +kernel

private theorem box11134_10_gram2_run : box11134_10_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031) = box11134_10_gram2_run0 :=
  box11134_10_gram2_run0_eq

private def box11134_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram2_run0 0 0 3 6 (68083413713666) false).map Grid.toRows)
private def box11134_10_gram2_left : Option (Grid 12) := box11134_10_gram2_leftRows.map Grid.ofRows
private theorem box11134_10_gram2_left_eq : splitChild? row11134Orientation.signs box11134_10_gram2_run0 0 0 3 6 (68083413713666) false = box11134_10_gram2_left := by decide +kernel

private def box11134_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram2_run0 0 0 3 6 (68083413713666) true).map Grid.toRows)
private def box11134_10_gram2_right : Option (Grid 12) := box11134_10_gram2_rightRows.map Grid.ofRows
private theorem box11134_10_gram2_right_eq : splitChild? row11134Orientation.signs box11134_10_gram2_run0 0 0 3 6 (68083413713666) true = box11134_10_gram2_right := by decide +kernel

private def box11134_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram2_left.bind (run row11134Orientation.signs 16 0x324121303210439632b4639493644321213093b8b39832b4b24393b8b3989364))).map Grid.toRows)
private def box11134_10_gram3_run0 : Option (Grid 12) := box11134_10_gram3_run0Rows.map Grid.ofRows
private theorem box11134_10_gram3_run0_eq : (box11134_10_gram2_left.bind (run row11134Orientation.signs 16 0x324121303210439632b4639493644321213093b8b39832b4b24393b8b3989364)) = box11134_10_gram3_run0 := by decide +kernel

private theorem box11134_10_gram3_run : box11134_10_gram2_left.bind (run row11134Orientation.signs 16 0x324121303210439632b4639493644321213093b8b39832b4b24393b8b3989364) = box11134_10_gram3_run0 :=
  box11134_10_gram3_run0_eq

def box11134_10_gram3 : Tree 12 := .close 16 0x324121303210439632b4639493644321213093b8b39832b4b24393b8b3989364
private theorem box11134_10_gram3_checked : box11134_10_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box11134_10_gram3_run (by decide +kernel)

private theorem box11134_10_gram4_run : box11134_10_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_10_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_10_gram2_right

private def box11134_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram2_right 0 0 3 4 (64032788332378) false).map Grid.toRows)
private def box11134_10_gram4_left : Option (Grid 12) := box11134_10_gram4_leftRows.map Grid.ofRows
private theorem box11134_10_gram4_left_eq : splitChild? row11134Orientation.signs box11134_10_gram2_right 0 0 3 4 (64032788332378) false = box11134_10_gram4_left := by decide +kernel

private def box11134_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram2_right 0 0 3 4 (64032788332378) true).map Grid.toRows)
private def box11134_10_gram4_right : Option (Grid 12) := box11134_10_gram4_rightRows.map Grid.ofRows
private theorem box11134_10_gram4_right_eq : splitChild? row11134Orientation.signs box11134_10_gram2_right 0 0 3 4 (64032788332378) true = box11134_10_gram4_right := by decide +kernel

private def box11134_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram4_left.bind (run row11134Orientation.signs 18 0x946393b8b398b342321093b8b34221303210b39832b4b243213093b832b4b3989364b243))).map Grid.toRows)
private def box11134_10_gram5_run0 : Option (Grid 12) := box11134_10_gram5_run0Rows.map Grid.ofRows
private theorem box11134_10_gram5_run0_eq : (box11134_10_gram4_left.bind (run row11134Orientation.signs 18 0x946393b8b398b342321093b8b34221303210b39832b4b243213093b832b4b3989364b243)) = box11134_10_gram5_run0 := by decide +kernel

private theorem box11134_10_gram5_run : box11134_10_gram4_left.bind (run row11134Orientation.signs 18 0x946393b8b398b342321093b8b34221303210b39832b4b243213093b832b4b3989364b243) = box11134_10_gram5_run0 :=
  box11134_10_gram5_run0_eq

def box11134_10_gram5 : Tree 12 := .close 18 0x946393b8b398b342321093b8b34221303210b39832b4b243213093b832b4b3989364b243
private theorem box11134_10_gram5_checked : box11134_10_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box11134_10_gram5_run (by decide +kernel)

private def box11134_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031))).map Grid.toRows)
private def box11134_10_gram6_run0 : Option (Grid 12) := box11134_10_gram6_run0Rows.map Grid.ofRows
private theorem box11134_10_gram6_run0_eq : (box11134_10_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031)) = box11134_10_gram6_run0 := by decide +kernel

private theorem box11134_10_gram6_run : box11134_10_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031) = box11134_10_gram6_run0 :=
  box11134_10_gram6_run0_eq

def box11134_10_gram6 : Tree 12 := .close 7 0x62939263924393b8b34232404031
private theorem box11134_10_gram6_checked : box11134_10_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box11134_10_gram6_run (by decide +kernel)

def box11134_10_gram4 : Tree 12 := .split 0 0x0 3 4 (64032788332378) box11134_10_gram5 box11134_10_gram6
private theorem box11134_10_gram4_checked : box11134_10_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_10_gram4_run box11134_10_gram4_left_eq box11134_10_gram4_right_eq box11134_10_gram5_checked box11134_10_gram6_checked

def box11134_10_gram2 : Tree 12 := .split 3 0x321021404031 3 6 (68083413713666) box11134_10_gram3 box11134_10_gram4
private theorem box11134_10_gram2_checked : box11134_10_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_10_gram2_run box11134_10_gram2_left_eq box11134_10_gram2_right_eq box11134_10_gram3_checked box11134_10_gram4_checked

private def box11134_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_10_gram7_run0 : Option (Grid 12) := box11134_10_gram7_run0Rows.map Grid.ofRows
private theorem box11134_10_gram7_run0_eq : (box11134_10_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_10_gram7_run0 := by decide +kernel

private theorem box11134_10_gram7_run : box11134_10_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_10_gram7_run0 :=
  box11134_10_gram7_run0_eq

def box11134_10_gram7 : Tree 12 := .close 1 0x3041
private theorem box11134_10_gram7_checked : box11134_10_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_10_gram7_run (by decide +kernel)

def box11134_10_gram1 : Tree 12 := .split 0 0x0 3 4 (103659857800506) box11134_10_gram2 box11134_10_gram7
private theorem box11134_10_gram1_checked : box11134_10_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_10_gram1_run box11134_10_gram1_left_eq box11134_10_gram1_right_eq box11134_10_gram2_checked box11134_10_gram7_checked

private def box11134_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram0_right.bind (run row11134Orientation.signs 1 0x4361))).map Grid.toRows)
private def box11134_10_gram8_run0 : Option (Grid 12) := box11134_10_gram8_run0Rows.map Grid.ofRows
private theorem box11134_10_gram8_run0_eq : (box11134_10_gram0_right.bind (run row11134Orientation.signs 1 0x4361)) = box11134_10_gram8_run0 := by decide +kernel

private theorem box11134_10_gram8_run : box11134_10_gram0_right.bind (run row11134Orientation.signs 1 0x4361) = box11134_10_gram8_run0 :=
  box11134_10_gram8_run0_eq

private def box11134_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram8_run0 0 0 3 4 (77104891643162) false).map Grid.toRows)
private def box11134_10_gram8_left : Option (Grid 12) := box11134_10_gram8_leftRows.map Grid.ofRows
private theorem box11134_10_gram8_left_eq : splitChild? row11134Orientation.signs box11134_10_gram8_run0 0 0 3 4 (77104891643162) false = box11134_10_gram8_left := by decide +kernel

private def box11134_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram8_run0 0 0 3 4 (77104891643162) true).map Grid.toRows)
private def box11134_10_gram8_right : Option (Grid 12) := box11134_10_gram8_rightRows.map Grid.ofRows
private theorem box11134_10_gram8_right_eq : splitChild? row11134Orientation.signs box11134_10_gram8_run0 0 0 3 4 (77104891643162) true = box11134_10_gram8_right := by decide +kernel

private def box11134_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram8_left.bind (run row11134Orientation.signs 6 0x321021303210213063943264))).map Grid.toRows)
private def box11134_10_gram9_run0 : Option (Grid 12) := box11134_10_gram9_run0Rows.map Grid.ofRows
private theorem box11134_10_gram9_run0_eq : (box11134_10_gram8_left.bind (run row11134Orientation.signs 6 0x321021303210213063943264)) = box11134_10_gram9_run0 := by decide +kernel

private theorem box11134_10_gram9_run : box11134_10_gram8_left.bind (run row11134Orientation.signs 6 0x321021303210213063943264) = box11134_10_gram9_run0 :=
  box11134_10_gram9_run0_eq

private def box11134_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram9_run0 0 0 3 6 (140210389436744) false).map Grid.toRows)
private def box11134_10_gram9_left : Option (Grid 12) := box11134_10_gram9_leftRows.map Grid.ofRows
private theorem box11134_10_gram9_left_eq : splitChild? row11134Orientation.signs box11134_10_gram9_run0 0 0 3 6 (140210389436744) false = box11134_10_gram9_left := by decide +kernel

private def box11134_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram9_run0 0 0 3 6 (140210389436744) true).map Grid.toRows)
private def box11134_10_gram9_right : Option (Grid 12) := box11134_10_gram9_rightRows.map Grid.ofRows
private theorem box11134_10_gram9_right_eq : splitChild? row11134Orientation.signs box11134_10_gram9_run0 0 0 3 6 (140210389436744) true = box11134_10_gram9_right := by decide +kernel

private theorem box11134_10_gram10_run : box11134_10_gram9_left.bind (run row11134Orientation.signs 0 0x0) = box11134_10_gram9_left :=
  run_from_zero row11134Orientation.signs 0 box11134_10_gram9_left

private def box11134_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram9_left 0 0 3 4 (50755305253706) false).map Grid.toRows)
private def box11134_10_gram10_left : Option (Grid 12) := box11134_10_gram10_leftRows.map Grid.ofRows
private theorem box11134_10_gram10_left_eq : splitChild? row11134Orientation.signs box11134_10_gram9_left 0 0 3 4 (50755305253706) false = box11134_10_gram10_left := by decide +kernel

private def box11134_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram9_left 0 0 3 4 (50755305253706) true).map Grid.toRows)
private def box11134_10_gram10_right : Option (Grid 12) := box11134_10_gram10_rightRows.map Grid.ofRows
private theorem box11134_10_gram10_right_eq : splitChild? row11134Orientation.signs box11134_10_gram9_left 0 0 3 4 (50755305253706) true = box11134_10_gram10_right := by decide +kernel

private def box11134_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram10_left.bind (run row11134Orientation.signs 32 0xb39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4213093b8b39832b4b243b34293b8b398321093b8b398b243b3422130321093b8b243b34221303210b24332402130b398936432644031))).map Grid.toRows)
private def box11134_10_gram11_run0 : Option (Grid 12) := box11134_10_gram11_run0Rows.map Grid.ofRows
private theorem box11134_10_gram11_run0_eq : (box11134_10_gram10_left.bind (run row11134Orientation.signs 32 0xb39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4213093b8b39832b4b243b34293b8b398321093b8b398b243b3422130321093b8b243b34221303210b24332402130b398936432644031)) = box11134_10_gram11_run0 := by decide +kernel

private def box11134_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram11_run0.bind (run row11134Orientation.signs 31 0xb39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342))).map Grid.toRows)
private def box11134_10_gram11_run32 : Option (Grid 12) := box11134_10_gram11_run32Rows.map Grid.ofRows
private theorem box11134_10_gram11_run32_eq : (box11134_10_gram11_run0.bind (run row11134Orientation.signs 31 0xb39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342)) = box11134_10_gram11_run32 := by decide +kernel

private theorem box11134_10_gram11_run : box11134_10_gram10_left.bind (run row11134Orientation.signs 63 0xb39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4213093b8b39832b4b243b34293b8b398321093b8b398b243b3422130321093b8b243b34221303210b24332402130b398936432644031) = box11134_10_gram11_run32 :=
  run_from_eq row11134Orientation.signs 32 31 0xb39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4213093b8b39832b4b243b34293b8b398321093b8b398b243b3422130321093b8b243b34221303210b24332402130b398936432644031 box11134_10_gram11_run0_eq (box11134_10_gram11_run32_eq)

private def box11134_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram11_run32 0 0 3 6 (125985748999913) false).map Grid.toRows)
private def box11134_10_gram11_left : Option (Grid 12) := box11134_10_gram11_leftRows.map Grid.ofRows
private theorem box11134_10_gram11_left_eq : splitChild? row11134Orientation.signs box11134_10_gram11_run32 0 0 3 6 (125985748999913) false = box11134_10_gram11_left := by decide +kernel

private def box11134_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_10_gram11_run32 0 0 3 6 (125985748999913) true).map Grid.toRows)
private def box11134_10_gram11_right : Option (Grid 12) := box11134_10_gram11_rightRows.map Grid.ofRows
private theorem box11134_10_gram11_right_eq : splitChild? row11134Orientation.signs box11134_10_gram11_run32 0 0 3 6 (125985748999913) true = box11134_10_gram11_right := by decide +kernel

private def box11134_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram11_left.bind (run row11134Orientation.signs 22 0x31b881b3b1838162b342b14282612130321082b932b4b493b24392432130b39832b4b143321093b8b3989364))).map Grid.toRows)
private def box11134_10_gram12_run0 : Option (Grid 12) := box11134_10_gram12_run0Rows.map Grid.ofRows
private theorem box11134_10_gram12_run0_eq : (box11134_10_gram11_left.bind (run row11134Orientation.signs 22 0x31b881b3b1838162b342b14282612130321082b932b4b493b24392432130b39832b4b143321093b8b3989364)) = box11134_10_gram12_run0 := by decide +kernel

private theorem box11134_10_gram12_run : box11134_10_gram11_left.bind (run row11134Orientation.signs 22 0x31b881b3b1838162b342b14282612130321082b932b4b493b24392432130b39832b4b143321093b8b3989364) = box11134_10_gram12_run0 :=
  box11134_10_gram12_run0_eq

def box11134_10_gram12 : Tree 12 := .close 22 0x31b881b3b1838162b342b14282612130321082b932b4b493b24392432130b39832b4b143321093b8b3989364
private theorem box11134_10_gram12_checked : box11134_10_gram12.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box11134_10_gram12_run (by decide +kernel)

private def box11134_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram11_right.bind (run row11134Orientation.signs 32 0xb98080b990b890439072b052b241b031b421502121305120321093b8b398b183726370639243904351b2b052b342b1426032b2412130321093b8b39851b64296b183924365b2b342b1425142b6212130321093b8b398b1834263b643b243b3422130321093b84263b243b143b34221303210b398936432648163b24321303210))).map Grid.toRows)
private def box11134_10_gram13_run0 : Option (Grid 12) := box11134_10_gram13_run0Rows.map Grid.ofRows
private theorem box11134_10_gram13_run0_eq : (box11134_10_gram11_right.bind (run row11134Orientation.signs 32 0xb98080b990b890439072b052b241b031b421502121305120321093b8b398b183726370639243904351b2b052b342b1426032b2412130321093b8b39851b64296b183924365b2b342b1425142b6212130321093b8b398b1834263b643b243b3422130321093b84263b243b143b34221303210b398936432648163b24321303210)) = box11134_10_gram13_run0 := by decide +kernel

private def box11134_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram13_run0.bind (run row11134Orientation.signs 32 0xb98080b990b890439072b052b241b031b421502121305120321093b8b398b183726370639243904351b2b052b342b1426032b2412130321093b8b39851b64296))).map Grid.toRows)
private def box11134_10_gram13_run32 : Option (Grid 12) := box11134_10_gram13_run32Rows.map Grid.ofRows
private theorem box11134_10_gram13_run32_eq : (box11134_10_gram13_run0.bind (run row11134Orientation.signs 32 0xb98080b990b890439072b052b241b031b421502121305120321093b8b398b183726370639243904351b2b052b342b1426032b2412130321093b8b39851b64296)) = box11134_10_gram13_run32 := by decide +kernel

private theorem box11134_10_gram13_run : box11134_10_gram11_right.bind (run row11134Orientation.signs 64 0xb98080b990b890439072b052b241b031b421502121305120321093b8b398b183726370639243904351b2b052b342b1426032b2412130321093b8b39851b64296b183924365b2b342b1425142b6212130321093b8b398b1834263b643b243b3422130321093b84263b243b143b34221303210b398936432648163b24321303210) = box11134_10_gram13_run32 :=
  run_from_eq row11134Orientation.signs 32 32 0xb98080b990b890439072b052b241b031b421502121305120321093b8b398b183726370639243904351b2b052b342b1426032b2412130321093b8b39851b64296b183924365b2b342b1425142b6212130321093b8b398b1834263b643b243b3422130321093b84263b243b143b34221303210b398936432648163b24321303210 box11134_10_gram13_run0_eq (box11134_10_gram13_run32_eq)

def box11134_10_gram13 : Tree 12 := .close 64 0xb98080b990b890439072b052b241b031b421502121305120321093b8b398b183726370639243904351b2b052b342b1426032b2412130321093b8b39851b64296b183924365b2b342b1425142b6212130321093b8b398b1834263b643b243b3422130321093b84263b243b143b34221303210b398936432648163b24321303210
private theorem box11134_10_gram13_checked : box11134_10_gram13.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box11134_10_gram13_run (by decide +kernel)

def box11134_10_gram11 : Tree 12 := .split 63 0xb39832b4b243b3422130321093b8b39832b4b2432130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4213093b8b39832b4b243b34293b8b398321093b8b398b243b3422130321093b8b243b34221303210b24332402130b398936432644031 3 6 (125985748999913) box11134_10_gram12 box11134_10_gram13
private theorem box11134_10_gram11_checked : box11134_10_gram11.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box11134_10_gram11_run box11134_10_gram11_left_eq box11134_10_gram11_right_eq box11134_10_gram12_checked box11134_10_gram13_checked

private def box11134_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11134_10_gram14_run0 : Option (Grid 12) := box11134_10_gram14_run0Rows.map Grid.ofRows
private theorem box11134_10_gram14_run0_eq : (box11134_10_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031)) = box11134_10_gram14_run0 := by decide +kernel

private theorem box11134_10_gram14_run : box11134_10_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031) = box11134_10_gram14_run0 :=
  box11134_10_gram14_run0_eq

def box11134_10_gram14 : Tree 12 := .close 3 0x432032644031
private theorem box11134_10_gram14_checked : box11134_10_gram14.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box11134_10_gram14_run (by decide +kernel)

def box11134_10_gram10 : Tree 12 := .split 0 0x0 3 4 (50755305253706) box11134_10_gram11 box11134_10_gram14
private theorem box11134_10_gram10_checked : box11134_10_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box11134_10_gram10_run box11134_10_gram10_left_eq box11134_10_gram10_right_eq box11134_10_gram11_checked box11134_10_gram14_checked

private def box11134_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram9_right.bind (run row11134Orientation.signs 32 0x40b8b0989043804343629062b05250426032403242b1b2414031b421842143212130321082b963949364326484935062b142b24192418241432121303210b1989364326460838463916381632163))).map Grid.toRows)
private def box11134_10_gram15_run0 : Option (Grid 12) := box11134_10_gram15_run0Rows.map Grid.ofRows
private theorem box11134_10_gram15_run0_eq : (box11134_10_gram9_right.bind (run row11134Orientation.signs 32 0x40b8b0989043804343629062b05250426032403242b1b2414031b421842143212130321082b963949364326484935062b142b24192418241432121303210b1989364326460838463916381632163)) = box11134_10_gram15_run0 := by decide +kernel

private def box11134_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram15_run0.bind (run row11134Orientation.signs 7 0x40b8b0989043804343629062b052))).map Grid.toRows)
private def box11134_10_gram15_run32 : Option (Grid 12) := box11134_10_gram15_run32Rows.map Grid.ofRows
private theorem box11134_10_gram15_run32_eq : (box11134_10_gram15_run0.bind (run row11134Orientation.signs 7 0x40b8b0989043804343629062b052)) = box11134_10_gram15_run32 := by decide +kernel

private theorem box11134_10_gram15_run : box11134_10_gram9_right.bind (run row11134Orientation.signs 39 0x40b8b0989043804343629062b05250426032403242b1b2414031b421842143212130321082b963949364326484935062b142b24192418241432121303210b1989364326460838463916381632163) = box11134_10_gram15_run32 :=
  run_from_eq row11134Orientation.signs 32 7 0x40b8b0989043804343629062b05250426032403242b1b2414031b421842143212130321082b963949364326484935062b142b24192418241432121303210b1989364326460838463916381632163 box11134_10_gram15_run0_eq (box11134_10_gram15_run32_eq)

def box11134_10_gram15 : Tree 12 := .close 39 0x40b8b0989043804343629062b05250426032403242b1b2414031b421842143212130321082b963949364326484935062b142b24192418241432121303210b1989364326460838463916381632163
private theorem box11134_10_gram15_checked : box11134_10_gram15.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box11134_10_gram15_run (by decide +kernel)

def box11134_10_gram9 : Tree 12 := .split 6 0x321021303210213063943264 3 6 (140210389436744) box11134_10_gram10 box11134_10_gram15
private theorem box11134_10_gram9_checked : box11134_10_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box11134_10_gram9_run box11134_10_gram9_left_eq box11134_10_gram9_right_eq box11134_10_gram10_checked box11134_10_gram15_checked

private def box11134_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_10_gram8_right.bind (run row11134Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11134_10_gram16_run0 : Option (Grid 12) := box11134_10_gram16_run0Rows.map Grid.ofRows
private theorem box11134_10_gram16_run0_eq : (box11134_10_gram8_right.bind (run row11134Orientation.signs 2 0x31203264)) = box11134_10_gram16_run0 := by decide +kernel

private theorem box11134_10_gram16_run : box11134_10_gram8_right.bind (run row11134Orientation.signs 2 0x31203264) = box11134_10_gram16_run0 :=
  box11134_10_gram16_run0_eq

def box11134_10_gram16 : Tree 12 := .close 2 0x31203264
private theorem box11134_10_gram16_checked : box11134_10_gram16.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box11134_10_gram16_run (by decide +kernel)

def box11134_10_gram8 : Tree 12 := .split 1 0x4361 3 4 (77104891643162) box11134_10_gram9 box11134_10_gram16
private theorem box11134_10_gram8_checked : box11134_10_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_10_gram8_run box11134_10_gram8_left_eq box11134_10_gram8_right_eq box11134_10_gram9_checked box11134_10_gram16_checked

def box11134_10_gram0 : Tree 12 := .split 3 0x93b8b39893b8 3 6 (111761108563082) box11134_10_gram1 box11134_10_gram8
private theorem box11134_10_gram0_checked : box11134_10_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_10_start = true :=
  Tree.checkToFrom_split_eq box11134_10_gram0_run box11134_10_gram0_left_eq box11134_10_gram0_right_eq box11134_10_gram1_checked box11134_10_gram8_checked

def box11134_10 : CoherenceTree 12 := .box box11134_10_gram0

theorem box11134_10_checked : box11134_10.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11134_10_gram0)
    box11134_10_start_eq box11134_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
