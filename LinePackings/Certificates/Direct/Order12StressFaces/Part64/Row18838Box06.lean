module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18838Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18838 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18838_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18838Pattern row18838Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box18838_6_start : Option (Grid 12) := box18838_6_startRows.map Grid.ofRows
private theorem box18838_6_start_eq : (some (angleStart row18838Pattern row18838Cuts (206004498580110, 206373934487043))) = box18838_6_start := by decide +kernel

private def box18838_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_start.bind (run row18838Orientation.signs 16 0x21536152653221303210215321303210215321303210a3862153326021303210))).map Grid.toRows)
private def box18838_6_gram0_run0 : Option (Grid 12) := box18838_6_gram0_run0Rows.map Grid.ofRows
private theorem box18838_6_gram0_run0_eq : (box18838_6_start.bind (run row18838Orientation.signs 16 0x21536152653221303210215321303210215321303210a3862153326021303210)) = box18838_6_gram0_run0 := by decide +kernel

private theorem box18838_6_gram0_run : box18838_6_start.bind (run row18838Orientation.signs 16 0x21536152653221303210215321303210215321303210a3862153326021303210) = box18838_6_gram0_run0 :=
  box18838_6_gram0_run0_eq

private def box18838_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram0_run0 0 0 8 9 (113065928756824) false).map Grid.toRows)
private def box18838_6_gram0_left : Option (Grid 12) := box18838_6_gram0_leftRows.map Grid.ofRows
private theorem box18838_6_gram0_left_eq : splitChild? row18838Orientation.signs box18838_6_gram0_run0 0 0 8 9 (113065928756824) false = box18838_6_gram0_left := by decide +kernel

private def box18838_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram0_run0 0 0 8 9 (113065928756824) true).map Grid.toRows)
private def box18838_6_gram0_right : Option (Grid 12) := box18838_6_gram0_rightRows.map Grid.ofRows
private theorem box18838_6_gram0_right_eq : splitChild? row18838Orientation.signs box18838_6_gram0_run0 0 0 8 9 (113065928756824) true = box18838_6_gram0_right := by decide +kernel

private def box18838_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram0_left.bind (run row18838Orientation.signs 11 0xa365653261323210a265215321303210215321303210))).map Grid.toRows)
private def box18838_6_gram1_run0 : Option (Grid 12) := box18838_6_gram1_run0Rows.map Grid.ofRows
private theorem box18838_6_gram1_run0_eq : (box18838_6_gram0_left.bind (run row18838Orientation.signs 11 0xa365653261323210a265215321303210215321303210)) = box18838_6_gram1_run0 := by decide +kernel

private theorem box18838_6_gram1_run : box18838_6_gram0_left.bind (run row18838Orientation.signs 11 0xa365653261323210a265215321303210215321303210) = box18838_6_gram1_run0 :=
  box18838_6_gram1_run0_eq

private def box18838_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram1_run0 0 0 7 8 (115294288355272) false).map Grid.toRows)
private def box18838_6_gram1_left : Option (Grid 12) := box18838_6_gram1_leftRows.map Grid.ofRows
private theorem box18838_6_gram1_left_eq : splitChild? row18838Orientation.signs box18838_6_gram1_run0 0 0 7 8 (115294288355272) false = box18838_6_gram1_left := by decide +kernel

private def box18838_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram1_run0 0 0 7 8 (115294288355272) true).map Grid.toRows)
private def box18838_6_gram1_right : Option (Grid 12) := box18838_6_gram1_rightRows.map Grid.ofRows
private theorem box18838_6_gram1_right_eq : splitChild? row18838Orientation.signs box18838_6_gram1_run0 0 0 7 8 (115294288355272) true = box18838_6_gram1_right := by decide +kernel

private def box18838_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram1_left.bind (run row18838Orientation.signs 1 0x8173))).map Grid.toRows)
private def box18838_6_gram2_run0 : Option (Grid 12) := box18838_6_gram2_run0Rows.map Grid.ofRows
private theorem box18838_6_gram2_run0_eq : (box18838_6_gram1_left.bind (run row18838Orientation.signs 1 0x8173)) = box18838_6_gram2_run0 := by decide +kernel

private theorem box18838_6_gram2_run : box18838_6_gram1_left.bind (run row18838Orientation.signs 1 0x8173) = box18838_6_gram2_run0 :=
  box18838_6_gram2_run0_eq

private def box18838_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram2_run0 0 0 8 9 (66565018421401) false).map Grid.toRows)
private def box18838_6_gram2_left : Option (Grid 12) := box18838_6_gram2_leftRows.map Grid.ofRows
private theorem box18838_6_gram2_left_eq : splitChild? row18838Orientation.signs box18838_6_gram2_run0 0 0 8 9 (66565018421401) false = box18838_6_gram2_left := by decide +kernel

private def box18838_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram2_run0 0 0 8 9 (66565018421401) true).map Grid.toRows)
private def box18838_6_gram2_right : Option (Grid 12) := box18838_6_gram2_rightRows.map Grid.ofRows
private theorem box18838_6_gram2_right_eq : splitChild? row18838Orientation.signs box18838_6_gram2_run0 0 0 8 9 (66565018421401) true = box18838_6_gram2_right := by decide +kernel

private def box18838_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram2_left.bind (run row18838Orientation.signs 32 0x9187918481748764816461327691321071a9a16581949164216365326132a7612130321076986498a165918461849864216365322130321064986184986421632130321064986184986421636498618498646498))).map Grid.toRows)
private def box18838_6_gram3_run0 : Option (Grid 12) := box18838_6_gram3_run0Rows.map Grid.ofRows
private theorem box18838_6_gram3_run0_eq : (box18838_6_gram2_left.bind (run row18838Orientation.signs 32 0x9187918481748764816461327691321071a9a16581949164216365326132a7612130321076986498a165918461849864216365322130321064986184986421632130321064986184986421636498618498646498)) = box18838_6_gram3_run0 := by decide +kernel

private def box18838_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram3_run0.bind (run row18838Orientation.signs 10 0x9187918481748764816461327691321071a9a165))).map Grid.toRows)
private def box18838_6_gram3_run32 : Option (Grid 12) := box18838_6_gram3_run32Rows.map Grid.ofRows
private theorem box18838_6_gram3_run32_eq : (box18838_6_gram3_run0.bind (run row18838Orientation.signs 10 0x9187918481748764816461327691321071a9a165)) = box18838_6_gram3_run32 := by decide +kernel

private theorem box18838_6_gram3_run : box18838_6_gram2_left.bind (run row18838Orientation.signs 42 0x9187918481748764816461327691321071a9a16581949164216365326132a7612130321076986498a165918461849864216365322130321064986184986421632130321064986184986421636498618498646498) = box18838_6_gram3_run32 :=
  run_from_eq row18838Orientation.signs 32 10 0x9187918481748764816461327691321071a9a16581949164216365326132a7612130321076986498a165918461849864216365322130321064986184986421632130321064986184986421636498618498646498 box18838_6_gram3_run0_eq (box18838_6_gram3_run32_eq)

def box18838_6_gram3 : Tree 12 := .close 42 0x9187918481748764816461327691321071a9a16581949164216365326132a7612130321076986498a165918461849864216365322130321064986184986421632130321064986184986421636498618498646498
private theorem box18838_6_gram3_checked : box18838_6_gram3.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box18838_6_gram3_run (by decide +kernel)

private def box18838_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram2_right.bind (run row18838Orientation.signs 2 0x61846498))).map Grid.toRows)
private def box18838_6_gram4_run0 : Option (Grid 12) := box18838_6_gram4_run0Rows.map Grid.ofRows
private theorem box18838_6_gram4_run0_eq : (box18838_6_gram2_right.bind (run row18838Orientation.signs 2 0x61846498)) = box18838_6_gram4_run0 := by decide +kernel

private theorem box18838_6_gram4_run : box18838_6_gram2_right.bind (run row18838Orientation.signs 2 0x61846498) = box18838_6_gram4_run0 :=
  box18838_6_gram4_run0_eq

private def box18838_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram4_run0 0 0 7 8 (69907557819072) false).map Grid.toRows)
private def box18838_6_gram4_left : Option (Grid 12) := box18838_6_gram4_leftRows.map Grid.ofRows
private theorem box18838_6_gram4_left_eq : splitChild? row18838Orientation.signs box18838_6_gram4_run0 0 0 7 8 (69907557819072) false = box18838_6_gram4_left := by decide +kernel

private def box18838_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram4_run0 0 0 7 8 (69907557819072) true).map Grid.toRows)
private def box18838_6_gram4_right : Option (Grid 12) := box18838_6_gram4_rightRows.map Grid.ofRows
private theorem box18838_6_gram4_right_eq : splitChild? row18838Orientation.signs box18838_6_gram4_run0 0 0 7 8 (69907557819072) true = box18838_6_gram4_right := by decide +kernel

private def box18838_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram4_left.bind (run row18838Orientation.signs 5 0x81979187918481748173))).map Grid.toRows)
private def box18838_6_gram5_run0 : Option (Grid 12) := box18838_6_gram5_run0Rows.map Grid.ofRows
private theorem box18838_6_gram5_run0_eq : (box18838_6_gram4_left.bind (run row18838Orientation.signs 5 0x81979187918481748173)) = box18838_6_gram5_run0 := by decide +kernel

private theorem box18838_6_gram5_run : box18838_6_gram4_left.bind (run row18838Orientation.signs 5 0x81979187918481748173) = box18838_6_gram5_run0 :=
  box18838_6_gram5_run0_eq

def box18838_6_gram5 : Tree 12 := .close 5 0x81979187918481748173
private theorem box18838_6_gram5_checked : box18838_6_gram5.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box18838_6_gram5_run (by decide +kernel)

private def box18838_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram4_right.bind (run row18838Orientation.signs 4 0xa253a3b7a798b387))).map Grid.toRows)
private def box18838_6_gram6_run0 : Option (Grid 12) := box18838_6_gram6_run0Rows.map Grid.ofRows
private theorem box18838_6_gram6_run0_eq : (box18838_6_gram4_right.bind (run row18838Orientation.signs 4 0xa253a3b7a798b387)) = box18838_6_gram6_run0 := by decide +kernel

private theorem box18838_6_gram6_run : box18838_6_gram4_right.bind (run row18838Orientation.signs 4 0xa253a3b7a798b387) = box18838_6_gram6_run0 :=
  box18838_6_gram6_run0_eq

private def box18838_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram6_run0 0 0 8 9 (89815473589112) false).map Grid.toRows)
private def box18838_6_gram6_left : Option (Grid 12) := box18838_6_gram6_leftRows.map Grid.ofRows
private theorem box18838_6_gram6_left_eq : splitChild? row18838Orientation.signs box18838_6_gram6_run0 0 0 8 9 (89815473589112) false = box18838_6_gram6_left := by decide +kernel

private def box18838_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram6_run0 0 0 8 9 (89815473589112) true).map Grid.toRows)
private def box18838_6_gram6_right : Option (Grid 12) := box18838_6_gram6_rightRows.map Grid.ofRows
private theorem box18838_6_gram6_right_eq : splitChild? row18838Orientation.signs box18838_6_gram6_run0 0 0 8 9 (89815473589112) true = box18838_6_gram6_right := by decide +kernel

private def box18838_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram6_left.bind (run row18838Orientation.signs 2 0xa1636498))).map Grid.toRows)
private def box18838_6_gram7_run0 : Option (Grid 12) := box18838_6_gram7_run0Rows.map Grid.ofRows
private theorem box18838_6_gram7_run0_eq : (box18838_6_gram6_left.bind (run row18838Orientation.signs 2 0xa1636498)) = box18838_6_gram7_run0 := by decide +kernel

private theorem box18838_6_gram7_run : box18838_6_gram6_left.bind (run row18838Orientation.signs 2 0xa1636498) = box18838_6_gram7_run0 :=
  box18838_6_gram7_run0_eq

private def box18838_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram7_run0 0 0 7 8 (92600923087172) false).map Grid.toRows)
private def box18838_6_gram7_left : Option (Grid 12) := box18838_6_gram7_leftRows.map Grid.ofRows
private theorem box18838_6_gram7_left_eq : splitChild? row18838Orientation.signs box18838_6_gram7_run0 0 0 7 8 (92600923087172) false = box18838_6_gram7_left := by decide +kernel

private def box18838_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram7_run0 0 0 7 8 (92600923087172) true).map Grid.toRows)
private def box18838_6_gram7_right : Option (Grid 12) := box18838_6_gram7_rightRows.map Grid.ofRows
private theorem box18838_6_gram7_right_eq : splitChild? row18838Orientation.signs box18838_6_gram7_run0 0 0 7 8 (92600923087172) true = box18838_6_gram7_right := by decide +kernel

private def box18838_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram7_left.bind (run row18838Orientation.signs 8 0x32616321321021a6a165618481748173))).map Grid.toRows)
private def box18838_6_gram8_run0 : Option (Grid 12) := box18838_6_gram8_run0Rows.map Grid.ofRows
private theorem box18838_6_gram8_run0_eq : (box18838_6_gram7_left.bind (run row18838Orientation.signs 8 0x32616321321021a6a165618481748173)) = box18838_6_gram8_run0 := by decide +kernel

private theorem box18838_6_gram8_run : box18838_6_gram7_left.bind (run row18838Orientation.signs 8 0x32616321321021a6a165618481748173) = box18838_6_gram8_run0 :=
  box18838_6_gram8_run0_eq

def box18838_6_gram8 : Tree 12 := .close 8 0x32616321321021a6a165618481748173
private theorem box18838_6_gram8_checked : box18838_6_gram8.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box18838_6_gram8_run (by decide +kernel)

private def box18838_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram7_right.bind (run row18838Orientation.signs 19 0xa162a632a1326132a26121303210a3b721a6a263a163a653a253a798a3b7b387a16561848174))).map Grid.toRows)
private def box18838_6_gram9_run0 : Option (Grid 12) := box18838_6_gram9_run0Rows.map Grid.ofRows
private theorem box18838_6_gram9_run0_eq : (box18838_6_gram7_right.bind (run row18838Orientation.signs 19 0xa162a632a1326132a26121303210a3b721a6a263a163a653a253a798a3b7b387a16561848174)) = box18838_6_gram9_run0 := by decide +kernel

private theorem box18838_6_gram9_run : box18838_6_gram7_right.bind (run row18838Orientation.signs 19 0xa162a632a1326132a26121303210a3b721a6a263a163a653a253a798a3b7b387a16561848174) = box18838_6_gram9_run0 :=
  box18838_6_gram9_run0_eq

def box18838_6_gram9 : Tree 12 := .close 19 0xa162a632a1326132a26121303210a3b721a6a263a163a653a253a798a3b7b387a16561848174
private theorem box18838_6_gram9_checked : box18838_6_gram9.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box18838_6_gram9_run (by decide +kernel)

def box18838_6_gram7 : Tree 12 := .split 2 0xa1636498 7 8 (92600923087172) box18838_6_gram8 box18838_6_gram9
private theorem box18838_6_gram7_checked : box18838_6_gram7.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box18838_6_gram7_run box18838_6_gram7_left_eq box18838_6_gram7_right_eq box18838_6_gram8_checked box18838_6_gram9_checked

private def box18838_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram6_right.bind (run row18838Orientation.signs 16 0xa176a165618471838173769171a98196a1659184617476917698649881969184))).map Grid.toRows)
private def box18838_6_gram10_run0 : Option (Grid 12) := box18838_6_gram10_run0Rows.map Grid.ofRows
private theorem box18838_6_gram10_run0_eq : (box18838_6_gram6_right.bind (run row18838Orientation.signs 16 0xa176a165618471838173769171a98196a1659184617476917698649881969184)) = box18838_6_gram10_run0 := by decide +kernel

private theorem box18838_6_gram10_run : box18838_6_gram6_right.bind (run row18838Orientation.signs 16 0xa176a165618471838173769171a98196a1659184617476917698649881969184) = box18838_6_gram10_run0 :=
  box18838_6_gram10_run0_eq

def box18838_6_gram10 : Tree 12 := .close 16 0xa176a165618471838173769171a98196a1659184617476917698649881969184
private theorem box18838_6_gram10_checked : box18838_6_gram10.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box18838_6_gram10_run (by decide +kernel)

def box18838_6_gram6 : Tree 12 := .split 4 0xa253a3b7a798b387 8 9 (89815473589112) box18838_6_gram7 box18838_6_gram10
private theorem box18838_6_gram6_checked : box18838_6_gram6.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box18838_6_gram6_run box18838_6_gram6_left_eq box18838_6_gram6_right_eq box18838_6_gram7_checked box18838_6_gram10_checked

def box18838_6_gram4 : Tree 12 := .split 2 0x61846498 7 8 (69907557819072) box18838_6_gram5 box18838_6_gram6
private theorem box18838_6_gram4_checked : box18838_6_gram4.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box18838_6_gram4_run box18838_6_gram4_left_eq box18838_6_gram4_right_eq box18838_6_gram5_checked box18838_6_gram6_checked

def box18838_6_gram2 : Tree 12 := .split 1 0x8173 8 9 (66565018421401) box18838_6_gram3 box18838_6_gram4
private theorem box18838_6_gram2_checked : box18838_6_gram2.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box18838_6_gram2_run box18838_6_gram2_left_eq box18838_6_gram2_right_eq box18838_6_gram3_checked box18838_6_gram4_checked

private theorem box18838_6_gram11_run : box18838_6_gram1_right.bind (run row18838Orientation.signs 0 0x0) = box18838_6_gram1_right :=
  run_from_zero row18838Orientation.signs 0 box18838_6_gram1_right

private def box18838_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram1_right 0 0 8 9 (66565018421401) false).map Grid.toRows)
private def box18838_6_gram11_left : Option (Grid 12) := box18838_6_gram11_leftRows.map Grid.ofRows
private theorem box18838_6_gram11_left_eq : splitChild? row18838Orientation.signs box18838_6_gram1_right 0 0 8 9 (66565018421401) false = box18838_6_gram11_left := by decide +kernel

private def box18838_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram1_right 0 0 8 9 (66565018421401) true).map Grid.toRows)
private def box18838_6_gram11_right : Option (Grid 12) := box18838_6_gram11_rightRows.map Grid.ofRows
private theorem box18838_6_gram11_right_eq : splitChild? row18838Orientation.signs box18838_6_gram1_right 0 0 8 9 (66565018421401) true = box18838_6_gram11_right := by decide +kernel

private def box18838_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram11_left.bind (run row18838Orientation.signs 32 0xa296928692a382a3a873a263a653a2536532321093a8a8b7a3b7b38782a6b3a5a36598648764a783b56321637653a253653221303210b6a86498a8b7a3b7b38775a6b365a365b674617498648764a783b5632163653221303210b6a876986498a8b7a3b7b387b365617498648764b5632163a76175bab6a876986498a8b7b387a176a165617498648764b563b6a8a798769864986184986487646498))).map Grid.toRows)
private def box18838_6_gram12_run0 : Option (Grid 12) := box18838_6_gram12_run0Rows.map Grid.ofRows
private theorem box18838_6_gram12_run0_eq : (box18838_6_gram11_left.bind (run row18838Orientation.signs 32 0xa296928692a382a3a873a263a653a2536532321093a8a8b7a3b7b38782a6b3a5a36598648764a783b56321637653a253653221303210b6a86498a8b7a3b7b38775a6b365a365b674617498648764a783b5632163653221303210b6a876986498a8b7a3b7b387b365617498648764b5632163a76175bab6a876986498a8b7b387a176a165617498648764b563b6a8a798769864986184986487646498)) = box18838_6_gram12_run0 := by decide +kernel

private def box18838_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram12_run0.bind (run row18838Orientation.signs 32 0xa296928692a382a3a873a263a653a2536532321093a8a8b7a3b7b38782a6b3a5a36598648764a783b56321637653a253653221303210b6a86498a8b7a3b7b38775a6b365a365b674617498648764a783b5632163653221303210b6a8))).map Grid.toRows)
private def box18838_6_gram12_run32 : Option (Grid 12) := box18838_6_gram12_run32Rows.map Grid.ofRows
private theorem box18838_6_gram12_run32_eq : (box18838_6_gram12_run0.bind (run row18838Orientation.signs 32 0xa296928692a382a3a873a263a653a2536532321093a8a8b7a3b7b38782a6b3a5a36598648764a783b56321637653a253653221303210b6a86498a8b7a3b7b38775a6b365a365b674617498648764a783b5632163653221303210b6a8)) = box18838_6_gram12_run32 := by decide +kernel

private def box18838_6_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram12_run32.bind (run row18838Orientation.signs 14 0xa296928692a382a3a873a263a653a2536532321093a8a8b7a3b7b387))).map Grid.toRows)
private def box18838_6_gram12_run64 : Option (Grid 12) := box18838_6_gram12_run64Rows.map Grid.ofRows
private theorem box18838_6_gram12_run64_eq : (box18838_6_gram12_run32.bind (run row18838Orientation.signs 14 0xa296928692a382a3a873a263a653a2536532321093a8a8b7a3b7b387)) = box18838_6_gram12_run64 := by decide +kernel

private theorem box18838_6_gram12_run : box18838_6_gram11_left.bind (run row18838Orientation.signs 78 0xa296928692a382a3a873a263a653a2536532321093a8a8b7a3b7b38782a6b3a5a36598648764a783b56321637653a253653221303210b6a86498a8b7a3b7b38775a6b365a365b674617498648764a783b5632163653221303210b6a876986498a8b7a3b7b387b365617498648764b5632163a76175bab6a876986498a8b7b387a176a165617498648764b563b6a8a798769864986184986487646498) = box18838_6_gram12_run64 :=
  run_from_eq row18838Orientation.signs 32 46 0xa296928692a382a3a873a263a653a2536532321093a8a8b7a3b7b38782a6b3a5a36598648764a783b56321637653a253653221303210b6a86498a8b7a3b7b38775a6b365a365b674617498648764a783b5632163653221303210b6a876986498a8b7a3b7b387b365617498648764b5632163a76175bab6a876986498a8b7b387a176a165617498648764b563b6a8a798769864986184986487646498 box18838_6_gram12_run0_eq (run_from_eq row18838Orientation.signs 32 14 0xa296928692a382a3a873a263a653a2536532321093a8a8b7a3b7b38782a6b3a5a36598648764a783b56321637653a253653221303210b6a86498a8b7a3b7b38775a6b365a365b674617498648764a783b5632163653221303210b6a8 box18838_6_gram12_run32_eq (box18838_6_gram12_run64_eq))

def box18838_6_gram12 : Tree 12 := .close 78 0xa296928692a382a3a873a263a653a2536532321093a8a8b7a3b7b38782a6b3a5a36598648764a783b56321637653a253653221303210b6a86498a8b7a3b7b38775a6b365a365b674617498648764a783b5632163653221303210b6a876986498a8b7a3b7b387b365617498648764b5632163a76175bab6a876986498a8b7b387a176a165617498648764b563b6a8a798769864986184986487646498
private theorem box18838_6_gram12_checked : box18838_6_gram12.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box18838_6_gram12_run (by decide +kernel)

private def box18838_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram11_right.bind (run row18838Orientation.signs 1 0xa798))).map Grid.toRows)
private def box18838_6_gram13_run0 : Option (Grid 12) := box18838_6_gram13_run0Rows.map Grid.ofRows
private theorem box18838_6_gram13_run0_eq : (box18838_6_gram11_right.bind (run row18838Orientation.signs 1 0xa798)) = box18838_6_gram13_run0 := by decide +kernel

private theorem box18838_6_gram13_run : box18838_6_gram11_right.bind (run row18838Orientation.signs 1 0xa798) = box18838_6_gram13_run0 :=
  box18838_6_gram13_run0_eq

private def box18838_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram13_run0 0 0 7 8 (160681018891471) false).map Grid.toRows)
private def box18838_6_gram13_left : Option (Grid 12) := box18838_6_gram13_leftRows.map Grid.ofRows
private theorem box18838_6_gram13_left_eq : splitChild? row18838Orientation.signs box18838_6_gram13_run0 0 0 7 8 (160681018891471) false = box18838_6_gram13_left := by decide +kernel

private def box18838_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18838Orientation.signs box18838_6_gram13_run0 0 0 7 8 (160681018891471) true).map Grid.toRows)
private def box18838_6_gram13_right : Option (Grid 12) := box18838_6_gram13_rightRows.map Grid.ofRows
private theorem box18838_6_gram13_right_eq : splitChild? row18838Orientation.signs box18838_6_gram13_run0 0 0 7 8 (160681018891471) true = box18838_6_gram13_right := by decide +kernel

private def box18838_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram13_left.bind (run row18838Orientation.signs 7 0xa7b8a8b7a783a873a8b7a3b7b387))).map Grid.toRows)
private def box18838_6_gram14_run0 : Option (Grid 12) := box18838_6_gram14_run0Rows.map Grid.ofRows
private theorem box18838_6_gram14_run0_eq : (box18838_6_gram13_left.bind (run row18838Orientation.signs 7 0xa7b8a8b7a783a873a8b7a3b7b387)) = box18838_6_gram14_run0 := by decide +kernel

private theorem box18838_6_gram14_run : box18838_6_gram13_left.bind (run row18838Orientation.signs 7 0xa7b8a8b7a783a873a8b7a3b7b387) = box18838_6_gram14_run0 :=
  box18838_6_gram14_run0_eq

def box18838_6_gram14 : Tree 12 := .close 7 0xa7b8a8b7a783a873a8b7a3b7b387
private theorem box18838_6_gram14_checked : box18838_6_gram14.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box18838_6_gram14_run (by decide +kernel)

private def box18838_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram13_right.bind (run row18838Orientation.signs 1 0x9087))).map Grid.toRows)
private def box18838_6_gram15_run0 : Option (Grid 12) := box18838_6_gram15_run0Rows.map Grid.ofRows
private theorem box18838_6_gram15_run0_eq : (box18838_6_gram13_right.bind (run row18838Orientation.signs 1 0x9087)) = box18838_6_gram15_run0 := by decide +kernel

private theorem box18838_6_gram15_run : box18838_6_gram13_right.bind (run row18838Orientation.signs 1 0x9087) = box18838_6_gram15_run0 :=
  box18838_6_gram15_run0_eq

def box18838_6_gram15 : Tree 12 := .close 1 0x9087
private theorem box18838_6_gram15_checked : box18838_6_gram15.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box18838_6_gram15_run (by decide +kernel)

def box18838_6_gram13 : Tree 12 := .split 1 0xa798 7 8 (160681018891471) box18838_6_gram14 box18838_6_gram15
private theorem box18838_6_gram13_checked : box18838_6_gram13.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box18838_6_gram13_run box18838_6_gram13_left_eq box18838_6_gram13_right_eq box18838_6_gram14_checked box18838_6_gram15_checked

def box18838_6_gram11 : Tree 12 := .split 0 0x0 8 9 (66565018421401) box18838_6_gram12 box18838_6_gram13
private theorem box18838_6_gram11_checked : box18838_6_gram11.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box18838_6_gram11_run box18838_6_gram11_left_eq box18838_6_gram11_right_eq box18838_6_gram12_checked box18838_6_gram13_checked

def box18838_6_gram1 : Tree 12 := .split 11 0xa365653261323210a265215321303210215321303210 7 8 (115294288355272) box18838_6_gram2 box18838_6_gram11
private theorem box18838_6_gram1_checked : box18838_6_gram1.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box18838_6_gram1_run box18838_6_gram1_left_eq box18838_6_gram1_right_eq box18838_6_gram2_checked box18838_6_gram11_checked

private def box18838_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18838_6_gram0_right.bind (run row18838Orientation.signs 24 0x91a8a197819661a5918498a3a891a3b7a1978196a36561949184a798b398819681946194918481636532613221303210))).map Grid.toRows)
private def box18838_6_gram16_run0 : Option (Grid 12) := box18838_6_gram16_run0Rows.map Grid.ofRows
private theorem box18838_6_gram16_run0_eq : (box18838_6_gram0_right.bind (run row18838Orientation.signs 24 0x91a8a197819661a5918498a3a891a3b7a1978196a36561949184a798b398819681946194918481636532613221303210)) = box18838_6_gram16_run0 := by decide +kernel

private theorem box18838_6_gram16_run : box18838_6_gram0_right.bind (run row18838Orientation.signs 24 0x91a8a197819661a5918498a3a891a3b7a1978196a36561949184a798b398819681946194918481636532613221303210) = box18838_6_gram16_run0 :=
  box18838_6_gram16_run0_eq

def box18838_6_gram16 : Tree 12 := .close 24 0x91a8a197819661a5918498a3a891a3b7a1978196a36561949184a798b398819681946194918481636532613221303210
private theorem box18838_6_gram16_checked : box18838_6_gram16.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box18838_6_gram16_run (by decide +kernel)

def box18838_6_gram0 : Tree 12 := .split 16 0x21536152653221303210215321303210215321303210a3862153326021303210 8 9 (113065928756824) box18838_6_gram1 box18838_6_gram16
private theorem box18838_6_gram0_checked : box18838_6_gram0.checkToFrom row18838Orientation.signs (fun _ => false) box18838_6_start = true :=
  Tree.checkToFrom_split_eq box18838_6_gram0_run box18838_6_gram0_left_eq box18838_6_gram0_right_eq box18838_6_gram1_checked box18838_6_gram16_checked

def box18838_6 : CoherenceTree 12 := .box box18838_6_gram0

theorem box18838_6_checked : box18838_6.withAngles row18838Pattern row18838Orientation.signs row18838Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18838Pattern) (s := row18838Orientation.signs) (cuts := row18838Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box18838_6_gram0)
    box18838_6_start_eq box18838_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
