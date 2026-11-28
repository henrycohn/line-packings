module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box22836_10_start : Option (Grid 12) := box22836_10_startRows.map Grid.ofRows
private theorem box22836_10_start_eq : (some (angleStart row22836Pattern row22836Cuts (208959985835573, 209329421742506))) = box22836_10_start := by decide +kernel

private def box22836_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_start.bind (run row22836Orientation.signs 14 0xa3b8b3a88051502121303210a3b82153548143817351439021303210))).map Grid.toRows)
private def box22836_10_gram0_run0 : Option (Grid 12) := box22836_10_gram0_run0Rows.map Grid.ofRows
private theorem box22836_10_gram0_run0_eq : (box22836_10_start.bind (run row22836Orientation.signs 14 0xa3b8b3a88051502121303210a3b82153548143817351439021303210)) = box22836_10_gram0_run0 := by decide +kernel

private theorem box22836_10_gram0_run : box22836_10_start.bind (run row22836Orientation.signs 14 0xa3b8b3a88051502121303210a3b82153548143817351439021303210) = box22836_10_gram0_run0 :=
  box22836_10_gram0_run0_eq

private def box22836_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram0_run0 0 0 3 4 (126587037229733) false).map Grid.toRows)
private def box22836_10_gram0_left : Option (Grid 12) := box22836_10_gram0_leftRows.map Grid.ofRows
private theorem box22836_10_gram0_left_eq : splitChild? row22836Orientation.signs box22836_10_gram0_run0 0 0 3 4 (126587037229733) false = box22836_10_gram0_left := by decide +kernel

private def box22836_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram0_run0 0 0 3 4 (126587037229733) true).map Grid.toRows)
private def box22836_10_gram0_right : Option (Grid 12) := box22836_10_gram0_rightRows.map Grid.ofRows
private theorem box22836_10_gram0_right_eq : splitChild? row22836Orientation.signs box22836_10_gram0_run0 0 0 3 4 (126587037229733) true = box22836_10_gram0_right := by decide +kernel

private def box22836_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram0_left.bind (run row22836Orientation.signs 9 0x321021533210213032102153213032102153))).map Grid.toRows)
private def box22836_10_gram1_run0 : Option (Grid 12) := box22836_10_gram1_run0Rows.map Grid.ofRows
private theorem box22836_10_gram1_run0_eq : (box22836_10_gram0_left.bind (run row22836Orientation.signs 9 0x321021533210213032102153213032102153)) = box22836_10_gram1_run0 := by decide +kernel

private theorem box22836_10_gram1_run : box22836_10_gram0_left.bind (run row22836Orientation.signs 9 0x321021533210213032102153213032102153) = box22836_10_gram1_run0 :=
  box22836_10_gram1_run0_eq

private def box22836_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram1_run0 0 0 3 10 (-92434832834618) false).map Grid.toRows)
private def box22836_10_gram1_left : Option (Grid 12) := box22836_10_gram1_leftRows.map Grid.ofRows
private theorem box22836_10_gram1_left_eq : splitChild? row22836Orientation.signs box22836_10_gram1_run0 0 0 3 10 (-92434832834618) false = box22836_10_gram1_left := by decide +kernel

private def box22836_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram1_run0 0 0 3 10 (-92434832834618) true).map Grid.toRows)
private def box22836_10_gram1_right : Option (Grid 12) := box22836_10_gram1_rightRows.map Grid.ofRows
private theorem box22836_10_gram1_right_eq : splitChild? row22836Orientation.signs box22836_10_gram1_run0 0 0 3 10 (-92434832834618) true = box22836_10_gram1_right := by decide +kernel

private def box22836_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram1_left.bind (run row22836Orientation.signs 9 0xa083a0538053503153baa3b8b3a8a583a532))).map Grid.toRows)
private def box22836_10_gram2_run0 : Option (Grid 12) := box22836_10_gram2_run0Rows.map Grid.ofRows
private theorem box22836_10_gram2_run0_eq : (box22836_10_gram1_left.bind (run row22836Orientation.signs 9 0xa083a0538053503153baa3b8b3a8a583a532)) = box22836_10_gram2_run0 := by decide +kernel

private theorem box22836_10_gram2_run : box22836_10_gram1_left.bind (run row22836Orientation.signs 9 0xa083a0538053503153baa3b8b3a8a583a532) = box22836_10_gram2_run0 :=
  box22836_10_gram2_run0_eq

def box22836_10_gram2 : Tree 12 := .close 9 0xa083a0538053503153baa3b8b3a8a583a532
private theorem box22836_10_gram2_checked : box22836_10_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box22836_10_gram2_run (by decide +kernel)

private theorem box22836_10_gram3_run : box22836_10_gram1_right.bind (run row22836Orientation.signs 0 0x0) = box22836_10_gram1_right :=
  run_from_zero row22836Orientation.signs 0 box22836_10_gram1_right

private def box22836_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram1_right 0 0 3 4 (88989532615157) false).map Grid.toRows)
private def box22836_10_gram3_left : Option (Grid 12) := box22836_10_gram3_leftRows.map Grid.ofRows
private theorem box22836_10_gram3_left_eq : splitChild? row22836Orientation.signs box22836_10_gram1_right 0 0 3 4 (88989532615157) false = box22836_10_gram3_left := by decide +kernel

private def box22836_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram1_right 0 0 3 4 (88989532615157) true).map Grid.toRows)
private def box22836_10_gram3_right : Option (Grid 12) := box22836_10_gram3_rightRows.map Grid.ofRows
private theorem box22836_10_gram3_right_eq : splitChild? row22836Orientation.signs box22836_10_gram1_right 0 0 3 4 (88989532615157) true = box22836_10_gram3_right := by decide +kernel

private def box22836_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram3_left.bind (run row22836Orientation.signs 5 0x54838453854353415431))).map Grid.toRows)
private def box22836_10_gram4_run0 : Option (Grid 12) := box22836_10_gram4_run0Rows.map Grid.ofRows
private theorem box22836_10_gram4_run0_eq : (box22836_10_gram3_left.bind (run row22836Orientation.signs 5 0x54838453854353415431)) = box22836_10_gram4_run0 := by decide +kernel

private theorem box22836_10_gram4_run : box22836_10_gram3_left.bind (run row22836Orientation.signs 5 0x54838453854353415431) = box22836_10_gram4_run0 :=
  box22836_10_gram4_run0_eq

def box22836_10_gram4 : Tree 12 := .close 5 0x54838453854353415431
private theorem box22836_10_gram4_checked : box22836_10_gram4.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box22836_10_gram4_run (by decide +kernel)

private def box22836_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram3_right.bind (run row22836Orientation.signs 3 0x76a464904031))).map Grid.toRows)
private def box22836_10_gram5_run0 : Option (Grid 12) := box22836_10_gram5_run0Rows.map Grid.ofRows
private theorem box22836_10_gram5_run0_eq : (box22836_10_gram3_right.bind (run row22836Orientation.signs 3 0x76a464904031)) = box22836_10_gram5_run0 := by decide +kernel

private theorem box22836_10_gram5_run : box22836_10_gram3_right.bind (run row22836Orientation.signs 3 0x76a464904031) = box22836_10_gram5_run0 :=
  box22836_10_gram5_run0_eq

private def box22836_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram5_run0 0 0 3 10 (-60606597546664) false).map Grid.toRows)
private def box22836_10_gram5_left : Option (Grid 12) := box22836_10_gram5_leftRows.map Grid.ofRows
private theorem box22836_10_gram5_left_eq : splitChild? row22836Orientation.signs box22836_10_gram5_run0 0 0 3 10 (-60606597546664) false = box22836_10_gram5_left := by decide +kernel

private def box22836_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram5_run0 0 0 3 10 (-60606597546664) true).map Grid.toRows)
private def box22836_10_gram5_right : Option (Grid 12) := box22836_10_gram5_rightRows.map Grid.ofRows
private theorem box22836_10_gram5_right_eq : splitChild? row22836Orientation.signs box22836_10_gram5_run0 0 0 3 10 (-60606597546664) true = box22836_10_gram5_right := by decide +kernel

private def box22836_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram5_left.bind (run row22836Orientation.signs 17 0x732032b77394709497b3b25373b2324053a842a7a5b3a2b3b9a3b253b3a873a8a532))).map Grid.toRows)
private def box22836_10_gram6_run0 : Option (Grid 12) := box22836_10_gram6_run0Rows.map Grid.ofRows
private theorem box22836_10_gram6_run0_eq : (box22836_10_gram5_left.bind (run row22836Orientation.signs 17 0x732032b77394709497b3b25373b2324053a842a7a5b3a2b3b9a3b253b3a873a8a532)) = box22836_10_gram6_run0 := by decide +kernel

private theorem box22836_10_gram6_run : box22836_10_gram5_left.bind (run row22836Orientation.signs 17 0x732032b77394709497b3b25373b2324053a842a7a5b3a2b3b9a3b253b3a873a8a532) = box22836_10_gram6_run0 :=
  box22836_10_gram6_run0_eq

def box22836_10_gram6 : Tree 12 := .close 17 0x732032b77394709497b3b25373b2324053a842a7a5b3a2b3b9a3b253b3a873a8a532
private theorem box22836_10_gram6_checked : box22836_10_gram6.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box22836_10_gram6_run (by decide +kernel)

private def box22836_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8))).map Grid.toRows)
private def box22836_10_gram7_run0 : Option (Grid 12) := box22836_10_gram7_run0Rows.map Grid.ofRows
private theorem box22836_10_gram7_run0_eq : (box22836_10_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8)) = box22836_10_gram7_run0 := by decide +kernel

private theorem box22836_10_gram7_run : box22836_10_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8) = box22836_10_gram7_run0 :=
  box22836_10_gram7_run0_eq

private def box22836_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram7_run0 0 0 3 4 (107788284922445) false).map Grid.toRows)
private def box22836_10_gram7_left : Option (Grid 12) := box22836_10_gram7_leftRows.map Grid.ofRows
private theorem box22836_10_gram7_left_eq : splitChild? row22836Orientation.signs box22836_10_gram7_run0 0 0 3 4 (107788284922445) false = box22836_10_gram7_left := by decide +kernel

private def box22836_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram7_run0 0 0 3 4 (107788284922445) true).map Grid.toRows)
private def box22836_10_gram7_right : Option (Grid 12) := box22836_10_gram7_rightRows.map Grid.ofRows
private theorem box22836_10_gram7_right_eq : splitChild? row22836Orientation.signs box22836_10_gram7_run0 0 0 3 4 (107788284922445) true = box22836_10_gram7_right := by decide +kernel

private def box22836_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram7_left.bind (run row22836Orientation.signs 4 0x643063a464a36340))).map Grid.toRows)
private def box22836_10_gram8_run0 : Option (Grid 12) := box22836_10_gram8_run0Rows.map Grid.ofRows
private theorem box22836_10_gram8_run0_eq : (box22836_10_gram7_left.bind (run row22836Orientation.signs 4 0x643063a464a36340)) = box22836_10_gram8_run0 := by decide +kernel

private theorem box22836_10_gram8_run : box22836_10_gram7_left.bind (run row22836Orientation.signs 4 0x643063a464a36340) = box22836_10_gram8_run0 :=
  box22836_10_gram8_run0_eq

def box22836_10_gram8 : Tree 12 := .close 4 0x643063a464a36340
private theorem box22836_10_gram8_checked : box22836_10_gram8.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box22836_10_gram8_run (by decide +kernel)

private def box22836_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram7_right.bind (run row22836Orientation.signs 7 0x73a4739497646490904340316340))).map Grid.toRows)
private def box22836_10_gram9_run0 : Option (Grid 12) := box22836_10_gram9_run0Rows.map Grid.ofRows
private theorem box22836_10_gram9_run0_eq : (box22836_10_gram7_right.bind (run row22836Orientation.signs 7 0x73a4739497646490904340316340)) = box22836_10_gram9_run0 := by decide +kernel

private theorem box22836_10_gram9_run : box22836_10_gram7_right.bind (run row22836Orientation.signs 7 0x73a4739497646490904340316340) = box22836_10_gram9_run0 :=
  box22836_10_gram9_run0_eq

private def box22836_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram9_run0 0 0 3 10 (-44692479902687) false).map Grid.toRows)
private def box22836_10_gram9_left : Option (Grid 12) := box22836_10_gram9_leftRows.map Grid.ofRows
private theorem box22836_10_gram9_left_eq : splitChild? row22836Orientation.signs box22836_10_gram9_run0 0 0 3 10 (-44692479902687) false = box22836_10_gram9_left := by decide +kernel

private def box22836_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram9_run0 0 0 3 10 (-44692479902687) true).map Grid.toRows)
private def box22836_10_gram9_right : Option (Grid 12) := box22836_10_gram9_rightRows.map Grid.ofRows
private theorem box22836_10_gram9_right_eq : splitChild? row22836Orientation.signs box22836_10_gram9_run0 0 0 3 10 (-44692479902687) true = box22836_10_gram9_right := by decide +kernel

private def box22836_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram9_left.bind (run row22836Orientation.signs 4 0xb3a8b37573a47532))).map Grid.toRows)
private def box22836_10_gram10_run0 : Option (Grid 12) := box22836_10_gram10_run0Rows.map Grid.ofRows
private theorem box22836_10_gram10_run0_eq : (box22836_10_gram9_left.bind (run row22836Orientation.signs 4 0xb3a8b37573a47532)) = box22836_10_gram10_run0 := by decide +kernel

private theorem box22836_10_gram10_run : box22836_10_gram9_left.bind (run row22836Orientation.signs 4 0xb3a8b37573a47532) = box22836_10_gram10_run0 :=
  box22836_10_gram10_run0_eq

def box22836_10_gram10 : Tree 12 := .close 4 0xb3a8b37573a47532
private theorem box22836_10_gram10_checked : box22836_10_gram10.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box22836_10_gram10_run (by decide +kernel)

private def box22836_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram9_right.bind (run row22836Orientation.signs 4 0xa3b6b37563a4a643))).map Grid.toRows)
private def box22836_10_gram11_run0 : Option (Grid 12) := box22836_10_gram11_run0Rows.map Grid.ofRows
private theorem box22836_10_gram11_run0_eq : (box22836_10_gram9_right.bind (run row22836Orientation.signs 4 0xa3b6b37563a4a643)) = box22836_10_gram11_run0 := by decide +kernel

private theorem box22836_10_gram11_run : box22836_10_gram9_right.bind (run row22836Orientation.signs 4 0xa3b6b37563a4a643) = box22836_10_gram11_run0 :=
  box22836_10_gram11_run0_eq

def box22836_10_gram11 : Tree 12 := .close 4 0xa3b6b37563a4a643
private theorem box22836_10_gram11_checked : box22836_10_gram11.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box22836_10_gram11_run (by decide +kernel)

def box22836_10_gram9 : Tree 12 := .split 7 0x73a4739497646490904340316340 3 10 (-44692479902687) box22836_10_gram10 box22836_10_gram11
private theorem box22836_10_gram9_checked : box22836_10_gram9.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box22836_10_gram9_run box22836_10_gram9_left_eq box22836_10_gram9_right_eq box22836_10_gram10_checked box22836_10_gram11_checked

def box22836_10_gram7 : Tree 12 := .split 2 0x63a9b3a8 3 4 (107788284922445) box22836_10_gram8 box22836_10_gram9
private theorem box22836_10_gram7_checked : box22836_10_gram7.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box22836_10_gram7_run box22836_10_gram7_left_eq box22836_10_gram7_right_eq box22836_10_gram8_checked box22836_10_gram9_checked

def box22836_10_gram5 : Tree 12 := .split 3 0x76a464904031 3 10 (-60606597546664) box22836_10_gram6 box22836_10_gram7
private theorem box22836_10_gram5_checked : box22836_10_gram5.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box22836_10_gram5_run box22836_10_gram5_left_eq box22836_10_gram5_right_eq box22836_10_gram6_checked box22836_10_gram7_checked

def box22836_10_gram3 : Tree 12 := .split 0 0x0 3 4 (88989532615157) box22836_10_gram4 box22836_10_gram5
private theorem box22836_10_gram3_checked : box22836_10_gram3.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box22836_10_gram3_run box22836_10_gram3_left_eq box22836_10_gram3_right_eq box22836_10_gram4_checked box22836_10_gram5_checked

def box22836_10_gram1 : Tree 12 := .split 9 0x321021533210213032102153213032102153 3 10 (-92434832834618) box22836_10_gram2 box22836_10_gram3
private theorem box22836_10_gram1_checked : box22836_10_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box22836_10_gram1_run box22836_10_gram1_left_eq box22836_10_gram1_right_eq box22836_10_gram2_checked box22836_10_gram3_checked

private def box22836_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram0_right.bind (run row22836Orientation.signs 18 0x321021534231213032102153213032102153213032102153213032102153213032102153))).map Grid.toRows)
private def box22836_10_gram12_run0 : Option (Grid 12) := box22836_10_gram12_run0Rows.map Grid.ofRows
private theorem box22836_10_gram12_run0_eq : (box22836_10_gram0_right.bind (run row22836Orientation.signs 18 0x321021534231213032102153213032102153213032102153213032102153213032102153)) = box22836_10_gram12_run0 := by decide +kernel

private theorem box22836_10_gram12_run : box22836_10_gram0_right.bind (run row22836Orientation.signs 18 0x321021534231213032102153213032102153213032102153213032102153213032102153) = box22836_10_gram12_run0 :=
  box22836_10_gram12_run0_eq

private def box22836_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram12_run0 0 0 3 10 (-74904340852964) false).map Grid.toRows)
private def box22836_10_gram12_left : Option (Grid 12) := box22836_10_gram12_leftRows.map Grid.ofRows
private theorem box22836_10_gram12_left_eq : splitChild? row22836Orientation.signs box22836_10_gram12_run0 0 0 3 10 (-74904340852964) false = box22836_10_gram12_left := by decide +kernel

private def box22836_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram12_run0 0 0 3 10 (-74904340852964) true).map Grid.toRows)
private def box22836_10_gram12_right : Option (Grid 12) := box22836_10_gram12_rightRows.map Grid.ofRows
private theorem box22836_10_gram12_right_eq : splitChild? row22836Orientation.signs box22836_10_gram12_run0 0 0 3 10 (-74904340852964) true = box22836_10_gram12_right := by decide +kernel

private def box22836_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram12_left.bind (run row22836Orientation.signs 1 0xa043))).map Grid.toRows)
private def box22836_10_gram13_run0 : Option (Grid 12) := box22836_10_gram13_run0Rows.map Grid.ofRows
private theorem box22836_10_gram13_run0_eq : (box22836_10_gram12_left.bind (run row22836Orientation.signs 1 0xa043)) = box22836_10_gram13_run0 := by decide +kernel

private theorem box22836_10_gram13_run : box22836_10_gram12_left.bind (run row22836Orientation.signs 1 0xa043) = box22836_10_gram13_run0 :=
  box22836_10_gram13_run0_eq

def box22836_10_gram13 : Tree 12 := .close 1 0xa043
private theorem box22836_10_gram13_checked : box22836_10_gram13.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box22836_10_gram13_run (by decide +kernel)

private theorem box22836_10_gram14_run : box22836_10_gram12_right.bind (run row22836Orientation.signs 0 0x0) = box22836_10_gram12_right :=
  run_from_zero row22836Orientation.signs 0 box22836_10_gram12_right

private def box22836_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram12_right 0 0 3 4 (164184541844309) false).map Grid.toRows)
private def box22836_10_gram14_left : Option (Grid 12) := box22836_10_gram14_leftRows.map Grid.ofRows
private theorem box22836_10_gram14_left_eq : splitChild? row22836Orientation.signs box22836_10_gram12_right 0 0 3 4 (164184541844309) false = box22836_10_gram14_left := by decide +kernel

private def box22836_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram12_right 0 0 3 4 (164184541844309) true).map Grid.toRows)
private def box22836_10_gram14_right : Option (Grid 12) := box22836_10_gram14_rightRows.map Grid.ofRows
private theorem box22836_10_gram14_right_eq : splitChild? row22836Orientation.signs box22836_10_gram12_right 0 0 3 4 (164184541844309) true = box22836_10_gram14_right := by decide +kernel

private def box22836_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram14_left.bind (run row22836Orientation.signs 1 0x4231))).map Grid.toRows)
private def box22836_10_gram15_run0 : Option (Grid 12) := box22836_10_gram15_run0Rows.map Grid.ofRows
private theorem box22836_10_gram15_run0_eq : (box22836_10_gram14_left.bind (run row22836Orientation.signs 1 0x4231)) = box22836_10_gram15_run0 := by decide +kernel

private theorem box22836_10_gram15_run : box22836_10_gram14_left.bind (run row22836Orientation.signs 1 0x4231) = box22836_10_gram15_run0 :=
  box22836_10_gram15_run0_eq

private def box22836_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram15_run0 0 0 3 10 (-51841351555837) false).map Grid.toRows)
private def box22836_10_gram15_left : Option (Grid 12) := box22836_10_gram15_leftRows.map Grid.ofRows
private theorem box22836_10_gram15_left_eq : splitChild? row22836Orientation.signs box22836_10_gram15_run0 0 0 3 10 (-51841351555837) false = box22836_10_gram15_left := by decide +kernel

private def box22836_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram15_run0 0 0 3 10 (-51841351555837) true).map Grid.toRows)
private def box22836_10_gram15_right : Option (Grid 12) := box22836_10_gram15_rightRows.map Grid.ofRows
private theorem box22836_10_gram15_right_eq : splitChild? row22836Orientation.signs box22836_10_gram15_run0 0 0 3 10 (-51841351555837) true = box22836_10_gram15_right := by decide +kernel

private def box22836_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram15_left.bind (run row22836Orientation.signs 8 0xa74242a7a274a2b3b253b3a842a7a274))).map Grid.toRows)
private def box22836_10_gram16_run0 : Option (Grid 12) := box22836_10_gram16_run0Rows.map Grid.ofRows
private theorem box22836_10_gram16_run0_eq : (box22836_10_gram15_left.bind (run row22836Orientation.signs 8 0xa74242a7a274a2b3b253b3a842a7a274)) = box22836_10_gram16_run0 := by decide +kernel

private theorem box22836_10_gram16_run : box22836_10_gram15_left.bind (run row22836Orientation.signs 8 0xa74242a7a274a2b3b253b3a842a7a274) = box22836_10_gram16_run0 :=
  box22836_10_gram16_run0_eq

def box22836_10_gram16 : Tree 12 := .close 8 0xa74242a7a274a2b3b253b3a842a7a274
private theorem box22836_10_gram16_checked : box22836_10_gram16.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box22836_10_gram16_run (by decide +kernel)

private theorem box22836_10_gram17_run : box22836_10_gram15_right.bind (run row22836Orientation.signs 0 0x0) = box22836_10_gram15_right :=
  run_from_zero row22836Orientation.signs 0 box22836_10_gram15_right

private def box22836_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram15_right 0 0 3 4 (145385789537021) false).map Grid.toRows)
private def box22836_10_gram17_left : Option (Grid 12) := box22836_10_gram17_leftRows.map Grid.ofRows
private theorem box22836_10_gram17_left_eq : splitChild? row22836Orientation.signs box22836_10_gram15_right 0 0 3 4 (145385789537021) false = box22836_10_gram17_left := by decide +kernel

private def box22836_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram15_right 0 0 3 4 (145385789537021) true).map Grid.toRows)
private def box22836_10_gram17_right : Option (Grid 12) := box22836_10_gram17_rightRows.map Grid.ofRows
private theorem box22836_10_gram17_right_eq : splitChild? row22836Orientation.signs box22836_10_gram15_right 0 0 3 4 (145385789537021) true = box22836_10_gram17_right := by decide +kernel

private def box22836_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram17_left.bind (run row22836Orientation.signs 7 0x7394976476a46490914390434031))).map Grid.toRows)
private def box22836_10_gram18_run0 : Option (Grid 12) := box22836_10_gram18_run0Rows.map Grid.ofRows
private theorem box22836_10_gram18_run0_eq : (box22836_10_gram17_left.bind (run row22836Orientation.signs 7 0x7394976476a46490914390434031)) = box22836_10_gram18_run0 := by decide +kernel

private theorem box22836_10_gram18_run : box22836_10_gram17_left.bind (run row22836Orientation.signs 7 0x7394976476a46490914390434031) = box22836_10_gram18_run0 :=
  box22836_10_gram18_run0_eq

private def box22836_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram18_run0 0 0 3 10 (-40309856907274) false).map Grid.toRows)
private def box22836_10_gram18_left : Option (Grid 12) := box22836_10_gram18_leftRows.map Grid.ofRows
private theorem box22836_10_gram18_left_eq : splitChild? row22836Orientation.signs box22836_10_gram18_run0 0 0 3 10 (-40309856907274) false = box22836_10_gram18_left := by decide +kernel

private def box22836_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram18_run0 0 0 3 10 (-40309856907274) true).map Grid.toRows)
private def box22836_10_gram18_right : Option (Grid 12) := box22836_10_gram18_rightRows.map Grid.ofRows
private theorem box22836_10_gram18_right_eq : splitChild? row22836Orientation.signs box22836_10_gram18_run0 0 0 3 10 (-40309856907274) true = box22836_10_gram18_right := by decide +kernel

private def box22836_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram18_left.bind (run row22836Orientation.signs 13 0x43212130321042a732a721a7a2b3a273b253b3a873a4b2a3a193))).map Grid.toRows)
private def box22836_10_gram19_run0 : Option (Grid 12) := box22836_10_gram19_run0Rows.map Grid.ofRows
private theorem box22836_10_gram19_run0_eq : (box22836_10_gram18_left.bind (run row22836Orientation.signs 13 0x43212130321042a732a721a7a2b3a273b253b3a873a4b2a3a193)) = box22836_10_gram19_run0 := by decide +kernel

private theorem box22836_10_gram19_run : box22836_10_gram18_left.bind (run row22836Orientation.signs 13 0x43212130321042a732a721a7a2b3a273b253b3a873a4b2a3a193) = box22836_10_gram19_run0 :=
  box22836_10_gram19_run0_eq

def box22836_10_gram19 : Tree 12 := .close 13 0x43212130321042a732a721a7a2b3a273b253b3a873a4b2a3a193
private theorem box22836_10_gram19_checked : box22836_10_gram19.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box22836_10_gram19_run (by decide +kernel)

private def box22836_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram18_right.bind (run row22836Orientation.signs 32 0xb2a3a273b263a263736263527632b341b4a032a0b490b96063a9b096b17576a4a064a6b3b9a376a365a364a3b2a3b0a390a3a043b0527532a0515031321053bab37571a4a064a5b3a573a2732153a143a53275325371a041634063a9b3a873a4a193a943))).map Grid.toRows)
private def box22836_10_gram20_run0 : Option (Grid 12) := box22836_10_gram20_run0Rows.map Grid.ofRows
private theorem box22836_10_gram20_run0_eq : (box22836_10_gram18_right.bind (run row22836Orientation.signs 32 0xb2a3a273b263a263736263527632b341b4a032a0b490b96063a9b096b17576a4a064a6b3b9a376a365a364a3b2a3b0a390a3a043b0527532a0515031321053bab37571a4a064a5b3a573a2732153a143a53275325371a041634063a9b3a873a4a193a943)) = box22836_10_gram20_run0 := by decide +kernel

private def box22836_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram20_run0.bind (run row22836Orientation.signs 18 0xb2a3a273b263a263736263527632b341b4a032a0b490b96063a9b096b17576a4a064a6b3))).map Grid.toRows)
private def box22836_10_gram20_run32 : Option (Grid 12) := box22836_10_gram20_run32Rows.map Grid.ofRows
private theorem box22836_10_gram20_run32_eq : (box22836_10_gram20_run0.bind (run row22836Orientation.signs 18 0xb2a3a273b263a263736263527632b341b4a032a0b490b96063a9b096b17576a4a064a6b3)) = box22836_10_gram20_run32 := by decide +kernel

private theorem box22836_10_gram20_run : box22836_10_gram18_right.bind (run row22836Orientation.signs 50 0xb2a3a273b263a263736263527632b341b4a032a0b490b96063a9b096b17576a4a064a6b3b9a376a365a364a3b2a3b0a390a3a043b0527532a0515031321053bab37571a4a064a5b3a573a2732153a143a53275325371a041634063a9b3a873a4a193a943) = box22836_10_gram20_run32 :=
  run_from_eq row22836Orientation.signs 32 18 0xb2a3a273b263a263736263527632b341b4a032a0b490b96063a9b096b17576a4a064a6b3b9a376a365a364a3b2a3b0a390a3a043b0527532a0515031321053bab37571a4a064a5b3a573a2732153a143a53275325371a041634063a9b3a873a4a193a943 box22836_10_gram20_run0_eq (box22836_10_gram20_run32_eq)

def box22836_10_gram20 : Tree 12 := .close 50 0xb2a3a273b263a263736263527632b341b4a032a0b490b96063a9b096b17576a4a064a6b3b9a376a365a364a3b2a3b0a390a3a043b0527532a0515031321053bab37571a4a064a5b3a573a2732153a143a53275325371a041634063a9b3a873a4a193a943
private theorem box22836_10_gram20_checked : box22836_10_gram20.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box22836_10_gram20_run (by decide +kernel)

def box22836_10_gram18 : Tree 12 := .split 7 0x7394976476a46490914390434031 3 10 (-40309856907274) box22836_10_gram19 box22836_10_gram20
private theorem box22836_10_gram18_checked : box22836_10_gram18.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box22836_10_gram18_run box22836_10_gram18_left_eq box22836_10_gram18_right_eq box22836_10_gram19_checked box22836_10_gram20_checked

private def box22836_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram17_right.bind (run row22836Orientation.signs 17 0xa274732042a77094a274976442a776a4a274649042a773a4a274a043904342314031))).map Grid.toRows)
private def box22836_10_gram21_run0 : Option (Grid 12) := box22836_10_gram21_run0Rows.map Grid.ofRows
private theorem box22836_10_gram21_run0_eq : (box22836_10_gram17_right.bind (run row22836Orientation.signs 17 0xa274732042a77094a274976442a776a4a274649042a773a4a274a043904342314031)) = box22836_10_gram21_run0 := by decide +kernel

private theorem box22836_10_gram21_run : box22836_10_gram17_right.bind (run row22836Orientation.signs 17 0xa274732042a77094a274976442a776a4a274649042a773a4a274a043904342314031) = box22836_10_gram21_run0 :=
  box22836_10_gram21_run0_eq

private def box22836_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram21_run0 0 0 3 10 (-40309856907274) false).map Grid.toRows)
private def box22836_10_gram21_left : Option (Grid 12) := box22836_10_gram21_leftRows.map Grid.ofRows
private theorem box22836_10_gram21_left_eq : splitChild? row22836Orientation.signs box22836_10_gram21_run0 0 0 3 10 (-40309856907274) false = box22836_10_gram21_left := by decide +kernel

private def box22836_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram21_run0 0 0 3 10 (-40309856907274) true).map Grid.toRows)
private def box22836_10_gram21_right : Option (Grid 12) := box22836_10_gram21_rightRows.map Grid.ofRows
private theorem box22836_10_gram21_right_eq : splitChild? row22836Orientation.signs box22836_10_gram21_run0 0 0 3 10 (-40309856907274) true = box22836_10_gram21_right := by decide +kernel

private def box22836_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram21_left.bind (run row22836Orientation.signs 12 0xa574a5b375325431732053bab3a873a4709497a3a573a532))).map Grid.toRows)
private def box22836_10_gram22_run0 : Option (Grid 12) := box22836_10_gram22_run0Rows.map Grid.ofRows
private theorem box22836_10_gram22_run0_eq : (box22836_10_gram21_left.bind (run row22836Orientation.signs 12 0xa574a5b375325431732053bab3a873a4709497a3a573a532)) = box22836_10_gram22_run0 := by decide +kernel

private theorem box22836_10_gram22_run : box22836_10_gram21_left.bind (run row22836Orientation.signs 12 0xa574a5b375325431732053bab3a873a4709497a3a573a532) = box22836_10_gram22_run0 :=
  box22836_10_gram22_run0_eq

def box22836_10_gram22 : Tree 12 := .close 12 0xa574a5b375325431732053bab3a873a4709497a3a573a532
private theorem box22836_10_gram22_checked : box22836_10_gram22.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box22836_10_gram22_run (by decide +kernel)

private def box22836_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram21_right.bind (run row22836Orientation.signs 13 0x97a37320709497a37320709497a3732063a9b3a873a4709497a3))).map Grid.toRows)
private def box22836_10_gram23_run0 : Option (Grid 12) := box22836_10_gram23_run0Rows.map Grid.ofRows
private theorem box22836_10_gram23_run0_eq : (box22836_10_gram21_right.bind (run row22836Orientation.signs 13 0x97a37320709497a37320709497a3732063a9b3a873a4709497a3)) = box22836_10_gram23_run0 := by decide +kernel

private theorem box22836_10_gram23_run : box22836_10_gram21_right.bind (run row22836Orientation.signs 13 0x97a37320709497a37320709497a3732063a9b3a873a4709497a3) = box22836_10_gram23_run0 :=
  box22836_10_gram23_run0_eq

private def box22836_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram23_run0 0 0 3 4 (154785165690665) false).map Grid.toRows)
private def box22836_10_gram23_left : Option (Grid 12) := box22836_10_gram23_leftRows.map Grid.ofRows
private theorem box22836_10_gram23_left_eq : splitChild? row22836Orientation.signs box22836_10_gram23_run0 0 0 3 4 (154785165690665) false = box22836_10_gram23_left := by decide +kernel

private def box22836_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_10_gram23_run0 0 0 3 4 (154785165690665) true).map Grid.toRows)
private def box22836_10_gram23_right : Option (Grid 12) := box22836_10_gram23_rightRows.map Grid.ofRows
private theorem box22836_10_gram23_right_eq : splitChild? row22836Orientation.signs box22836_10_gram23_run0 0 0 3 4 (154785165690665) true = box22836_10_gram23_right := by decide +kernel

private def box22836_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram23_left.bind (run row22836Orientation.signs 32 0x43212130321042a721b6b17571a4b7a3b2a36193a273b1737532a13263403240a140a230213053b742a7b375a064b7a3a27375324231649032402130732042a773a4a0947094914390434031))).map Grid.toRows)
private def box22836_10_gram24_run0 : Option (Grid 12) := box22836_10_gram24_run0Rows.map Grid.ofRows
private theorem box22836_10_gram24_run0_eq : (box22836_10_gram23_left.bind (run row22836Orientation.signs 32 0x43212130321042a721b6b17571a4b7a3b2a36193a273b1737532a13263403240a140a230213053b742a7b375a064b7a3a27375324231649032402130732042a773a4a0947094914390434031)) = box22836_10_gram24_run0 := by decide +kernel

private def box22836_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram24_run0.bind (run row22836Orientation.signs 6 0x43212130321042a721b6b175))).map Grid.toRows)
private def box22836_10_gram24_run32 : Option (Grid 12) := box22836_10_gram24_run32Rows.map Grid.ofRows
private theorem box22836_10_gram24_run32_eq : (box22836_10_gram24_run0.bind (run row22836Orientation.signs 6 0x43212130321042a721b6b175)) = box22836_10_gram24_run32 := by decide +kernel

private theorem box22836_10_gram24_run : box22836_10_gram23_left.bind (run row22836Orientation.signs 38 0x43212130321042a721b6b17571a4b7a3b2a36193a273b1737532a13263403240a140a230213053b742a7b375a064b7a3a27375324231649032402130732042a773a4a0947094914390434031) = box22836_10_gram24_run32 :=
  run_from_eq row22836Orientation.signs 32 6 0x43212130321042a721b6b17571a4b7a3b2a36193a273b1737532a13263403240a140a230213053b742a7b375a064b7a3a27375324231649032402130732042a773a4a0947094914390434031 box22836_10_gram24_run0_eq (box22836_10_gram24_run32_eq)

def box22836_10_gram24 : Tree 12 := .close 38 0x43212130321042a721b6b17571a4b7a3b2a36193a273b1737532a13263403240a140a230213053b742a7b375a064b7a3a27375324231649032402130732042a773a4a0947094914390434031
private theorem box22836_10_gram24_checked : box22836_10_gram24.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box22836_10_gram24_run (by decide +kernel)

private def box22836_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram23_right.bind (run row22836Orientation.signs 32 0x7042703232414231403143212130321042a721b661b5b17571a4b7a3b2a36573a273a173753261903240a230732073a471a4a194709442a36193a273a1439143a043904342314031))).map Grid.toRows)
private def box22836_10_gram25_run0 : Option (Grid 12) := box22836_10_gram25_run0Rows.map Grid.ofRows
private theorem box22836_10_gram25_run0_eq : (box22836_10_gram23_right.bind (run row22836Orientation.signs 32 0x7042703232414231403143212130321042a721b661b5b17571a4b7a3b2a36573a273a173753261903240a230732073a471a4a194709442a36193a273a1439143a043904342314031)) = box22836_10_gram25_run0 := by decide +kernel

private def box22836_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram25_run0.bind (run row22836Orientation.signs 4 0x7042703232414231))).map Grid.toRows)
private def box22836_10_gram25_run32 : Option (Grid 12) := box22836_10_gram25_run32Rows.map Grid.ofRows
private theorem box22836_10_gram25_run32_eq : (box22836_10_gram25_run0.bind (run row22836Orientation.signs 4 0x7042703232414231)) = box22836_10_gram25_run32 := by decide +kernel

private theorem box22836_10_gram25_run : box22836_10_gram23_right.bind (run row22836Orientation.signs 36 0x7042703232414231403143212130321042a721b661b5b17571a4b7a3b2a36573a273a173753261903240a230732073a471a4a194709442a36193a273a1439143a043904342314031) = box22836_10_gram25_run32 :=
  run_from_eq row22836Orientation.signs 32 4 0x7042703232414231403143212130321042a721b661b5b17571a4b7a3b2a36573a273a173753261903240a230732073a471a4a194709442a36193a273a1439143a043904342314031 box22836_10_gram25_run0_eq (box22836_10_gram25_run32_eq)

def box22836_10_gram25 : Tree 12 := .close 36 0x7042703232414231403143212130321042a721b661b5b17571a4b7a3b2a36573a273a173753261903240a230732073a471a4a194709442a36193a273a1439143a043904342314031
private theorem box22836_10_gram25_checked : box22836_10_gram25.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box22836_10_gram25_run (by decide +kernel)

def box22836_10_gram23 : Tree 12 := .split 13 0x97a37320709497a37320709497a3732063a9b3a873a4709497a3 3 4 (154785165690665) box22836_10_gram24 box22836_10_gram25
private theorem box22836_10_gram23_checked : box22836_10_gram23.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box22836_10_gram23_run box22836_10_gram23_left_eq box22836_10_gram23_right_eq box22836_10_gram24_checked box22836_10_gram25_checked

def box22836_10_gram21 : Tree 12 := .split 17 0xa274732042a77094a274976442a776a4a274649042a773a4a274a043904342314031 3 10 (-40309856907274) box22836_10_gram22 box22836_10_gram23
private theorem box22836_10_gram21_checked : box22836_10_gram21.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box22836_10_gram21_run box22836_10_gram21_left_eq box22836_10_gram21_right_eq box22836_10_gram22_checked box22836_10_gram23_checked

def box22836_10_gram17 : Tree 12 := .split 0 0x0 3 4 (145385789537021) box22836_10_gram18 box22836_10_gram21
private theorem box22836_10_gram17_checked : box22836_10_gram17.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box22836_10_gram17_run box22836_10_gram17_left_eq box22836_10_gram17_right_eq box22836_10_gram18_checked box22836_10_gram21_checked

def box22836_10_gram15 : Tree 12 := .split 1 0x4231 3 10 (-51841351555837) box22836_10_gram16 box22836_10_gram17
private theorem box22836_10_gram15_checked : box22836_10_gram15.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box22836_10_gram15_run box22836_10_gram15_left_eq box22836_10_gram15_right_eq box22836_10_gram16_checked box22836_10_gram17_checked

private def box22836_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram14_right.bind (run row22836Orientation.signs 32 0x43212130321042a72184a274a2434381843142318240823081302130321042a7a274a2438043423140312130321042a72185a274a273438184318230813042a773a4a24380434031))).map Grid.toRows)
private def box22836_10_gram26_run0 : Option (Grid 12) := box22836_10_gram26_run0Rows.map Grid.ofRows
private theorem box22836_10_gram26_run0_eq : (box22836_10_gram14_right.bind (run row22836Orientation.signs 32 0x43212130321042a72184a274a2434381843142318240823081302130321042a7a274a2438043423140312130321042a72185a274a273438184318230813042a773a4a24380434031)) = box22836_10_gram26_run0 := by decide +kernel

private def box22836_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_10_gram26_run0.bind (run row22836Orientation.signs 4 0x43212130321042a7))).map Grid.toRows)
private def box22836_10_gram26_run32 : Option (Grid 12) := box22836_10_gram26_run32Rows.map Grid.ofRows
private theorem box22836_10_gram26_run32_eq : (box22836_10_gram26_run0.bind (run row22836Orientation.signs 4 0x43212130321042a7)) = box22836_10_gram26_run32 := by decide +kernel

private theorem box22836_10_gram26_run : box22836_10_gram14_right.bind (run row22836Orientation.signs 36 0x43212130321042a72184a274a2434381843142318240823081302130321042a7a274a2438043423140312130321042a72185a274a273438184318230813042a773a4a24380434031) = box22836_10_gram26_run32 :=
  run_from_eq row22836Orientation.signs 32 4 0x43212130321042a72184a274a2434381843142318240823081302130321042a7a274a2438043423140312130321042a72185a274a273438184318230813042a773a4a24380434031 box22836_10_gram26_run0_eq (box22836_10_gram26_run32_eq)

def box22836_10_gram26 : Tree 12 := .close 36 0x43212130321042a72184a274a2434381843142318240823081302130321042a7a274a2438043423140312130321042a72185a274a273438184318230813042a773a4a24380434031
private theorem box22836_10_gram26_checked : box22836_10_gram26.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box22836_10_gram26_run (by decide +kernel)

def box22836_10_gram14 : Tree 12 := .split 0 0x0 3 4 (164184541844309) box22836_10_gram15 box22836_10_gram26
private theorem box22836_10_gram14_checked : box22836_10_gram14.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box22836_10_gram14_run box22836_10_gram14_left_eq box22836_10_gram14_right_eq box22836_10_gram15_checked box22836_10_gram26_checked

def box22836_10_gram12 : Tree 12 := .split 18 0x321021534231213032102153213032102153213032102153213032102153213032102153 3 10 (-74904340852964) box22836_10_gram13 box22836_10_gram14
private theorem box22836_10_gram12_checked : box22836_10_gram12.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box22836_10_gram12_run box22836_10_gram12_left_eq box22836_10_gram12_right_eq box22836_10_gram13_checked box22836_10_gram14_checked

def box22836_10_gram0 : Tree 12 := .split 14 0xa3b8b3a88051502121303210a3b82153548143817351439021303210 3 4 (126587037229733) box22836_10_gram1 box22836_10_gram12
private theorem box22836_10_gram0_checked : box22836_10_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_10_start = true :=
  Tree.checkToFrom_split_eq box22836_10_gram0_run box22836_10_gram0_left_eq box22836_10_gram0_right_eq box22836_10_gram1_checked box22836_10_gram12_checked

def box22836_10 : CoherenceTree 12 := .box box22836_10_gram0

theorem box22836_10_checked : box22836_10.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22836_10_gram0)
    box22836_10_start_eq box22836_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
