module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box22836_7_start : Option (Grid 12) := box22836_7_startRows.map Grid.ofRows
private theorem box22836_7_start_eq : (some (angleStart row22836Pattern row22836Cuts (207851678114774, 208221114021707))) = box22836_7_start := by decide +kernel

private def box22836_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_start.bind (run row22836Orientation.signs 12 0x21533210a3b8b3a82153a062548143817351325121303210))).map Grid.toRows)
private def box22836_7_gram0_run0 : Option (Grid 12) := box22836_7_gram0_run0Rows.map Grid.ofRows
private theorem box22836_7_gram0_run0_eq : (box22836_7_start.bind (run row22836Orientation.signs 12 0x21533210a3b8b3a82153a062548143817351325121303210)) = box22836_7_gram0_run0 := by decide +kernel

private theorem box22836_7_gram0_run : box22836_7_start.bind (run row22836Orientation.signs 12 0x21533210a3b8b3a82153a062548143817351325121303210) = box22836_7_gram0_run0 :=
  box22836_7_gram0_run0_eq

private def box22836_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram0_run0 0 0 3 4 (130789966081306) false).map Grid.toRows)
private def box22836_7_gram0_left : Option (Grid 12) := box22836_7_gram0_leftRows.map Grid.ofRows
private theorem box22836_7_gram0_left_eq : splitChild? row22836Orientation.signs box22836_7_gram0_run0 0 0 3 4 (130789966081306) false = box22836_7_gram0_left := by decide +kernel

private def box22836_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram0_run0 0 0 3 4 (130789966081306) true).map Grid.toRows)
private def box22836_7_gram0_right : Option (Grid 12) := box22836_7_gram0_rightRows.map Grid.ofRows
private theorem box22836_7_gram0_right_eq : splitChild? row22836Orientation.signs box22836_7_gram0_run0 0 0 3 4 (130789966081306) true = box22836_7_gram0_right := by decide +kernel

private def box22836_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram0_left.bind (run row22836Orientation.signs 9 0x213032102153213032102153534121303210))).map Grid.toRows)
private def box22836_7_gram1_run0 : Option (Grid 12) := box22836_7_gram1_run0Rows.map Grid.ofRows
private theorem box22836_7_gram1_run0_eq : (box22836_7_gram0_left.bind (run row22836Orientation.signs 9 0x213032102153213032102153534121303210)) = box22836_7_gram1_run0 := by decide +kernel

private theorem box22836_7_gram1_run : box22836_7_gram0_left.bind (run row22836Orientation.signs 9 0x213032102153213032102153534121303210) = box22836_7_gram1_run0 :=
  box22836_7_gram1_run0_eq

private def box22836_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram1_run0 0 0 3 10 (-89969324970445) false).map Grid.toRows)
private def box22836_7_gram1_left : Option (Grid 12) := box22836_7_gram1_leftRows.map Grid.ofRows
private theorem box22836_7_gram1_left_eq : splitChild? row22836Orientation.signs box22836_7_gram1_run0 0 0 3 10 (-89969324970445) false = box22836_7_gram1_left := by decide +kernel

private def box22836_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram1_run0 0 0 3 10 (-89969324970445) true).map Grid.toRows)
private def box22836_7_gram1_right : Option (Grid 12) := box22836_7_gram1_rightRows.map Grid.ofRows
private theorem box22836_7_gram1_right_eq : splitChild? row22836Orientation.signs box22836_7_gram1_run0 0 0 3 10 (-89969324970445) true = box22836_7_gram1_right := by decide +kernel

private def box22836_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram1_left.bind (run row22836Orientation.signs 6 0x53baa3b8b3a8a583a5323210))).map Grid.toRows)
private def box22836_7_gram2_run0 : Option (Grid 12) := box22836_7_gram2_run0Rows.map Grid.ofRows
private theorem box22836_7_gram2_run0_eq : (box22836_7_gram1_left.bind (run row22836Orientation.signs 6 0x53baa3b8b3a8a583a5323210)) = box22836_7_gram2_run0 := by decide +kernel

private theorem box22836_7_gram2_run : box22836_7_gram1_left.bind (run row22836Orientation.signs 6 0x53baa3b8b3a8a583a5323210) = box22836_7_gram2_run0 :=
  box22836_7_gram2_run0_eq

def box22836_7_gram2 : Tree 12 := .close 6 0x53baa3b8b3a8a583a5323210
private theorem box22836_7_gram2_checked : box22836_7_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box22836_7_gram2_run (by decide +kernel)

private theorem box22836_7_gram3_run : box22836_7_gram1_right.bind (run row22836Orientation.signs 0 0x0) = box22836_7_gram1_right :=
  run_from_zero row22836Orientation.signs 0 box22836_7_gram1_right

private def box22836_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram1_right 0 0 3 4 (94289384430787) false).map Grid.toRows)
private def box22836_7_gram3_left : Option (Grid 12) := box22836_7_gram3_leftRows.map Grid.ofRows
private theorem box22836_7_gram3_left_eq : splitChild? row22836Orientation.signs box22836_7_gram1_right 0 0 3 4 (94289384430787) false = box22836_7_gram3_left := by decide +kernel

private def box22836_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram1_right 0 0 3 4 (94289384430787) true).map Grid.toRows)
private def box22836_7_gram3_right : Option (Grid 12) := box22836_7_gram3_rightRows.map Grid.ofRows
private theorem box22836_7_gram3_right_eq : splitChild? row22836Orientation.signs box22836_7_gram1_right 0 0 3 4 (94289384430787) true = box22836_7_gram3_right := by decide +kernel

private def box22836_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram3_left.bind (run row22836Orientation.signs 4 0x5483845385435431))).map Grid.toRows)
private def box22836_7_gram4_run0 : Option (Grid 12) := box22836_7_gram4_run0Rows.map Grid.ofRows
private theorem box22836_7_gram4_run0_eq : (box22836_7_gram3_left.bind (run row22836Orientation.signs 4 0x5483845385435431)) = box22836_7_gram4_run0 := by decide +kernel

private theorem box22836_7_gram4_run : box22836_7_gram3_left.bind (run row22836Orientation.signs 4 0x5483845385435431) = box22836_7_gram4_run0 :=
  box22836_7_gram4_run0_eq

def box22836_7_gram4 : Tree 12 := .close 4 0x5483845385435431
private theorem box22836_7_gram4_checked : box22836_7_gram4.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box22836_7_gram4_run (by decide +kernel)

private def box22836_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram3_right.bind (run row22836Orientation.signs 5 0x7394976476a464904031))).map Grid.toRows)
private def box22836_7_gram5_run0 : Option (Grid 12) := box22836_7_gram5_run0Rows.map Grid.ofRows
private theorem box22836_7_gram5_run0_eq : (box22836_7_gram3_right.bind (run row22836Orientation.signs 5 0x7394976476a464904031)) = box22836_7_gram5_run0 := by decide +kernel

private theorem box22836_7_gram5_run : box22836_7_gram3_right.bind (run row22836Orientation.signs 5 0x7394976476a464904031) = box22836_7_gram5_run0 :=
  box22836_7_gram5_run0_eq

private def box22836_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram5_run0 0 0 3 10 (-57732647687772) false).map Grid.toRows)
private def box22836_7_gram5_left : Option (Grid 12) := box22836_7_gram5_leftRows.map Grid.ofRows
private theorem box22836_7_gram5_left_eq : splitChild? row22836Orientation.signs box22836_7_gram5_run0 0 0 3 10 (-57732647687772) false = box22836_7_gram5_left := by decide +kernel

private def box22836_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram5_run0 0 0 3 10 (-57732647687772) true).map Grid.toRows)
private def box22836_7_gram5_right : Option (Grid 12) := box22836_7_gram5_rightRows.map Grid.ofRows
private theorem box22836_7_gram5_right_eq : splitChild? row22836Orientation.signs box22836_7_gram5_run0 0 0 3 10 (-57732647687772) true = box22836_7_gram5_right := by decide +kernel

private def box22836_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram5_left.bind (run row22836Orientation.signs 10 0x312032b721b7b18787a5b175a5b3b753b253b3a8))).map Grid.toRows)
private def box22836_7_gram6_run0 : Option (Grid 12) := box22836_7_gram6_run0Rows.map Grid.ofRows
private theorem box22836_7_gram6_run0_eq : (box22836_7_gram5_left.bind (run row22836Orientation.signs 10 0x312032b721b7b18787a5b175a5b3b753b253b3a8)) = box22836_7_gram6_run0 := by decide +kernel

private theorem box22836_7_gram6_run : box22836_7_gram5_left.bind (run row22836Orientation.signs 10 0x312032b721b7b18787a5b175a5b3b753b253b3a8) = box22836_7_gram6_run0 :=
  box22836_7_gram6_run0_eq

def box22836_7_gram6 : Tree 12 := .close 10 0x312032b721b7b18787a5b175a5b3b753b253b3a8
private theorem box22836_7_gram6_checked : box22836_7_gram6.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box22836_7_gram6_run (by decide +kernel)

private def box22836_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram5_right.bind (run row22836Orientation.signs 3 0xa06463a9b3a8))).map Grid.toRows)
private def box22836_7_gram7_run0 : Option (Grid 12) := box22836_7_gram7_run0Rows.map Grid.ofRows
private theorem box22836_7_gram7_run0_eq : (box22836_7_gram5_right.bind (run row22836Orientation.signs 3 0xa06463a9b3a8)) = box22836_7_gram7_run0 := by decide +kernel

private theorem box22836_7_gram7_run : box22836_7_gram5_right.bind (run row22836Orientation.signs 3 0xa06463a9b3a8) = box22836_7_gram7_run0 :=
  box22836_7_gram7_run0_eq

private def box22836_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram7_run0 0 0 3 4 (112539675256046) false).map Grid.toRows)
private def box22836_7_gram7_left : Option (Grid 12) := box22836_7_gram7_leftRows.map Grid.ofRows
private theorem box22836_7_gram7_left_eq : splitChild? row22836Orientation.signs box22836_7_gram7_run0 0 0 3 4 (112539675256046) false = box22836_7_gram7_left := by decide +kernel

private def box22836_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram7_run0 0 0 3 4 (112539675256046) true).map Grid.toRows)
private def box22836_7_gram7_right : Option (Grid 12) := box22836_7_gram7_rightRows.map Grid.ofRows
private theorem box22836_7_gram7_right_eq : splitChild? row22836Orientation.signs box22836_7_gram7_run0 0 0 3 4 (112539675256046) true = box22836_7_gram7_right := by decide +kernel

private def box22836_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram7_left.bind (run row22836Orientation.signs 4 0xa083a04380434031))).map Grid.toRows)
private def box22836_7_gram8_run0 : Option (Grid 12) := box22836_7_gram8_run0Rows.map Grid.ofRows
private theorem box22836_7_gram8_run0_eq : (box22836_7_gram7_left.bind (run row22836Orientation.signs 4 0xa083a04380434031)) = box22836_7_gram8_run0 := by decide +kernel

private theorem box22836_7_gram8_run : box22836_7_gram7_left.bind (run row22836Orientation.signs 4 0xa083a04380434031) = box22836_7_gram8_run0 :=
  box22836_7_gram8_run0_eq

def box22836_7_gram8 : Tree 12 := .close 4 0xa083a04380434031
private theorem box22836_7_gram8_checked : box22836_7_gram8.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box22836_7_gram8_run (by decide +kernel)

private def box22836_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram7_right.bind (run row22836Orientation.signs 20 0x63a4a6b363406430a3b8b37563a4736464a3a643604375326490634076a473a464a3904340316340))).map Grid.toRows)
private def box22836_7_gram9_run0 : Option (Grid 12) := box22836_7_gram9_run0Rows.map Grid.ofRows
private theorem box22836_7_gram9_run0_eq : (box22836_7_gram7_right.bind (run row22836Orientation.signs 20 0x63a4a6b363406430a3b8b37563a4736464a3a643604375326490634076a473a464a3904340316340)) = box22836_7_gram9_run0 := by decide +kernel

private theorem box22836_7_gram9_run : box22836_7_gram7_right.bind (run row22836Orientation.signs 20 0x63a4a6b363406430a3b8b37563a4736464a3a643604375326490634076a473a464a3904340316340) = box22836_7_gram9_run0 :=
  box22836_7_gram9_run0_eq

def box22836_7_gram9 : Tree 12 := .close 20 0x63a4a6b363406430a3b8b37563a4736464a3a643604375326490634076a473a464a3904340316340
private theorem box22836_7_gram9_checked : box22836_7_gram9.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box22836_7_gram9_run (by decide +kernel)

def box22836_7_gram7 : Tree 12 := .split 3 0xa06463a9b3a8 3 4 (112539675256046) box22836_7_gram8 box22836_7_gram9
private theorem box22836_7_gram7_checked : box22836_7_gram7.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box22836_7_gram7_run box22836_7_gram7_left_eq box22836_7_gram7_right_eq box22836_7_gram8_checked box22836_7_gram9_checked

def box22836_7_gram5 : Tree 12 := .split 5 0x7394976476a464904031 3 10 (-57732647687772) box22836_7_gram6 box22836_7_gram7
private theorem box22836_7_gram5_checked : box22836_7_gram5.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box22836_7_gram5_run box22836_7_gram5_left_eq box22836_7_gram5_right_eq box22836_7_gram6_checked box22836_7_gram7_checked

def box22836_7_gram3 : Tree 12 := .split 0 0x0 3 4 (94289384430787) box22836_7_gram4 box22836_7_gram5
private theorem box22836_7_gram3_checked : box22836_7_gram3.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box22836_7_gram3_run box22836_7_gram3_left_eq box22836_7_gram3_right_eq box22836_7_gram4_checked box22836_7_gram5_checked

def box22836_7_gram1 : Tree 12 := .split 9 0x213032102153213032102153534121303210 3 10 (-89969324970445) box22836_7_gram2 box22836_7_gram3
private theorem box22836_7_gram1_checked : box22836_7_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box22836_7_gram1_run box22836_7_gram1_left_eq box22836_7_gram1_right_eq box22836_7_gram2_checked box22836_7_gram3_checked

private def box22836_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram0_right.bind (run row22836Orientation.signs 24 0x2130321042a7a274215342312130321042a7a27421534231213032102153213032102153213032102153a34121303210))).map Grid.toRows)
private def box22836_7_gram10_run0 : Option (Grid 12) := box22836_7_gram10_run0Rows.map Grid.ofRows
private theorem box22836_7_gram10_run0_eq : (box22836_7_gram0_right.bind (run row22836Orientation.signs 24 0x2130321042a7a274215342312130321042a7a27421534231213032102153213032102153213032102153a34121303210)) = box22836_7_gram10_run0 := by decide +kernel

private theorem box22836_7_gram10_run : box22836_7_gram0_right.bind (run row22836Orientation.signs 24 0x2130321042a7a274215342312130321042a7a27421534231213032102153213032102153213032102153a34121303210) = box22836_7_gram10_run0 :=
  box22836_7_gram10_run0_eq

private def box22836_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram10_run0 0 0 3 10 (-70593964265906) false).map Grid.toRows)
private def box22836_7_gram10_left : Option (Grid 12) := box22836_7_gram10_leftRows.map Grid.ofRows
private theorem box22836_7_gram10_left_eq : splitChild? row22836Orientation.signs box22836_7_gram10_run0 0 0 3 10 (-70593964265906) false = box22836_7_gram10_left := by decide +kernel

private def box22836_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram10_run0 0 0 3 10 (-70593964265906) true).map Grid.toRows)
private def box22836_7_gram10_right : Option (Grid 12) := box22836_7_gram10_rightRows.map Grid.ofRows
private theorem box22836_7_gram10_right_eq : splitChild? row22836Orientation.signs box22836_7_gram10_run0 0 0 3 10 (-70593964265906) true = box22836_7_gram10_right := by decide +kernel

private def box22836_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram10_left.bind (run row22836Orientation.signs 9 0xa274a2b3b253423143baa3b8b3a842a7a243))).map Grid.toRows)
private def box22836_7_gram11_run0 : Option (Grid 12) := box22836_7_gram11_run0Rows.map Grid.ofRows
private theorem box22836_7_gram11_run0_eq : (box22836_7_gram10_left.bind (run row22836Orientation.signs 9 0xa274a2b3b253423143baa3b8b3a842a7a243)) = box22836_7_gram11_run0 := by decide +kernel

private theorem box22836_7_gram11_run : box22836_7_gram10_left.bind (run row22836Orientation.signs 9 0xa274a2b3b253423143baa3b8b3a842a7a243) = box22836_7_gram11_run0 :=
  box22836_7_gram11_run0_eq

def box22836_7_gram11 : Tree 12 := .close 9 0xa274a2b3b253423143baa3b8b3a842a7a243
private theorem box22836_7_gram11_checked : box22836_7_gram11.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box22836_7_gram11_run (by decide +kernel)

private def box22836_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram10_right.bind (run row22836Orientation.signs 6 0xa27442a7a27463a942a7a274))).map Grid.toRows)
private def box22836_7_gram12_run0 : Option (Grid 12) := box22836_7_gram12_run0Rows.map Grid.ofRows
private theorem box22836_7_gram12_run0_eq : (box22836_7_gram10_right.bind (run row22836Orientation.signs 6 0xa27442a7a27463a942a7a274)) = box22836_7_gram12_run0 := by decide +kernel

private theorem box22836_7_gram12_run : box22836_7_gram10_right.bind (run row22836Orientation.signs 6 0xa27442a7a27463a942a7a274) = box22836_7_gram12_run0 :=
  box22836_7_gram12_run0_eq

private def box22836_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram12_run0 0 0 3 4 (167699521371748) false).map Grid.toRows)
private def box22836_7_gram12_left : Option (Grid 12) := box22836_7_gram12_leftRows.map Grid.ofRows
private theorem box22836_7_gram12_left_eq : splitChild? row22836Orientation.signs box22836_7_gram12_run0 0 0 3 4 (167699521371748) false = box22836_7_gram12_left := by decide +kernel

private def box22836_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram12_run0 0 0 3 4 (167699521371748) true).map Grid.toRows)
private def box22836_7_gram12_right : Option (Grid 12) := box22836_7_gram12_rightRows.map Grid.ofRows
private theorem box22836_7_gram12_right_eq : splitChild? row22836Orientation.signs box22836_7_gram12_run0 0 0 3 4 (167699521371748) true = box22836_7_gram12_right := by decide +kernel

private def box22836_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram12_left.bind (run row22836Orientation.signs 8 0xa27442a7a274976476a4649042314031))).map Grid.toRows)
private def box22836_7_gram13_run0 : Option (Grid 12) := box22836_7_gram13_run0Rows.map Grid.ofRows
private theorem box22836_7_gram13_run0_eq : (box22836_7_gram12_left.bind (run row22836Orientation.signs 8 0xa27442a7a274976476a4649042314031)) = box22836_7_gram13_run0 := by decide +kernel

private theorem box22836_7_gram13_run : box22836_7_gram12_left.bind (run row22836Orientation.signs 8 0xa27442a7a274976476a4649042314031) = box22836_7_gram13_run0 :=
  box22836_7_gram13_run0_eq

private def box22836_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram13_run0 0 0 3 10 (-48044967335502) false).map Grid.toRows)
private def box22836_7_gram13_left : Option (Grid 12) := box22836_7_gram13_leftRows.map Grid.ofRows
private theorem box22836_7_gram13_left_eq : splitChild? row22836Orientation.signs box22836_7_gram13_run0 0 0 3 10 (-48044967335502) false = box22836_7_gram13_left := by decide +kernel

private def box22836_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram13_run0 0 0 3 10 (-48044967335502) true).map Grid.toRows)
private def box22836_7_gram13_right : Option (Grid 12) := box22836_7_gram13_rightRows.map Grid.ofRows
private theorem box22836_7_gram13_right_eq : splitChild? row22836Orientation.signs box22836_7_gram13_run0 0 0 3 10 (-48044967335502) true = box22836_7_gram13_right := by decide +kernel

private def box22836_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram13_left.bind (run row22836Orientation.signs 5 0xb2a3b25353bab3a8a532))).map Grid.toRows)
private def box22836_7_gram14_run0 : Option (Grid 12) := box22836_7_gram14_run0Rows.map Grid.ofRows
private theorem box22836_7_gram14_run0_eq : (box22836_7_gram13_left.bind (run row22836Orientation.signs 5 0xb2a3b25353bab3a8a532)) = box22836_7_gram14_run0 := by decide +kernel

private theorem box22836_7_gram14_run : box22836_7_gram13_left.bind (run row22836Orientation.signs 5 0xb2a3b25353bab3a8a532) = box22836_7_gram14_run0 :=
  box22836_7_gram14_run0_eq

def box22836_7_gram14 : Tree 12 := .close 5 0xb2a3b25353bab3a8a532
private theorem box22836_7_gram14_checked : box22836_7_gram14.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box22836_7_gram14_run (by decide +kernel)

private def box22836_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram13_right.bind (run row22836Orientation.signs 8 0x42a7a274615263a9b3a842a765a3a532))).map Grid.toRows)
private def box22836_7_gram15_run0 : Option (Grid 12) := box22836_7_gram15_run0Rows.map Grid.ofRows
private theorem box22836_7_gram15_run0_eq : (box22836_7_gram13_right.bind (run row22836Orientation.signs 8 0x42a7a274615263a9b3a842a765a3a532)) = box22836_7_gram15_run0 := by decide +kernel

private theorem box22836_7_gram15_run : box22836_7_gram13_right.bind (run row22836Orientation.signs 8 0x42a7a274615263a9b3a842a765a3a532) = box22836_7_gram15_run0 :=
  box22836_7_gram15_run0_eq

private def box22836_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram15_run0 0 0 3 4 (149244743726527) false).map Grid.toRows)
private def box22836_7_gram15_left : Option (Grid 12) := box22836_7_gram15_leftRows.map Grid.ofRows
private theorem box22836_7_gram15_left_eq : splitChild? row22836Orientation.signs box22836_7_gram15_run0 0 0 3 4 (149244743726527) false = box22836_7_gram15_left := by decide +kernel

private def box22836_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_7_gram15_run0 0 0 3 4 (149244743726527) true).map Grid.toRows)
private def box22836_7_gram15_right : Option (Grid 12) := box22836_7_gram15_rightRows.map Grid.ofRows
private theorem box22836_7_gram15_right_eq : splitChild? row22836Orientation.signs box22836_7_gram15_run0 0 0 3 4 (149244743726527) true = box22836_7_gram15_right := by decide +kernel

private def box22836_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram15_left.bind (run row22836Orientation.signs 32 0x21b6b2a6b17561757194a674a274b2a36193a27397627362635276427532649092403240a230732042a7b375709497647364a064a273607275326340a23076a473a47394709497647364a06464906340914390434031))).map Grid.toRows)
private def box22836_7_gram16_run0 : Option (Grid 12) := box22836_7_gram16_run0Rows.map Grid.ofRows
private theorem box22836_7_gram16_run0_eq : (box22836_7_gram15_left.bind (run row22836Orientation.signs 32 0x21b6b2a6b17561757194a674a274b2a36193a27397627362635276427532649092403240a230732042a7b375709497647364a064a273607275326340a23076a473a47394709497647364a06464906340914390434031)) = box22836_7_gram16_run0 := by decide +kernel

private def box22836_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram16_run0.bind (run row22836Orientation.signs 11 0x21b6b2a6b17561757194a674a274b2a36193a2739762))).map Grid.toRows)
private def box22836_7_gram16_run32 : Option (Grid 12) := box22836_7_gram16_run32Rows.map Grid.ofRows
private theorem box22836_7_gram16_run32_eq : (box22836_7_gram16_run0.bind (run row22836Orientation.signs 11 0x21b6b2a6b17561757194a674a274b2a36193a2739762)) = box22836_7_gram16_run32 := by decide +kernel

private theorem box22836_7_gram16_run : box22836_7_gram15_left.bind (run row22836Orientation.signs 43 0x21b6b2a6b17561757194a674a274b2a36193a27397627362635276427532649092403240a230732042a7b375709497647364a064a273607275326340a23076a473a47394709497647364a06464906340914390434031) = box22836_7_gram16_run32 :=
  run_from_eq row22836Orientation.signs 32 11 0x21b6b2a6b17561757194a674a274b2a36193a27397627362635276427532649092403240a230732042a7b375709497647364a064a273607275326340a23076a473a47394709497647364a06464906340914390434031 box22836_7_gram16_run0_eq (box22836_7_gram16_run32_eq)

def box22836_7_gram16 : Tree 12 := .close 43 0x21b6b2a6b17561757194a674a274b2a36193a27397627362635276427532649092403240a230732042a7b375709497647364a064a273607275326340a23076a473a47394709497647364a06464906340914390434031
private theorem box22836_7_gram16_checked : box22836_7_gram16.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box22836_7_gram16_run (by decide +kernel)

private def box22836_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram15_right.bind (run row22836Orientation.signs 32 0xa1969176617576a471a4a1946194a974a6749764a16464729762756276426532423192403240213042a7617576a4a274a264619365737642423164903240914042a773a47394a2749143904342314031))).map Grid.toRows)
private def box22836_7_gram17_run0 : Option (Grid 12) := box22836_7_gram17_run0Rows.map Grid.ofRows
private theorem box22836_7_gram17_run0_eq : (box22836_7_gram15_right.bind (run row22836Orientation.signs 32 0xa1969176617576a471a4a1946194a974a6749764a16464729762756276426532423192403240213042a7617576a4a274a264619365737642423164903240914042a773a47394a2749143904342314031)) = box22836_7_gram17_run0 := by decide +kernel

private def box22836_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram17_run0.bind (run row22836Orientation.signs 8 0xa1969176617576a471a4a1946194a974))).map Grid.toRows)
private def box22836_7_gram17_run32 : Option (Grid 12) := box22836_7_gram17_run32Rows.map Grid.ofRows
private theorem box22836_7_gram17_run32_eq : (box22836_7_gram17_run0.bind (run row22836Orientation.signs 8 0xa1969176617576a471a4a1946194a974)) = box22836_7_gram17_run32 := by decide +kernel

private theorem box22836_7_gram17_run : box22836_7_gram15_right.bind (run row22836Orientation.signs 40 0xa1969176617576a471a4a1946194a974a6749764a16464729762756276426532423192403240213042a7617576a4a274a264619365737642423164903240914042a773a47394a2749143904342314031) = box22836_7_gram17_run32 :=
  run_from_eq row22836Orientation.signs 32 8 0xa1969176617576a471a4a1946194a974a6749764a16464729762756276426532423192403240213042a7617576a4a274a264619365737642423164903240914042a773a47394a2749143904342314031 box22836_7_gram17_run0_eq (box22836_7_gram17_run32_eq)

def box22836_7_gram17 : Tree 12 := .close 40 0xa1969176617576a471a4a1946194a974a6749764a16464729762756276426532423192403240213042a7617576a4a274a264619365737642423164903240914042a773a47394a2749143904342314031
private theorem box22836_7_gram17_checked : box22836_7_gram17.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box22836_7_gram17_run (by decide +kernel)

def box22836_7_gram15 : Tree 12 := .split 8 0x42a7a274615263a9b3a842a765a3a532 3 4 (149244743726527) box22836_7_gram16 box22836_7_gram17
private theorem box22836_7_gram15_checked : box22836_7_gram15.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box22836_7_gram15_run box22836_7_gram15_left_eq box22836_7_gram15_right_eq box22836_7_gram16_checked box22836_7_gram17_checked

def box22836_7_gram13 : Tree 12 := .split 8 0xa27442a7a274976476a4649042314031 3 10 (-48044967335502) box22836_7_gram14 box22836_7_gram15
private theorem box22836_7_gram13_checked : box22836_7_gram13.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box22836_7_gram13_run box22836_7_gram13_left_eq box22836_7_gram13_right_eq box22836_7_gram14_checked box22836_7_gram15_checked

private def box22836_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram12_right.bind (run row22836Orientation.signs 32 0x403232414231403143212130321042a72184a2744381843182408230813042a7a274a24380434231403142a7a274a27343818431813042a773a4a394a24380434031))).map Grid.toRows)
private def box22836_7_gram18_run0 : Option (Grid 12) := box22836_7_gram18_run0Rows.map Grid.ofRows
private theorem box22836_7_gram18_run0_eq : (box22836_7_gram12_right.bind (run row22836Orientation.signs 32 0x403232414231403143212130321042a72184a2744381843182408230813042a7a274a24380434231403142a7a274a27343818431813042a773a4a394a24380434031)) = box22836_7_gram18_run0 := by decide +kernel

private def box22836_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_7_gram18_run0.bind (run row22836Orientation.signs 1 0x4032))).map Grid.toRows)
private def box22836_7_gram18_run32 : Option (Grid 12) := box22836_7_gram18_run32Rows.map Grid.ofRows
private theorem box22836_7_gram18_run32_eq : (box22836_7_gram18_run0.bind (run row22836Orientation.signs 1 0x4032)) = box22836_7_gram18_run32 := by decide +kernel

private theorem box22836_7_gram18_run : box22836_7_gram12_right.bind (run row22836Orientation.signs 33 0x403232414231403143212130321042a72184a2744381843182408230813042a7a274a24380434231403142a7a274a27343818431813042a773a4a394a24380434031) = box22836_7_gram18_run32 :=
  run_from_eq row22836Orientation.signs 32 1 0x403232414231403143212130321042a72184a2744381843182408230813042a7a274a24380434231403142a7a274a27343818431813042a773a4a394a24380434031 box22836_7_gram18_run0_eq (box22836_7_gram18_run32_eq)

def box22836_7_gram18 : Tree 12 := .close 33 0x403232414231403143212130321042a72184a2744381843182408230813042a7a274a24380434231403142a7a274a27343818431813042a773a4a394a24380434031
private theorem box22836_7_gram18_checked : box22836_7_gram18.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box22836_7_gram18_run (by decide +kernel)

def box22836_7_gram12 : Tree 12 := .split 6 0xa27442a7a27463a942a7a274 3 4 (167699521371748) box22836_7_gram13 box22836_7_gram18
private theorem box22836_7_gram12_checked : box22836_7_gram12.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box22836_7_gram12_run box22836_7_gram12_left_eq box22836_7_gram12_right_eq box22836_7_gram13_checked box22836_7_gram18_checked

def box22836_7_gram10 : Tree 12 := .split 24 0x2130321042a7a274215342312130321042a7a27421534231213032102153213032102153213032102153a34121303210 3 10 (-70593964265906) box22836_7_gram11 box22836_7_gram12
private theorem box22836_7_gram10_checked : box22836_7_gram10.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box22836_7_gram10_run box22836_7_gram10_left_eq box22836_7_gram10_right_eq box22836_7_gram11_checked box22836_7_gram12_checked

def box22836_7_gram0 : Tree 12 := .split 12 0x21533210a3b8b3a82153a062548143817351325121303210 3 4 (130789966081306) box22836_7_gram1 box22836_7_gram10
private theorem box22836_7_gram0_checked : box22836_7_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_7_start = true :=
  Tree.checkToFrom_split_eq box22836_7_gram0_run box22836_7_gram0_left_eq box22836_7_gram0_right_eq box22836_7_gram1_checked box22836_7_gram10_checked

def box22836_7 : CoherenceTree 12 := .box box22836_7_gram0

theorem box22836_7_checked : box22836_7.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22836_7_gram0)
    box22836_7_start_eq box22836_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
