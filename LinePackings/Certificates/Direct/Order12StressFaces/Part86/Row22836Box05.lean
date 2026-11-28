module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box22836_5_start : Option (Grid 12) := box22836_5_startRows.map Grid.ofRows
private theorem box22836_5_start_eq : (some (angleStart row22836Pattern row22836Cuts (207112806300908, 207482242207841))) = box22836_5_start := by decide +kernel

private def box22836_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_start.bind (run row22836Orientation.signs 12 0x21303210a3b8b3a821533210215321303210215354817351))).map Grid.toRows)
private def box22836_5_gram0_run0 : Option (Grid 12) := box22836_5_gram0_run0Rows.map Grid.ofRows
private theorem box22836_5_gram0_run0_eq : (box22836_5_start.bind (run row22836Orientation.signs 12 0x21303210a3b8b3a821533210215321303210215354817351)) = box22836_5_gram0_run0 := by decide +kernel

private theorem box22836_5_gram0_run : box22836_5_start.bind (run row22836Orientation.signs 12 0x21303210a3b8b3a821533210215321303210215354817351) = box22836_5_gram0_run0 :=
  box22836_5_gram0_run0_eq

private def box22836_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram0_run0 0 0 3 4 (133557038315692) false).map Grid.toRows)
private def box22836_5_gram0_left : Option (Grid 12) := box22836_5_gram0_leftRows.map Grid.ofRows
private theorem box22836_5_gram0_left_eq : splitChild? row22836Orientation.signs box22836_5_gram0_run0 0 0 3 4 (133557038315692) false = box22836_5_gram0_left := by decide +kernel

private def box22836_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram0_run0 0 0 3 4 (133557038315692) true).map Grid.toRows)
private def box22836_5_gram0_right : Option (Grid 12) := box22836_5_gram0_rightRows.map Grid.ofRows
private theorem box22836_5_gram0_right_eq : splitChild? row22836Orientation.signs box22836_5_gram0_run0 0 0 3 4 (133557038315692) true = box22836_5_gram0_right := by decide +kernel

private def box22836_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram0_left.bind (run row22836Orientation.signs 9 0x215321303210215321303210215321303210))).map Grid.toRows)
private def box22836_5_gram1_run0 : Option (Grid 12) := box22836_5_gram1_run0Rows.map Grid.ofRows
private theorem box22836_5_gram1_run0_eq : (box22836_5_gram0_left.bind (run row22836Orientation.signs 9 0x215321303210215321303210215321303210)) = box22836_5_gram1_run0 := by decide +kernel

private theorem box22836_5_gram1_run : box22836_5_gram0_left.bind (run row22836Orientation.signs 9 0x215321303210215321303210215321303210) = box22836_5_gram1_run0 :=
  box22836_5_gram1_run0_eq

private def box22836_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram1_run0 0 0 3 10 (-88332935587362) false).map Grid.toRows)
private def box22836_5_gram1_left : Option (Grid 12) := box22836_5_gram1_leftRows.map Grid.ofRows
private theorem box22836_5_gram1_left_eq : splitChild? row22836Orientation.signs box22836_5_gram1_run0 0 0 3 10 (-88332935587362) false = box22836_5_gram1_left := by decide +kernel

private def box22836_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram1_run0 0 0 3 10 (-88332935587362) true).map Grid.toRows)
private def box22836_5_gram1_right : Option (Grid 12) := box22836_5_gram1_rightRows.map Grid.ofRows
private theorem box22836_5_gram1_right_eq : splitChild? row22836Orientation.signs box22836_5_gram1_run0 0 0 3 10 (-88332935587362) true = box22836_5_gram1_right := by decide +kernel

private def box22836_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532))).map Grid.toRows)
private def box22836_5_gram2_run0 : Option (Grid 12) := box22836_5_gram2_run0Rows.map Grid.ofRows
private theorem box22836_5_gram2_run0_eq : (box22836_5_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532)) = box22836_5_gram2_run0 := by decide +kernel

private theorem box22836_5_gram2_run : box22836_5_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532) = box22836_5_gram2_run0 :=
  box22836_5_gram2_run0_eq

def box22836_5_gram2 : Tree 12 := .close 5 0x53baa3b8b3a8a583a532
private theorem box22836_5_gram2_checked : box22836_5_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box22836_5_gram2_run (by decide +kernel)

private def box22836_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram1_right.bind (run row22836Orientation.signs 1 0x3210))).map Grid.toRows)
private def box22836_5_gram3_run0 : Option (Grid 12) := box22836_5_gram3_run0Rows.map Grid.ofRows
private theorem box22836_5_gram3_run0_eq : (box22836_5_gram1_right.bind (run row22836Orientation.signs 1 0x3210)) = box22836_5_gram3_run0 := by decide +kernel

private theorem box22836_5_gram3_run : box22836_5_gram1_right.bind (run row22836Orientation.signs 1 0x3210) = box22836_5_gram3_run0 :=
  box22836_5_gram3_run0_eq

private def box22836_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram3_run0 0 0 3 4 (99348702641807) false).map Grid.toRows)
private def box22836_5_gram3_left : Option (Grid 12) := box22836_5_gram3_leftRows.map Grid.ofRows
private theorem box22836_5_gram3_left_eq : splitChild? row22836Orientation.signs box22836_5_gram3_run0 0 0 3 4 (99348702641807) false = box22836_5_gram3_left := by decide +kernel

private def box22836_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram3_run0 0 0 3 4 (99348702641807) true).map Grid.toRows)
private def box22836_5_gram3_right : Option (Grid 12) := box22836_5_gram3_rightRows.map Grid.ofRows
private theorem box22836_5_gram3_right_eq : splitChild? row22836Orientation.signs box22836_5_gram3_run0 0 0 3 4 (99348702641807) true = box22836_5_gram3_right := by decide +kernel

private def box22836_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram3_left.bind (run row22836Orientation.signs 4 0x5483845385435431))).map Grid.toRows)
private def box22836_5_gram4_run0 : Option (Grid 12) := box22836_5_gram4_run0Rows.map Grid.ofRows
private theorem box22836_5_gram4_run0_eq : (box22836_5_gram3_left.bind (run row22836Orientation.signs 4 0x5483845385435431)) = box22836_5_gram4_run0 := by decide +kernel

private theorem box22836_5_gram4_run : box22836_5_gram3_left.bind (run row22836Orientation.signs 4 0x5483845385435431) = box22836_5_gram4_run0 :=
  box22836_5_gram4_run0_eq

def box22836_5_gram4 : Tree 12 := .close 4 0x5483845385435431
private theorem box22836_5_gram4_checked : box22836_5_gram4.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box22836_5_gram4_run (by decide +kernel)

private def box22836_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram3_right.bind (run row22836Orientation.signs 6 0x73949764634076a464904031))).map Grid.toRows)
private def box22836_5_gram5_run0 : Option (Grid 12) := box22836_5_gram5_run0Rows.map Grid.ofRows
private theorem box22836_5_gram5_run0_eq : (box22836_5_gram3_right.bind (run row22836Orientation.signs 6 0x73949764634076a464904031)) = box22836_5_gram5_run0 := by decide +kernel

private theorem box22836_5_gram5_run : box22836_5_gram3_right.bind (run row22836Orientation.signs 6 0x73949764634076a464904031) = box22836_5_gram5_run0 :=
  box22836_5_gram5_run0_eq

private def box22836_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram5_run0 0 0 3 10 (-55825171224638) false).map Grid.toRows)
private def box22836_5_gram5_left : Option (Grid 12) := box22836_5_gram5_leftRows.map Grid.ofRows
private theorem box22836_5_gram5_left_eq : splitChild? row22836Orientation.signs box22836_5_gram5_run0 0 0 3 10 (-55825171224638) false = box22836_5_gram5_left := by decide +kernel

private def box22836_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram5_run0 0 0 3 10 (-55825171224638) true).map Grid.toRows)
private def box22836_5_gram5_right : Option (Grid 12) := box22836_5_gram5_rightRows.map Grid.ofRows
private theorem box22836_5_gram5_right_eq : splitChild? row22836Orientation.signs box22836_5_gram5_run0 0 0 3 10 (-55825171224638) true = box22836_5_gram5_right := by decide +kernel

private def box22836_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram5_left.bind (run row22836Orientation.signs 6 0x62b5b27575b3b753b253b3a8))).map Grid.toRows)
private def box22836_5_gram6_run0 : Option (Grid 12) := box22836_5_gram6_run0Rows.map Grid.ofRows
private theorem box22836_5_gram6_run0_eq : (box22836_5_gram5_left.bind (run row22836Orientation.signs 6 0x62b5b27575b3b753b253b3a8)) = box22836_5_gram6_run0 := by decide +kernel

private theorem box22836_5_gram6_run : box22836_5_gram5_left.bind (run row22836Orientation.signs 6 0x62b5b27575b3b753b253b3a8) = box22836_5_gram6_run0 :=
  box22836_5_gram6_run0_eq

def box22836_5_gram6 : Tree 12 := .close 6 0x62b5b27575b3b753b253b3a8
private theorem box22836_5_gram6_checked : box22836_5_gram6.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box22836_5_gram6_run (by decide +kernel)

private def box22836_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram5_right.bind (run row22836Orientation.signs 26 0x312032b6b37573a463a464a3b2a3a2732153a64375326490a3b853b7b29673b5b375b9a392a3a2736043753263a9b3a8b37573a4))).map Grid.toRows)
private def box22836_5_gram7_run0 : Option (Grid 12) := box22836_5_gram7_run0Rows.map Grid.ofRows
private theorem box22836_5_gram7_run0_eq : (box22836_5_gram5_right.bind (run row22836Orientation.signs 26 0x312032b6b37573a463a464a3b2a3a2732153a64375326490a3b853b7b29673b5b375b9a392a3a2736043753263a9b3a8b37573a4)) = box22836_5_gram7_run0 := by decide +kernel

private theorem box22836_5_gram7_run : box22836_5_gram5_right.bind (run row22836Orientation.signs 26 0x312032b6b37573a463a464a3b2a3a2732153a64375326490a3b853b7b29673b5b375b9a392a3a2736043753263a9b3a8b37573a4) = box22836_5_gram7_run0 :=
  box22836_5_gram7_run0_eq

def box22836_5_gram7 : Tree 12 := .close 26 0x312032b6b37573a463a464a3b2a3a2732153a64375326490a3b853b7b29673b5b375b9a392a3a2736043753263a9b3a8b37573a4
private theorem box22836_5_gram7_checked : box22836_5_gram7.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box22836_5_gram7_run (by decide +kernel)

def box22836_5_gram5 : Tree 12 := .split 6 0x73949764634076a464904031 3 10 (-55825171224638) box22836_5_gram6 box22836_5_gram7
private theorem box22836_5_gram5_checked : box22836_5_gram5.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box22836_5_gram5_run box22836_5_gram5_left_eq box22836_5_gram5_right_eq box22836_5_gram6_checked box22836_5_gram7_checked

def box22836_5_gram3 : Tree 12 := .split 1 0x3210 3 4 (99348702641807) box22836_5_gram4 box22836_5_gram5
private theorem box22836_5_gram3_checked : box22836_5_gram3.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box22836_5_gram3_run box22836_5_gram3_left_eq box22836_5_gram3_right_eq box22836_5_gram4_checked box22836_5_gram5_checked

def box22836_5_gram1 : Tree 12 := .split 9 0x215321303210215321303210215321303210 3 10 (-88332935587362) box22836_5_gram2 box22836_5_gram3
private theorem box22836_5_gram1_checked : box22836_5_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box22836_5_gram1_run box22836_5_gram1_left_eq box22836_5_gram1_right_eq box22836_5_gram2_checked box22836_5_gram3_checked

private def box22836_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram0_right.bind (run row22836Orientation.signs 19 0x423121303210215321303210215321303210215321303210215321303210a394215321303210))).map Grid.toRows)
private def box22836_5_gram8_run0 : Option (Grid 12) := box22836_5_gram8_run0Rows.map Grid.ofRows
private theorem box22836_5_gram8_run0_eq : (box22836_5_gram0_right.bind (run row22836Orientation.signs 19 0x423121303210215321303210215321303210215321303210215321303210a394215321303210)) = box22836_5_gram8_run0 := by decide +kernel

private theorem box22836_5_gram8_run : box22836_5_gram0_right.bind (run row22836Orientation.signs 19 0x423121303210215321303210215321303210215321303210215321303210a394215321303210) = box22836_5_gram8_run0 :=
  box22836_5_gram8_run0_eq

private def box22836_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram8_run0 0 0 3 10 (-67765922942380) false).map Grid.toRows)
private def box22836_5_gram8_left : Option (Grid 12) := box22836_5_gram8_leftRows.map Grid.ofRows
private theorem box22836_5_gram8_left_eq : splitChild? row22836Orientation.signs box22836_5_gram8_run0 0 0 3 10 (-67765922942380) false = box22836_5_gram8_left := by decide +kernel

private def box22836_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram8_run0 0 0 3 10 (-67765922942380) true).map Grid.toRows)
private def box22836_5_gram8_right : Option (Grid 12) := box22836_5_gram8_rightRows.map Grid.ofRows
private theorem box22836_5_gram8_right_eq : splitChild? row22836Orientation.signs box22836_5_gram8_run0 0 0 3 10 (-67765922942380) true = box22836_5_gram8_right := by decide +kernel

private def box22836_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram8_left.bind (run row22836Orientation.signs 8 0xa274a2b3b253423143bab3a842a7a243))).map Grid.toRows)
private def box22836_5_gram9_run0 : Option (Grid 12) := box22836_5_gram9_run0Rows.map Grid.ofRows
private theorem box22836_5_gram9_run0_eq : (box22836_5_gram8_left.bind (run row22836Orientation.signs 8 0xa274a2b3b253423143bab3a842a7a243)) = box22836_5_gram9_run0 := by decide +kernel

private theorem box22836_5_gram9_run : box22836_5_gram8_left.bind (run row22836Orientation.signs 8 0xa274a2b3b253423143bab3a842a7a243) = box22836_5_gram9_run0 :=
  box22836_5_gram9_run0_eq

def box22836_5_gram9 : Tree 12 := .close 8 0xa274a2b3b253423143bab3a842a7a243
private theorem box22836_5_gram9_checked : box22836_5_gram9.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box22836_5_gram9_run (by decide +kernel)

private def box22836_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram8_right.bind (run row22836Orientation.signs 3 0x65a3a53263a9))).map Grid.toRows)
private def box22836_5_gram10_run0 : Option (Grid 12) := box22836_5_gram10_run0Rows.map Grid.ofRows
private theorem box22836_5_gram10_run0_eq : (box22836_5_gram8_right.bind (run row22836Orientation.signs 3 0x65a3a53263a9)) = box22836_5_gram10_run0 := by decide +kernel

private theorem box22836_5_gram10_run : box22836_5_gram8_right.bind (run row22836Orientation.signs 3 0x65a3a53263a9) = box22836_5_gram10_run0 :=
  box22836_5_gram10_run0_eq

private def box22836_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram10_run0 0 0 3 4 (169992173098842) false).map Grid.toRows)
private def box22836_5_gram10_left : Option (Grid 12) := box22836_5_gram10_leftRows.map Grid.ofRows
private theorem box22836_5_gram10_left_eq : splitChild? row22836Orientation.signs box22836_5_gram10_run0 0 0 3 4 (169992173098842) false = box22836_5_gram10_left := by decide +kernel

private def box22836_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram10_run0 0 0 3 4 (169992173098842) true).map Grid.toRows)
private def box22836_5_gram10_right : Option (Grid 12) := box22836_5_gram10_rightRows.map Grid.ofRows
private theorem box22836_5_gram10_right_eq : splitChild? row22836Orientation.signs box22836_5_gram10_run0 0 0 3 4 (169992173098842) true = box22836_5_gram10_right := by decide +kernel

private def box22836_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram10_left.bind (run row22836Orientation.signs 17 0x42a7a27442a7a2749764635242a776a4a274654363526490914042a7a27442314031))).map Grid.toRows)
private def box22836_5_gram11_run0 : Option (Grid 12) := box22836_5_gram11_run0Rows.map Grid.ofRows
private theorem box22836_5_gram11_run0_eq : (box22836_5_gram10_left.bind (run row22836Orientation.signs 17 0x42a7a27442a7a2749764635242a776a4a274654363526490914042a7a27442314031)) = box22836_5_gram11_run0 := by decide +kernel

private theorem box22836_5_gram11_run : box22836_5_gram10_left.bind (run row22836Orientation.signs 17 0x42a7a27442a7a2749764635242a776a4a274654363526490914042a7a27442314031) = box22836_5_gram11_run0 :=
  box22836_5_gram11_run0_eq

private def box22836_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram11_run0 0 0 3 10 (-45541664902147) false).map Grid.toRows)
private def box22836_5_gram11_left : Option (Grid 12) := box22836_5_gram11_leftRows.map Grid.ofRows
private theorem box22836_5_gram11_left_eq : splitChild? row22836Orientation.signs box22836_5_gram11_run0 0 0 3 10 (-45541664902147) false = box22836_5_gram11_left := by decide +kernel

private def box22836_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram11_run0 0 0 3 10 (-45541664902147) true).map Grid.toRows)
private def box22836_5_gram11_right : Option (Grid 12) := box22836_5_gram11_rightRows.map Grid.ofRows
private theorem box22836_5_gram11_right_eq : splitChild? row22836Orientation.signs box22836_5_gram11_run0 0 0 3 10 (-45541664902147) true = box22836_5_gram11_right := by decide +kernel

private def box22836_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram11_left.bind (run row22836Orientation.signs 3 0x53bab3a8a532))).map Grid.toRows)
private def box22836_5_gram12_run0 : Option (Grid 12) := box22836_5_gram12_run0Rows.map Grid.ofRows
private theorem box22836_5_gram12_run0_eq : (box22836_5_gram11_left.bind (run row22836Orientation.signs 3 0x53bab3a8a532)) = box22836_5_gram12_run0 := by decide +kernel

private theorem box22836_5_gram12_run : box22836_5_gram11_left.bind (run row22836Orientation.signs 3 0x53bab3a8a532) = box22836_5_gram12_run0 :=
  box22836_5_gram12_run0_eq

def box22836_5_gram12 : Tree 12 := .close 3 0x53bab3a8a532
private theorem box22836_5_gram12_checked : box22836_5_gram12.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box22836_5_gram12_run (by decide +kernel)

private def box22836_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram11_right.bind (run row22836Orientation.signs 6 0x42a7a27463a9b3a842a7a274))).map Grid.toRows)
private def box22836_5_gram13_run0 : Option (Grid 12) := box22836_5_gram13_run0Rows.map Grid.ofRows
private theorem box22836_5_gram13_run0_eq : (box22836_5_gram11_right.bind (run row22836Orientation.signs 6 0x42a7a27463a9b3a842a7a274)) = box22836_5_gram13_run0 := by decide +kernel

private theorem box22836_5_gram13_run : box22836_5_gram11_right.bind (run row22836Orientation.signs 6 0x42a7a27463a9b3a842a7a274) = box22836_5_gram13_run0 :=
  box22836_5_gram13_run0_eq

private def box22836_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram13_run0 0 0 3 4 (151774605707267) false).map Grid.toRows)
private def box22836_5_gram13_left : Option (Grid 12) := box22836_5_gram13_leftRows.map Grid.ofRows
private theorem box22836_5_gram13_left_eq : splitChild? row22836Orientation.signs box22836_5_gram13_run0 0 0 3 4 (151774605707267) false = box22836_5_gram13_left := by decide +kernel

private def box22836_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_5_gram13_run0 0 0 3 4 (151774605707267) true).map Grid.toRows)
private def box22836_5_gram13_right : Option (Grid 12) := box22836_5_gram13_rightRows.map Grid.ofRows
private theorem box22836_5_gram13_right_eq : splitChild? row22836Orientation.signs box22836_5_gram13_run0 0 0 3 4 (151774605707267) true = box22836_5_gram13_right := by decide +kernel

private def box22836_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram13_left.bind (run row22836Orientation.signs 17 0x63baa3b6b375a674736475626352764265326490324073a473946543904360434031))).map Grid.toRows)
private def box22836_5_gram14_run0 : Option (Grid 12) := box22836_5_gram14_run0Rows.map Grid.ofRows
private theorem box22836_5_gram14_run0_eq : (box22836_5_gram13_left.bind (run row22836Orientation.signs 17 0x63baa3b6b375a674736475626352764265326490324073a473946543904360434031)) = box22836_5_gram14_run0 := by decide +kernel

private theorem box22836_5_gram14_run : box22836_5_gram13_left.bind (run row22836Orientation.signs 17 0x63baa3b6b375a674736475626352764265326490324073a473946543904360434031) = box22836_5_gram14_run0 :=
  box22836_5_gram14_run0_eq

def box22836_5_gram14 : Tree 12 := .close 17 0x63baa3b6b375a674736475626352764265326490324073a473946543904360434031
private theorem box22836_5_gram14_checked : box22836_5_gram14.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box22836_5_gram14_run (by decide +kernel)

private def box22836_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram13_right.bind (run row22836Orientation.signs 21 0xa67464727642423164902160324042a732a676a4a674a274a26464936193914390436472764242314031))).map Grid.toRows)
private def box22836_5_gram15_run0 : Option (Grid 12) := box22836_5_gram15_run0Rows.map Grid.ofRows
private theorem box22836_5_gram15_run0_eq : (box22836_5_gram13_right.bind (run row22836Orientation.signs 21 0xa67464727642423164902160324042a732a676a4a674a274a26464936193914390436472764242314031)) = box22836_5_gram15_run0 := by decide +kernel

private theorem box22836_5_gram15_run : box22836_5_gram13_right.bind (run row22836Orientation.signs 21 0xa67464727642423164902160324042a732a676a4a674a274a26464936193914390436472764242314031) = box22836_5_gram15_run0 :=
  box22836_5_gram15_run0_eq

def box22836_5_gram15 : Tree 12 := .close 21 0xa67464727642423164902160324042a732a676a4a674a274a26464936193914390436472764242314031
private theorem box22836_5_gram15_checked : box22836_5_gram15.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box22836_5_gram15_run (by decide +kernel)

def box22836_5_gram13 : Tree 12 := .split 6 0x42a7a27463a9b3a842a7a274 3 4 (151774605707267) box22836_5_gram14 box22836_5_gram15
private theorem box22836_5_gram13_checked : box22836_5_gram13.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box22836_5_gram13_run box22836_5_gram13_left_eq box22836_5_gram13_right_eq box22836_5_gram14_checked box22836_5_gram15_checked

def box22836_5_gram11 : Tree 12 := .split 17 0x42a7a27442a7a2749764635242a776a4a274654363526490914042a7a27442314031 3 10 (-45541664902147) box22836_5_gram12 box22836_5_gram13
private theorem box22836_5_gram11_checked : box22836_5_gram11.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box22836_5_gram11_run box22836_5_gram11_left_eq box22836_5_gram11_right_eq box22836_5_gram12_checked box22836_5_gram13_checked

private def box22836_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_5_gram10_right.bind (run row22836Orientation.signs 29 0x43212130321042a72184a274438184318240a2308230813042a7a274a243a04380434231403142a7a27443818431a230813042a7a394a0438043))).map Grid.toRows)
private def box22836_5_gram16_run0 : Option (Grid 12) := box22836_5_gram16_run0Rows.map Grid.ofRows
private theorem box22836_5_gram16_run0_eq : (box22836_5_gram10_right.bind (run row22836Orientation.signs 29 0x43212130321042a72184a274438184318240a2308230813042a7a274a243a04380434231403142a7a27443818431a230813042a7a394a0438043)) = box22836_5_gram16_run0 := by decide +kernel

private theorem box22836_5_gram16_run : box22836_5_gram10_right.bind (run row22836Orientation.signs 29 0x43212130321042a72184a274438184318240a2308230813042a7a274a243a04380434231403142a7a27443818431a230813042a7a394a0438043) = box22836_5_gram16_run0 :=
  box22836_5_gram16_run0_eq

def box22836_5_gram16 : Tree 12 := .close 29 0x43212130321042a72184a274438184318240a2308230813042a7a274a243a04380434231403142a7a27443818431a230813042a7a394a0438043
private theorem box22836_5_gram16_checked : box22836_5_gram16.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box22836_5_gram16_run (by decide +kernel)

def box22836_5_gram10 : Tree 12 := .split 3 0x65a3a53263a9 3 4 (169992173098842) box22836_5_gram11 box22836_5_gram16
private theorem box22836_5_gram10_checked : box22836_5_gram10.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box22836_5_gram10_run box22836_5_gram10_left_eq box22836_5_gram10_right_eq box22836_5_gram11_checked box22836_5_gram16_checked

def box22836_5_gram8 : Tree 12 := .split 19 0x423121303210215321303210215321303210215321303210215321303210a394215321303210 3 10 (-67765922942380) box22836_5_gram9 box22836_5_gram10
private theorem box22836_5_gram8_checked : box22836_5_gram8.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22836_5_gram8_run box22836_5_gram8_left_eq box22836_5_gram8_right_eq box22836_5_gram9_checked box22836_5_gram10_checked

def box22836_5_gram0 : Tree 12 := .split 12 0x21303210a3b8b3a821533210215321303210215354817351 3 4 (133557038315692) box22836_5_gram1 box22836_5_gram8
private theorem box22836_5_gram0_checked : box22836_5_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_5_start = true :=
  Tree.checkToFrom_split_eq box22836_5_gram0_run box22836_5_gram0_left_eq box22836_5_gram0_right_eq box22836_5_gram1_checked box22836_5_gram8_checked

def box22836_5 : CoherenceTree 12 := .box box22836_5_gram0

theorem box22836_5_checked : box22836_5.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box22836_5_gram0)
    box22836_5_start_eq box22836_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
