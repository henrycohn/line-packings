module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11982_6_start : Option (Grid 12) := box11982_6_startRows.map Grid.ofRows
private theorem box11982_6_start_eq : (some (angleStart row11982Pattern row11982Cuts (206004498580110, 206373934487043))) = box11982_6_start := by decide +kernel

private def box11982_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_start.bind (run row11982Orientation.signs 18 0x70322130b276327676326032327692b5b263b37276323276763232766072763240313270))).map Grid.toRows)
private def box11982_6_gram0_run0 : Option (Grid 12) := box11982_6_gram0_run0Rows.map Grid.ofRows
private theorem box11982_6_gram0_run0_eq : (box11982_6_start.bind (run row11982Orientation.signs 18 0x70322130b276327676326032327692b5b263b37276323276763232766072763240313270)) = box11982_6_gram0_run0 := by decide +kernel

private theorem box11982_6_gram0_run : box11982_6_start.bind (run row11982Orientation.signs 18 0x70322130b276327676326032327692b5b263b37276323276763232766072763240313270) = box11982_6_gram0_run0 :=
  box11982_6_gram0_run0_eq

private def box11982_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram0_run0 0 0 0 5 (113065928756824) false).map Grid.toRows)
private def box11982_6_gram0_left : Option (Grid 12) := box11982_6_gram0_leftRows.map Grid.ofRows
private theorem box11982_6_gram0_left_eq : splitChild? row11982Orientation.signs box11982_6_gram0_run0 0 0 0 5 (113065928756824) false = box11982_6_gram0_left := by decide +kernel

private def box11982_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram0_run0 0 0 0 5 (113065928756824) true).map Grid.toRows)
private def box11982_6_gram0_right : Option (Grid 12) := box11982_6_gram0_rightRows.map Grid.ofRows
private theorem box11982_6_gram0_right_eq : splitChild? row11982Orientation.signs box11982_6_gram0_run0 0 0 0 5 (113065928756824) true = box11982_6_gram0_right := by decide +kernel

private theorem box11982_6_gram1_run : box11982_6_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_6_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_6_gram0_left

private def box11982_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram0_left 0 0 3 5 (-128094201590957) false).map Grid.toRows)
private def box11982_6_gram1_left : Option (Grid 12) := box11982_6_gram1_leftRows.map Grid.ofRows
private theorem box11982_6_gram1_left_eq : splitChild? row11982Orientation.signs box11982_6_gram0_left 0 0 3 5 (-128094201590957) false = box11982_6_gram1_left := by decide +kernel

private def box11982_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram0_left 0 0 3 5 (-128094201590957) true).map Grid.toRows)
private def box11982_6_gram1_right : Option (Grid 12) := box11982_6_gram1_rightRows.map Grid.ofRows
private theorem box11982_6_gram1_right_eq : splitChild? row11982Orientation.signs box11982_6_gram0_left 0 0 3 5 (-128094201590957) true = box11982_6_gram1_right := by decide +kernel

private theorem box11982_6_gram2_run : box11982_6_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_6_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_6_gram1_left

private def box11982_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram1_left 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11982_6_gram2_left : Option (Grid 12) := box11982_6_gram2_leftRows.map Grid.ofRows
private theorem box11982_6_gram2_left_eq : splitChild? row11982Orientation.signs box11982_6_gram1_left 0 0 0 5 (66565018421401) false = box11982_6_gram2_left := by decide +kernel

private def box11982_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram1_left 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11982_6_gram2_right : Option (Grid 12) := box11982_6_gram2_rightRows.map Grid.ofRows
private theorem box11982_6_gram2_right_eq : splitChild? row11982Orientation.signs box11982_6_gram1_left 0 0 0 5 (66565018421401) true = box11982_6_gram2_right := by decide +kernel

private theorem box11982_6_gram3_run : box11982_6_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_6_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_6_gram2_left

private def box11982_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram2_left 0 0 3 5 (-167234068039000) false).map Grid.toRows)
private def box11982_6_gram3_left : Option (Grid 12) := box11982_6_gram3_leftRows.map Grid.ofRows
private theorem box11982_6_gram3_left_eq : splitChild? row11982Orientation.signs box11982_6_gram2_left 0 0 3 5 (-167234068039000) false = box11982_6_gram3_left := by decide +kernel

private def box11982_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram2_left 0 0 3 5 (-167234068039000) true).map Grid.toRows)
private def box11982_6_gram3_right : Option (Grid 12) := box11982_6_gram3_rightRows.map Grid.ofRows
private theorem box11982_6_gram3_right_eq : splitChild? row11982Orientation.signs box11982_6_gram2_left 0 0 3 5 (-167234068039000) true = box11982_6_gram3_right := by decide +kernel

private def box11982_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram3_left.bind (run row11982Orientation.signs 4 0x8170875370323250))).map Grid.toRows)
private def box11982_6_gram4_run0 : Option (Grid 12) := box11982_6_gram4_run0Rows.map Grid.ofRows
private theorem box11982_6_gram4_run0_eq : (box11982_6_gram3_left.bind (run row11982Orientation.signs 4 0x8170875370323250)) = box11982_6_gram4_run0 := by decide +kernel

private theorem box11982_6_gram4_run : box11982_6_gram3_left.bind (run row11982Orientation.signs 4 0x8170875370323250) = box11982_6_gram4_run0 :=
  box11982_6_gram4_run0_eq

private def box11982_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram4_run0 0 0 0 5 (41050492071205) false).map Grid.toRows)
private def box11982_6_gram4_left : Option (Grid 12) := box11982_6_gram4_leftRows.map Grid.ofRows
private theorem box11982_6_gram4_left_eq : splitChild? row11982Orientation.signs box11982_6_gram4_run0 0 0 0 5 (41050492071205) false = box11982_6_gram4_left := by decide +kernel

private def box11982_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram4_run0 0 0 0 5 (41050492071205) true).map Grid.toRows)
private def box11982_6_gram4_right : Option (Grid 12) := box11982_6_gram4_rightRows.map Grid.ofRows
private theorem box11982_6_gram4_right_eq : splitChild? row11982Orientation.signs box11982_6_gram4_run0 0 0 0 5 (41050492071205) true = box11982_6_gram4_right := by decide +kernel

private def box11982_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram4_left.bind (run row11982Orientation.signs 14 0xa183a375a075a1547083a05351328150213096b55183653251323250))).map Grid.toRows)
private def box11982_6_gram5_run0 : Option (Grid 12) := box11982_6_gram5_run0Rows.map Grid.ofRows
private theorem box11982_6_gram5_run0_eq : (box11982_6_gram4_left.bind (run row11982Orientation.signs 14 0xa183a375a075a1547083a05351328150213096b55183653251323250)) = box11982_6_gram5_run0 := by decide +kernel

private theorem box11982_6_gram5_run : box11982_6_gram4_left.bind (run row11982Orientation.signs 14 0xa183a375a075a1547083a05351328150213096b55183653251323250) = box11982_6_gram5_run0 :=
  box11982_6_gram5_run0_eq

private def box11982_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram5_run0 0 0 3 5 (-185232510253318) false).map Grid.toRows)
private def box11982_6_gram5_left : Option (Grid 12) := box11982_6_gram5_leftRows.map Grid.ofRows
private theorem box11982_6_gram5_left_eq : splitChild? row11982Orientation.signs box11982_6_gram5_run0 0 0 3 5 (-185232510253318) false = box11982_6_gram5_left := by decide +kernel

private def box11982_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram5_run0 0 0 3 5 (-185232510253318) true).map Grid.toRows)
private def box11982_6_gram5_right : Option (Grid 12) := box11982_6_gram5_rightRows.map Grid.ofRows
private theorem box11982_6_gram5_right_eq : splitChild? row11982Orientation.signs box11982_6_gram5_run0 0 0 3 5 (-185232510253318) true = box11982_6_gram5_right := by decide +kernel

private def box11982_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram5_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_6_gram6_run0 : Option (Grid 12) := box11982_6_gram6_run0Rows.map Grid.ofRows
private theorem box11982_6_gram6_run0_eq : (box11982_6_gram5_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_6_gram6_run0 := by decide +kernel

private theorem box11982_6_gram6_run : box11982_6_gram5_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_6_gram6_run0 :=
  box11982_6_gram6_run0_eq

def box11982_6_gram6 : Tree 12 := .close 1 0x5130
private theorem box11982_6_gram6_checked : box11982_6_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11982_6_gram6_run (by decide +kernel)

private def box11982_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram5_right.bind (run row11982Orientation.signs 32 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a1a051905190419150815072a542a59085a87591a451a4a15487a3a18340a19041a875a3758275a075708380738753a253703254a140a1))).map Grid.toRows)
private def box11982_6_gram7_run0 : Option (Grid 12) := box11982_6_gram7_run0Rows.map Grid.ofRows
private theorem box11982_6_gram7_run0_eq : (box11982_6_gram5_right.bind (run row11982Orientation.signs 32 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a1a051905190419150815072a542a59085a87591a451a4a15487a3a18340a19041a875a3758275a075708380738753a253703254a140a1)) = box11982_6_gram7_run0 := by decide +kernel

private def box11982_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram7_run0.bind (run row11982Orientation.signs 16 0x943242a1a251425192319321432193509150213042103210928651a4a1549154))).map Grid.toRows)
private def box11982_6_gram7_run32 : Option (Grid 12) := box11982_6_gram7_run32Rows.map Grid.ofRows
private theorem box11982_6_gram7_run32_eq : (box11982_6_gram7_run0.bind (run row11982Orientation.signs 16 0x943242a1a251425192319321432193509150213042103210928651a4a1549154)) = box11982_6_gram7_run32 := by decide +kernel

private theorem box11982_6_gram7_run : box11982_6_gram5_right.bind (run row11982Orientation.signs 48 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a1a051905190419150815072a542a59085a87591a451a4a15487a3a18340a19041a875a3758275a075708380738753a253703254a140a1) = box11982_6_gram7_run32 :=
  run_from_eq row11982Orientation.signs 32 16 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a1a051905190419150815072a542a59085a87591a451a4a15487a3a18340a19041a875a3758275a075708380738753a253703254a140a1 box11982_6_gram7_run0_eq (box11982_6_gram7_run32_eq)

def box11982_6_gram7 : Tree 12 := .close 48 0x943242a1a251425192319321432193509150213042103210928651a4a1549154a1838273215354a140a1a051905190419150815072a542a59085a87591a451a4a15487a3a18340a19041a875a3758275a075708380738753a253703254a140a1
private theorem box11982_6_gram7_checked : box11982_6_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram7_run (by decide +kernel)

def box11982_6_gram5 : Tree 12 := .split 14 0xa183a375a075a1547083a05351328150213096b55183653251323250 3 5 (-185232510253318) box11982_6_gram6 box11982_6_gram7
private theorem box11982_6_gram5_checked : box11982_6_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram5_run box11982_6_gram5_left_eq box11982_6_gram5_right_eq box11982_6_gram6_checked box11982_6_gram7_checked

private def box11982_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram4_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_6_gram8_run0 : Option (Grid 12) := box11982_6_gram8_run0Rows.map Grid.ofRows
private theorem box11982_6_gram8_run0_eq : (box11982_6_gram4_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_6_gram8_run0 := by decide +kernel

private theorem box11982_6_gram8_run : box11982_6_gram4_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_6_gram8_run0 :=
  box11982_6_gram8_run0_eq

def box11982_6_gram8 : Tree 12 := .close 1 0x5130
private theorem box11982_6_gram8_checked : box11982_6_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram8_run (by decide +kernel)

def box11982_6_gram4 : Tree 12 := .split 4 0x8170875370323250 0 5 (41050492071205) box11982_6_gram5 box11982_6_gram8
private theorem box11982_6_gram4_checked : box11982_6_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram4_run box11982_6_gram4_left_eq box11982_6_gram4_right_eq box11982_6_gram5_checked box11982_6_gram8_checked

private theorem box11982_6_gram9_run : box11982_6_gram3_right.bind (run row11982Orientation.signs 0 0x0) = box11982_6_gram3_right :=
  run_from_zero row11982Orientation.signs 0 box11982_6_gram3_right

private def box11982_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram3_right 0 0 0 5 (43314563253689) false).map Grid.toRows)
private def box11982_6_gram9_left : Option (Grid 12) := box11982_6_gram9_leftRows.map Grid.ofRows
private theorem box11982_6_gram9_left_eq : splitChild? row11982Orientation.signs box11982_6_gram3_right 0 0 0 5 (43314563253689) false = box11982_6_gram9_left := by decide +kernel

private def box11982_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram3_right 0 0 0 5 (43314563253689) true).map Grid.toRows)
private def box11982_6_gram9_right : Option (Grid 12) := box11982_6_gram9_rightRows.map Grid.ofRows
private theorem box11982_6_gram9_right_eq : splitChild? row11982Orientation.signs box11982_6_gram3_right 0 0 0 5 (43314563253689) true = box11982_6_gram9_right := by decide +kernel

private def box11982_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram9_left.bind (run row11982Orientation.signs 3 0x512021303250))).map Grid.toRows)
private def box11982_6_gram10_run0 : Option (Grid 12) := box11982_6_gram10_run0Rows.map Grid.ofRows
private theorem box11982_6_gram10_run0_eq : (box11982_6_gram9_left.bind (run row11982Orientation.signs 3 0x512021303250)) = box11982_6_gram10_run0 := by decide +kernel

private theorem box11982_6_gram10_run : box11982_6_gram9_left.bind (run row11982Orientation.signs 3 0x512021303250) = box11982_6_gram10_run0 :=
  box11982_6_gram10_run0_eq

private def box11982_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram10_run0 0 0 3 5 (-147664134814979) false).map Grid.toRows)
private def box11982_6_gram10_left : Option (Grid 12) := box11982_6_gram10_leftRows.map Grid.ofRows
private theorem box11982_6_gram10_left_eq : splitChild? row11982Orientation.signs box11982_6_gram10_run0 0 0 3 5 (-147664134814979) false = box11982_6_gram10_left := by decide +kernel

private def box11982_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram10_run0 0 0 3 5 (-147664134814979) true).map Grid.toRows)
private def box11982_6_gram10_right : Option (Grid 12) := box11982_6_gram10_rightRows.map Grid.ofRows
private theorem box11982_6_gram10_right_eq : splitChild? row11982Orientation.signs box11982_6_gram10_run0 0 0 3 5 (-147664134814979) true = box11982_6_gram10_right := by decide +kernel

private def box11982_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram10_left.bind (run row11982Orientation.signs 26 0x21303210215051a4a1838150928651a4a183a673a25381726170613021309687a875a37582757083827380738753703232505130))).map Grid.toRows)
private def box11982_6_gram11_run0 : Option (Grid 12) := box11982_6_gram11_run0Rows.map Grid.ofRows
private theorem box11982_6_gram11_run0_eq : (box11982_6_gram10_left.bind (run row11982Orientation.signs 26 0x21303210215051a4a1838150928651a4a183a673a25381726170613021309687a875a37582757083827380738753703232505130)) = box11982_6_gram11_run0 := by decide +kernel

private theorem box11982_6_gram11_run : box11982_6_gram10_left.bind (run row11982Orientation.signs 26 0x21303210215051a4a1838150928651a4a183a673a25381726170613021309687a875a37582757083827380738753703232505130) = box11982_6_gram11_run0 :=
  box11982_6_gram11_run0_eq

private def box11982_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram11_run0 0 0 0 5 (31689335669833) false).map Grid.toRows)
private def box11982_6_gram11_left : Option (Grid 12) := box11982_6_gram11_leftRows.map Grid.ofRows
private theorem box11982_6_gram11_left_eq : splitChild? row11982Orientation.signs box11982_6_gram11_run0 0 0 0 5 (31689335669833) false = box11982_6_gram11_left := by decide +kernel

private def box11982_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram11_run0 0 0 0 5 (31689335669833) true).map Grid.toRows)
private def box11982_6_gram11_right : Option (Grid 12) := box11982_6_gram11_rightRows.map Grid.ofRows
private theorem box11982_6_gram11_right_eq : splitChild? row11982Orientation.signs box11982_6_gram11_run0 0 0 0 5 (31689335669833) true = box11982_6_gram11_right := by decide +kernel

private def box11982_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram11_left.bind (run row11982Orientation.signs 32 0x932192809150932090859154905454a39051405190414031432154a042502130431042103210a075703240a17051215021303210a07591a451a4a154a183a052703270513250815021505120))).map Grid.toRows)
private def box11982_6_gram12_run0 : Option (Grid 12) := box11982_6_gram12_run0Rows.map Grid.ofRows
private theorem box11982_6_gram12_run0_eq : (box11982_6_gram11_left.bind (run row11982Orientation.signs 32 0x932192809150932090859154905454a39051405190414031432154a042502130431042103210a075703240a17051215021303210a07591a451a4a154a183a052703270513250815021505120)) = box11982_6_gram12_run0 := by decide +kernel

private def box11982_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram12_run0.bind (run row11982Orientation.signs 6 0x932192809150932090859154))).map Grid.toRows)
private def box11982_6_gram12_run32 : Option (Grid 12) := box11982_6_gram12_run32Rows.map Grid.ofRows
private theorem box11982_6_gram12_run32_eq : (box11982_6_gram12_run0.bind (run row11982Orientation.signs 6 0x932192809150932090859154)) = box11982_6_gram12_run32 := by decide +kernel

private theorem box11982_6_gram12_run : box11982_6_gram11_left.bind (run row11982Orientation.signs 38 0x932192809150932090859154905454a39051405190414031432154a042502130431042103210a075703240a17051215021303210a07591a451a4a154a183a052703270513250815021505120) = box11982_6_gram12_run32 :=
  run_from_eq row11982Orientation.signs 32 6 0x932192809150932090859154905454a39051405190414031432154a042502130431042103210a075703240a17051215021303210a07591a451a4a154a183a052703270513250815021505120 box11982_6_gram12_run0_eq (box11982_6_gram12_run32_eq)

def box11982_6_gram12 : Tree 12 := .close 38 0x932192809150932090859154905454a39051405190414031432154a042502130431042103210a075703240a17051215021303210a07591a451a4a154a183a052703270513250815021505120
private theorem box11982_6_gram12_checked : box11982_6_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box11982_6_gram12_run (by decide +kernel)

private def box11982_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram11_right.bind (run row11982Orientation.signs 32 0x61b996a8619891a4a693a952a65296529152b13265719251a94192316590958096509350b15091508150b130213032106198b376b276b09590856085a1548073a25391527632653261327032603265719051904154a09150213032109085b075a075613240a17051904121502130a07591a451a4a183a053325081505130))).map Grid.toRows)
private def box11982_6_gram13_run0 : Option (Grid 12) := box11982_6_gram13_run0Rows.map Grid.ofRows
private theorem box11982_6_gram13_run0_eq : (box11982_6_gram11_right.bind (run row11982Orientation.signs 32 0x61b996a8619891a4a693a952a65296529152b13265719251a94192316590958096509350b15091508150b130213032106198b376b276b09590856085a1548073a25391527632653261327032603265719051904154a09150213032109085b075a075613240a17051904121502130a07591a451a4a183a053325081505130)) = box11982_6_gram13_run0 := by decide +kernel

private def box11982_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram13_run0.bind (run row11982Orientation.signs 31 0x61b996a8619891a4a693a952a65296529152b13265719251a94192316590958096509350b15091508150b130213032106198b376b276b09590856085a154))).map Grid.toRows)
private def box11982_6_gram13_run32 : Option (Grid 12) := box11982_6_gram13_run32Rows.map Grid.ofRows
private theorem box11982_6_gram13_run32_eq : (box11982_6_gram13_run0.bind (run row11982Orientation.signs 31 0x61b996a8619891a4a693a952a65296529152b13265719251a94192316590958096509350b15091508150b130213032106198b376b276b09590856085a154)) = box11982_6_gram13_run32 := by decide +kernel

private theorem box11982_6_gram13_run : box11982_6_gram11_right.bind (run row11982Orientation.signs 63 0x61b996a8619891a4a693a952a65296529152b13265719251a94192316590958096509350b15091508150b130213032106198b376b276b09590856085a1548073a25391527632653261327032603265719051904154a09150213032109085b075a075613240a17051904121502130a07591a451a4a183a053325081505130) = box11982_6_gram13_run32 :=
  run_from_eq row11982Orientation.signs 32 31 0x61b996a8619891a4a693a952a65296529152b13265719251a94192316590958096509350b15091508150b130213032106198b376b276b09590856085a1548073a25391527632653261327032603265719051904154a09150213032109085b075a075613240a17051904121502130a07591a451a4a183a053325081505130 box11982_6_gram13_run0_eq (box11982_6_gram13_run32_eq)

def box11982_6_gram13 : Tree 12 := .close 63 0x61b996a8619891a4a693a952a65296529152b13265719251a94192316590958096509350b15091508150b130213032106198b376b276b09590856085a1548073a25391527632653261327032603265719051904154a09150213032109085b075a075613240a17051904121502130a07591a451a4a183a053325081505130
private theorem box11982_6_gram13_checked : box11982_6_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram13_run (by decide +kernel)

def box11982_6_gram11 : Tree 12 := .split 26 0x21303210215051a4a1838150928651a4a183a673a25381726170613021309687a875a37582757083827380738753703232505130 0 5 (31689335669833) box11982_6_gram12 box11982_6_gram13
private theorem box11982_6_gram11_checked : box11982_6_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram11_run box11982_6_gram11_left_eq box11982_6_gram11_right_eq box11982_6_gram12_checked box11982_6_gram13_checked

private def box11982_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram10_right.bind (run row11982Orientation.signs 32 0x9521213051203210928691a4a1838273817291527132927172302130321092b6817591a4a18370538150215051309687a98597857085a875a3755183827381738753))).map Grid.toRows)
private def box11982_6_gram14_run0 : Option (Grid 12) := box11982_6_gram14_run0Rows.map Grid.ofRows
private theorem box11982_6_gram14_run0_eq : (box11982_6_gram10_right.bind (run row11982Orientation.signs 32 0x9521213051203210928691a4a1838273817291527132927172302130321092b6817591a4a18370538150215051309687a98597857085a875a3755183827381738753)) = box11982_6_gram14_run0 := by decide +kernel

private def box11982_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram14_run0.bind (run row11982Orientation.signs 1 0x9521))).map Grid.toRows)
private def box11982_6_gram14_run32 : Option (Grid 12) := box11982_6_gram14_run32Rows.map Grid.ofRows
private theorem box11982_6_gram14_run32_eq : (box11982_6_gram14_run0.bind (run row11982Orientation.signs 1 0x9521)) = box11982_6_gram14_run32 := by decide +kernel

private theorem box11982_6_gram14_run : box11982_6_gram10_right.bind (run row11982Orientation.signs 33 0x9521213051203210928691a4a1838273817291527132927172302130321092b6817591a4a18370538150215051309687a98597857085a875a3755183827381738753) = box11982_6_gram14_run32 :=
  run_from_eq row11982Orientation.signs 32 1 0x9521213051203210928691a4a1838273817291527132927172302130321092b6817591a4a18370538150215051309687a98597857085a875a3755183827381738753 box11982_6_gram14_run0_eq (box11982_6_gram14_run32_eq)

def box11982_6_gram14 : Tree 12 := .close 33 0x9521213051203210928691a4a1838273817291527132927172302130321092b6817591a4a18370538150215051309687a98597857085a875a3755183827381738753
private theorem box11982_6_gram14_checked : box11982_6_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram14_run (by decide +kernel)

def box11982_6_gram10 : Tree 12 := .split 3 0x512021303250 3 5 (-147664134814979) box11982_6_gram11 box11982_6_gram14
private theorem box11982_6_gram10_checked : box11982_6_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram10_run box11982_6_gram10_left_eq box11982_6_gram10_right_eq box11982_6_gram11_checked box11982_6_gram14_checked

private theorem box11982_6_gram15_run : box11982_6_gram9_right.bind (run row11982Orientation.signs 0 0x0) = box11982_6_gram9_right :=
  run_from_zero row11982Orientation.signs 0 box11982_6_gram9_right

private def box11982_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram9_right 0 0 3 5 (-147664134814979) false).map Grid.toRows)
private def box11982_6_gram15_left : Option (Grid 12) := box11982_6_gram15_leftRows.map Grid.ofRows
private theorem box11982_6_gram15_left_eq : splitChild? row11982Orientation.signs box11982_6_gram9_right 0 0 3 5 (-147664134814979) false = box11982_6_gram15_left := by decide +kernel

private def box11982_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram9_right 0 0 3 5 (-147664134814979) true).map Grid.toRows)
private def box11982_6_gram15_right : Option (Grid 12) := box11982_6_gram15_rightRows.map Grid.ofRows
private theorem box11982_6_gram15_right_eq : splitChild? row11982Orientation.signs box11982_6_gram9_right 0 0 3 5 (-147664134814979) true = box11982_6_gram15_right := by decide +kernel

private def box11982_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram15_left.bind (run row11982Orientation.signs 32 0x61b996a86198b19591a4a693a96396529152b13265719251a941923165909350b1509150b1306198b095a1549051904154a09152a63240a12150928691a451a4a183a083a673a253a0538170617061309687b3769085a875a3758275b07570838273807387537053763232505130))).map Grid.toRows)
private def box11982_6_gram16_run0 : Option (Grid 12) := box11982_6_gram16_run0Rows.map Grid.ofRows
private theorem box11982_6_gram16_run0_eq : (box11982_6_gram15_left.bind (run row11982Orientation.signs 32 0x61b996a86198b19591a4a693a96396529152b13265719251a941923165909350b1509150b1306198b095a1549051904154a09152a63240a12150928691a451a4a183a083a673a253a0538170617061309687b3769085a875a3758275b07570838273807387537053763232505130)) = box11982_6_gram16_run0 := by decide +kernel

private def box11982_6_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram16_run0.bind (run row11982Orientation.signs 23 0x61b996a86198b19591a4a693a96396529152b13265719251a941923165909350b1509150b1306198b095a1549051))).map Grid.toRows)
private def box11982_6_gram16_run32 : Option (Grid 12) := box11982_6_gram16_run32Rows.map Grid.ofRows
private theorem box11982_6_gram16_run32_eq : (box11982_6_gram16_run0.bind (run row11982Orientation.signs 23 0x61b996a86198b19591a4a693a96396529152b13265719251a941923165909350b1509150b1306198b095a1549051)) = box11982_6_gram16_run32 := by decide +kernel

private theorem box11982_6_gram16_run : box11982_6_gram15_left.bind (run row11982Orientation.signs 55 0x61b996a86198b19591a4a693a96396529152b13265719251a941923165909350b1509150b1306198b095a1549051904154a09152a63240a12150928691a451a4a183a083a673a253a0538170617061309687b3769085a875a3758275b07570838273807387537053763232505130) = box11982_6_gram16_run32 :=
  run_from_eq row11982Orientation.signs 32 23 0x61b996a86198b19591a4a693a96396529152b13265719251a941923165909350b1509150b1306198b095a1549051904154a09152a63240a12150928691a451a4a183a083a673a253a0538170617061309687b3769085a875a3758275b07570838273807387537053763232505130 box11982_6_gram16_run0_eq (box11982_6_gram16_run32_eq)

def box11982_6_gram16 : Tree 12 := .close 55 0x61b996a86198b19591a4a693a96396529152b13265719251a941923165909350b1509150b1306198b095a1549051904154a09152a63240a12150928691a451a4a183a083a673a253a0538170617061309687b3769085a875a3758275b07570838273807387537053763232505130
private theorem box11982_6_gram16_checked : box11982_6_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box11982_6_gram16_run (by decide +kernel)

private def box11982_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram15_right.bind (run row11982Orientation.signs 12 0x9286518381709687a98597857085a875a375827582738753))).map Grid.toRows)
private def box11982_6_gram17_run0 : Option (Grid 12) := box11982_6_gram17_run0Rows.map Grid.ofRows
private theorem box11982_6_gram17_run0_eq : (box11982_6_gram15_right.bind (run row11982Orientation.signs 12 0x9286518381709687a98597857085a875a375827582738753)) = box11982_6_gram17_run0 := by decide +kernel

private theorem box11982_6_gram17_run : box11982_6_gram15_right.bind (run row11982Orientation.signs 12 0x9286518381709687a98597857085a875a375827582738753) = box11982_6_gram17_run0 :=
  box11982_6_gram17_run0_eq

private def box11982_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram17_run0 0 0 0 5 (54939790837545) false).map Grid.toRows)
private def box11982_6_gram17_left : Option (Grid 12) := box11982_6_gram17_leftRows.map Grid.ofRows
private theorem box11982_6_gram17_left_eq : splitChild? row11982Orientation.signs box11982_6_gram17_run0 0 0 0 5 (54939790837545) false = box11982_6_gram17_left := by decide +kernel

private def box11982_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram17_run0 0 0 0 5 (54939790837545) true).map Grid.toRows)
private def box11982_6_gram17_right : Option (Grid 12) := box11982_6_gram17_rightRows.map Grid.ofRows
private theorem box11982_6_gram17_right_eq : splitChild? row11982Orientation.signs box11982_6_gram17_run0 0 0 0 5 (54939790837545) true = box11982_6_gram17_right := by decide +kernel

private def box11982_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram17_left.bind (run row11982Orientation.signs 27 0x90529231958093509150905190319150937591a451a4a18390419150815091a451a4a183904181502150908591a451a4a18381505130))).map Grid.toRows)
private def box11982_6_gram18_run0 : Option (Grid 12) := box11982_6_gram18_run0Rows.map Grid.ofRows
private theorem box11982_6_gram18_run0_eq : (box11982_6_gram17_left.bind (run row11982Orientation.signs 27 0x90529231958093509150905190319150937591a451a4a18390419150815091a451a4a183904181502150908591a451a4a18381505130)) = box11982_6_gram18_run0 := by decide +kernel

private theorem box11982_6_gram18_run : box11982_6_gram17_left.bind (run row11982Orientation.signs 27 0x90529231958093509150905190319150937591a451a4a18390419150815091a451a4a183904181502150908591a451a4a18381505130) = box11982_6_gram18_run0 :=
  box11982_6_gram18_run0_eq

def box11982_6_gram18 : Tree 12 := .close 27 0x90529231958093509150905190319150937591a451a4a18390419150815091a451a4a183904181502150908591a451a4a18381505130
private theorem box11982_6_gram18_checked : box11982_6_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box11982_6_gram18_run (by decide +kernel)

private def box11982_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram17_right.bind (run row11982Orientation.signs 18 0x5120219591a451a4a183a953815351929372927197212150219591a451a4a18381505130))).map Grid.toRows)
private def box11982_6_gram19_run0 : Option (Grid 12) := box11982_6_gram19_run0Rows.map Grid.ofRows
private theorem box11982_6_gram19_run0_eq : (box11982_6_gram17_right.bind (run row11982Orientation.signs 18 0x5120219591a451a4a183a953815351929372927197212150219591a451a4a18381505130)) = box11982_6_gram19_run0 := by decide +kernel

private theorem box11982_6_gram19_run : box11982_6_gram17_right.bind (run row11982Orientation.signs 18 0x5120219591a451a4a183a953815351929372927197212150219591a451a4a18381505130) = box11982_6_gram19_run0 :=
  box11982_6_gram19_run0_eq

def box11982_6_gram19 : Tree 12 := .close 18 0x5120219591a451a4a183a953815351929372927197212150219591a451a4a18381505130
private theorem box11982_6_gram19_checked : box11982_6_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram19_run (by decide +kernel)

def box11982_6_gram17 : Tree 12 := .split 12 0x9286518381709687a98597857085a875a375827582738753 0 5 (54939790837545) box11982_6_gram18 box11982_6_gram19
private theorem box11982_6_gram17_checked : box11982_6_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box11982_6_gram17_run box11982_6_gram17_left_eq box11982_6_gram17_right_eq box11982_6_gram18_checked box11982_6_gram19_checked

def box11982_6_gram15 : Tree 12 := .split 0 0x0 3 5 (-147664134814979) box11982_6_gram16 box11982_6_gram17
private theorem box11982_6_gram15_checked : box11982_6_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box11982_6_gram15_run box11982_6_gram15_left_eq box11982_6_gram15_right_eq box11982_6_gram16_checked box11982_6_gram17_checked

def box11982_6_gram9 : Tree 12 := .split 0 0x0 0 5 (43314563253689) box11982_6_gram10 box11982_6_gram15
private theorem box11982_6_gram9_checked : box11982_6_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_6_gram9_run box11982_6_gram9_left_eq box11982_6_gram9_right_eq box11982_6_gram10_checked box11982_6_gram15_checked

def box11982_6_gram3 : Tree 12 := .split 0 0x0 3 5 (-167234068039000) box11982_6_gram4 box11982_6_gram9
private theorem box11982_6_gram3_checked : box11982_6_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram3_run box11982_6_gram3_left_eq box11982_6_gram3_right_eq box11982_6_gram4_checked box11982_6_gram9_checked

private theorem box11982_6_gram20_run : box11982_6_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_6_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_6_gram2_right

private def box11982_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram2_right 0 0 3 5 (-160128514545102) false).map Grid.toRows)
private def box11982_6_gram20_left : Option (Grid 12) := box11982_6_gram20_leftRows.map Grid.ofRows
private theorem box11982_6_gram20_left_eq : splitChild? row11982Orientation.signs box11982_6_gram2_right 0 0 3 5 (-160128514545102) false = box11982_6_gram20_left := by decide +kernel

private def box11982_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram2_right 0 0 3 5 (-160128514545102) true).map Grid.toRows)
private def box11982_6_gram20_right : Option (Grid 12) := box11982_6_gram20_rightRows.map Grid.ofRows
private theorem box11982_6_gram20_right_eq : splitChild? row11982Orientation.signs box11982_6_gram2_right 0 0 3 5 (-160128514545102) true = box11982_6_gram20_right := by decide +kernel

private def box11982_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram20_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_6_gram21_run0 : Option (Grid 12) := box11982_6_gram21_run0Rows.map Grid.ofRows
private theorem box11982_6_gram21_run0_eq : (box11982_6_gram20_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_6_gram21_run0 := by decide +kernel

private theorem box11982_6_gram21_run : box11982_6_gram20_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_6_gram21_run0 :=
  box11982_6_gram21_run0_eq

def box11982_6_gram21 : Tree 12 := .close 1 0x5130
private theorem box11982_6_gram21_checked : box11982_6_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box11982_6_gram21_run (by decide +kernel)

private def box11982_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram20_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_6_gram22_run0 : Option (Grid 12) := box11982_6_gram22_run0Rows.map Grid.ofRows
private theorem box11982_6_gram22_run0_eq : (box11982_6_gram20_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_6_gram22_run0 := by decide +kernel

private theorem box11982_6_gram22_run : box11982_6_gram20_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_6_gram22_run0 :=
  box11982_6_gram22_run0_eq

private def box11982_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram22_run0 0 0 0 5 (89815473589112) false).map Grid.toRows)
private def box11982_6_gram22_left : Option (Grid 12) := box11982_6_gram22_leftRows.map Grid.ofRows
private theorem box11982_6_gram22_left_eq : splitChild? row11982Orientation.signs box11982_6_gram22_run0 0 0 0 5 (89815473589112) false = box11982_6_gram22_left := by decide +kernel

private def box11982_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram22_run0 0 0 0 5 (89815473589112) true).map Grid.toRows)
private def box11982_6_gram22_right : Option (Grid 12) := box11982_6_gram22_rightRows.map Grid.ofRows
private theorem box11982_6_gram22_right_eq : splitChild? row11982Orientation.signs box11982_6_gram22_run0 0 0 0 5 (89815473589112) true = box11982_6_gram22_right := by decide +kernel

private def box11982_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram22_left.bind (run row11982Orientation.signs 2 0x92b65130))).map Grid.toRows)
private def box11982_6_gram23_run0 : Option (Grid 12) := box11982_6_gram23_run0Rows.map Grid.ofRows
private theorem box11982_6_gram23_run0_eq : (box11982_6_gram22_left.bind (run row11982Orientation.signs 2 0x92b65130)) = box11982_6_gram23_run0 := by decide +kernel

private theorem box11982_6_gram23_run : box11982_6_gram22_left.bind (run row11982Orientation.signs 2 0x92b65130) = box11982_6_gram23_run0 :=
  box11982_6_gram23_run0_eq

private def box11982_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram23_run0 0 0 3 5 (-144111358068030) false).map Grid.toRows)
private def box11982_6_gram23_left : Option (Grid 12) := box11982_6_gram23_leftRows.map Grid.ofRows
private theorem box11982_6_gram23_left_eq : splitChild? row11982Orientation.signs box11982_6_gram23_run0 0 0 3 5 (-144111358068030) false = box11982_6_gram23_left := by decide +kernel

private def box11982_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram23_run0 0 0 3 5 (-144111358068030) true).map Grid.toRows)
private def box11982_6_gram23_right : Option (Grid 12) := box11982_6_gram23_rightRows.map Grid.ofRows
private theorem box11982_6_gram23_right_eq : splitChild? row11982Orientation.signs box11982_6_gram23_run0 0 0 3 5 (-144111358068030) true = box11982_6_gram23_right := by decide +kernel

private def box11982_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram23_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_6_gram24_run0 : Option (Grid 12) := box11982_6_gram24_run0Rows.map Grid.ofRows
private theorem box11982_6_gram24_run0_eq : (box11982_6_gram23_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_6_gram24_run0 := by decide +kernel

private theorem box11982_6_gram24_run : box11982_6_gram23_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_6_gram24_run0 :=
  box11982_6_gram24_run0_eq

def box11982_6_gram24 : Tree 12 := .close 1 0x5130
private theorem box11982_6_gram24_checked : box11982_6_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box11982_6_gram24_run (by decide +kernel)

private def box11982_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram23_right.bind (run row11982Orientation.signs 22 0x923193219150215051203210219591a451a490a4a183a083a0538170a9859085a875a3759375807387537053))).map Grid.toRows)
private def box11982_6_gram25_run0 : Option (Grid 12) := box11982_6_gram25_run0Rows.map Grid.ofRows
private theorem box11982_6_gram25_run0_eq : (box11982_6_gram23_right.bind (run row11982Orientation.signs 22 0x923193219150215051203210219591a451a490a4a183a083a0538170a9859085a875a3759375807387537053)) = box11982_6_gram25_run0 := by decide +kernel

private theorem box11982_6_gram25_run : box11982_6_gram23_right.bind (run row11982Orientation.signs 22 0x923193219150215051203210219591a451a490a4a183a083a0538170a9859085a875a3759375807387537053) = box11982_6_gram25_run0 :=
  box11982_6_gram25_run0_eq

def box11982_6_gram25 : Tree 12 := .close 22 0x923193219150215051203210219591a451a490a4a183a083a0538170a9859085a875a3759375807387537053
private theorem box11982_6_gram25_checked : box11982_6_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram25_run (by decide +kernel)

def box11982_6_gram23 : Tree 12 := .split 2 0x92b65130 3 5 (-144111358068030) box11982_6_gram24 box11982_6_gram25
private theorem box11982_6_gram23_checked : box11982_6_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram23_run box11982_6_gram23_left_eq box11982_6_gram23_right_eq box11982_6_gram24_checked box11982_6_gram25_checked

private def box11982_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram22_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_6_gram26_run0 : Option (Grid 12) := box11982_6_gram26_run0Rows.map Grid.ofRows
private theorem box11982_6_gram26_run0_eq : (box11982_6_gram22_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_6_gram26_run0 := by decide +kernel

private theorem box11982_6_gram26_run : box11982_6_gram22_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_6_gram26_run0 :=
  box11982_6_gram26_run0_eq

def box11982_6_gram26 : Tree 12 := .close 1 0x5130
private theorem box11982_6_gram26_checked : box11982_6_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram26_run (by decide +kernel)

def box11982_6_gram22 : Tree 12 := .split 2 0x96878753 0 5 (89815473589112) box11982_6_gram23 box11982_6_gram26
private theorem box11982_6_gram22_checked : box11982_6_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box11982_6_gram22_run box11982_6_gram22_left_eq box11982_6_gram22_right_eq box11982_6_gram23_checked box11982_6_gram26_checked

def box11982_6_gram20 : Tree 12 := .split 0 0x0 3 5 (-160128514545102) box11982_6_gram21 box11982_6_gram22
private theorem box11982_6_gram20_checked : box11982_6_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_6_gram20_run box11982_6_gram20_left_eq box11982_6_gram20_right_eq box11982_6_gram21_checked box11982_6_gram22_checked

def box11982_6_gram2 : Tree 12 := .split 0 0x0 0 5 (66565018421401) box11982_6_gram3 box11982_6_gram20
private theorem box11982_6_gram2_checked : box11982_6_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram2_run box11982_6_gram2_left_eq box11982_6_gram2_right_eq box11982_6_gram3_checked box11982_6_gram20_checked

private def box11982_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram1_right.bind (run row11982Orientation.signs 3 0x937565735173))).map Grid.toRows)
private def box11982_6_gram27_run0 : Option (Grid 12) := box11982_6_gram27_run0Rows.map Grid.ofRows
private theorem box11982_6_gram27_run0_eq : (box11982_6_gram1_right.bind (run row11982Orientation.signs 3 0x937565735173)) = box11982_6_gram27_run0 := by decide +kernel

private theorem box11982_6_gram27_run : box11982_6_gram1_right.bind (run row11982Orientation.signs 3 0x937565735173) = box11982_6_gram27_run0 :=
  box11982_6_gram27_run0_eq

private def box11982_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram27_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11982_6_gram27_left : Option (Grid 12) := box11982_6_gram27_leftRows.map Grid.ofRows
private theorem box11982_6_gram27_left_eq : splitChild? row11982Orientation.signs box11982_6_gram27_run0 0 0 0 5 (66565018421401) false = box11982_6_gram27_left := by decide +kernel

private def box11982_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram27_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11982_6_gram27_right : Option (Grid 12) := box11982_6_gram27_rightRows.map Grid.ofRows
private theorem box11982_6_gram27_right_eq : splitChild? row11982Orientation.signs box11982_6_gram27_run0 0 0 0 5 (66565018421401) true = box11982_6_gram27_right := by decide +kernel

private theorem box11982_6_gram28_run : box11982_6_gram27_left.bind (run row11982Orientation.signs 0 0x0) = box11982_6_gram27_left :=
  run_from_zero row11982Orientation.signs 0 box11982_6_gram27_left

private def box11982_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram27_left 0 0 3 5 (-88954335142914) false).map Grid.toRows)
private def box11982_6_gram28_left : Option (Grid 12) := box11982_6_gram28_leftRows.map Grid.ofRows
private theorem box11982_6_gram28_left_eq : splitChild? row11982Orientation.signs box11982_6_gram27_left 0 0 3 5 (-88954335142914) false = box11982_6_gram28_left := by decide +kernel

private def box11982_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram27_left 0 0 3 5 (-88954335142914) true).map Grid.toRows)
private def box11982_6_gram28_right : Option (Grid 12) := box11982_6_gram28_rightRows.map Grid.ofRows
private theorem box11982_6_gram28_right_eq : splitChild? row11982Orientation.signs box11982_6_gram27_left 0 0 3 5 (-88954335142914) true = box11982_6_gram28_right := by decide +kernel

private def box11982_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram28_left.bind (run row11982Orientation.signs 5 0x92b69687a875a3758753))).map Grid.toRows)
private def box11982_6_gram29_run0 : Option (Grid 12) := box11982_6_gram29_run0Rows.map Grid.ofRows
private theorem box11982_6_gram29_run0_eq : (box11982_6_gram28_left.bind (run row11982Orientation.signs 5 0x92b69687a875a3758753)) = box11982_6_gram29_run0 := by decide +kernel

private theorem box11982_6_gram29_run : box11982_6_gram28_left.bind (run row11982Orientation.signs 5 0x92b69687a875a3758753) = box11982_6_gram29_run0 :=
  box11982_6_gram29_run0_eq

private def box11982_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram29_run0 0 0 0 5 (43314563253689) false).map Grid.toRows)
private def box11982_6_gram29_left : Option (Grid 12) := box11982_6_gram29_leftRows.map Grid.ofRows
private theorem box11982_6_gram29_left_eq : splitChild? row11982Orientation.signs box11982_6_gram29_run0 0 0 0 5 (43314563253689) false = box11982_6_gram29_left := by decide +kernel

private def box11982_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram29_run0 0 0 0 5 (43314563253689) true).map Grid.toRows)
private def box11982_6_gram29_right : Option (Grid 12) := box11982_6_gram29_rightRows.map Grid.ofRows
private theorem box11982_6_gram29_right_eq : splitChild? row11982Orientation.signs box11982_6_gram29_run0 0 0 0 5 (43314563253689) true = box11982_6_gram29_right := by decide +kernel

private def box11982_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram29_left.bind (run row11982Orientation.signs 24 0x9186619591a4a194a983a183915261528150215051306520936551836052658081306520807370536072708581755120))).map Grid.toRows)
private def box11982_6_gram30_run0 : Option (Grid 12) := box11982_6_gram30_run0Rows.map Grid.ofRows
private theorem box11982_6_gram30_run0_eq : (box11982_6_gram29_left.bind (run row11982Orientation.signs 24 0x9186619591a4a194a983a183915261528150215051306520936551836052658081306520807370536072708581755120)) = box11982_6_gram30_run0 := by decide +kernel

private theorem box11982_6_gram30_run : box11982_6_gram29_left.bind (run row11982Orientation.signs 24 0x9186619591a4a194a983a183915261528150215051306520936551836052658081306520807370536072708581755120) = box11982_6_gram30_run0 :=
  box11982_6_gram30_run0_eq

def box11982_6_gram30 : Tree 12 := .close 24 0x9186619591a4a194a983a183915261528150215051306520936551836052658081306520807370536072708581755120
private theorem box11982_6_gram30_checked : box11982_6_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box11982_6_gram30_run (by decide +kernel)

private def box11982_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram29_right.bind (run row11982Orientation.signs 1 0x9085))).map Grid.toRows)
private def box11982_6_gram31_run0 : Option (Grid 12) := box11982_6_gram31_run0Rows.map Grid.ofRows
private theorem box11982_6_gram31_run0_eq : (box11982_6_gram29_right.bind (run row11982Orientation.signs 1 0x9085)) = box11982_6_gram31_run0 := by decide +kernel

private theorem box11982_6_gram31_run : box11982_6_gram29_right.bind (run row11982Orientation.signs 1 0x9085) = box11982_6_gram31_run0 :=
  box11982_6_gram31_run0_eq

private def box11982_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram31_run0 0 0 3 5 (-108524268366936) false).map Grid.toRows)
private def box11982_6_gram31_left : Option (Grid 12) := box11982_6_gram31_leftRows.map Grid.ofRows
private theorem box11982_6_gram31_left_eq : splitChild? row11982Orientation.signs box11982_6_gram31_run0 0 0 3 5 (-108524268366936) false = box11982_6_gram31_left := by decide +kernel

private def box11982_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram31_run0 0 0 3 5 (-108524268366936) true).map Grid.toRows)
private def box11982_6_gram31_right : Option (Grid 12) := box11982_6_gram31_rightRows.map Grid.ofRows
private theorem box11982_6_gram31_right_eq : splitChild? row11982Orientation.signs box11982_6_gram31_run0 0 0 3 5 (-108524268366936) true = box11982_6_gram31_right := by decide +kernel

private def box11982_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram31_left.bind (run row11982Orientation.signs 12 0x518381308073a9537053978593857085a875a37581738753))).map Grid.toRows)
private def box11982_6_gram32_run0 : Option (Grid 12) := box11982_6_gram32_run0Rows.map Grid.ofRows
private theorem box11982_6_gram32_run0_eq : (box11982_6_gram31_left.bind (run row11982Orientation.signs 12 0x518381308073a9537053978593857085a875a37581738753)) = box11982_6_gram32_run0 := by decide +kernel

private theorem box11982_6_gram32_run : box11982_6_gram31_left.bind (run row11982Orientation.signs 12 0x518381308073a9537053978593857085a875a37581738753) = box11982_6_gram32_run0 :=
  box11982_6_gram32_run0_eq

private def box11982_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram32_run0 0 0 0 5 (54939790837545) false).map Grid.toRows)
private def box11982_6_gram32_left : Option (Grid 12) := box11982_6_gram32_leftRows.map Grid.ofRows
private theorem box11982_6_gram32_left_eq : splitChild? row11982Orientation.signs box11982_6_gram32_run0 0 0 0 5 (54939790837545) false = box11982_6_gram32_left := by decide +kernel

private def box11982_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram32_run0 0 0 0 5 (54939790837545) true).map Grid.toRows)
private def box11982_6_gram32_right : Option (Grid 12) := box11982_6_gram32_rightRows.map Grid.ofRows
private theorem box11982_6_gram32_right_eq : splitChild? row11982Orientation.signs box11982_6_gram32_run0 0 0 0 5 (54939790837545) true = box11982_6_gram32_right := by decide +kernel

private def box11982_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram32_left.bind (run row11982Orientation.signs 15 0x63212130612032106198609891a4a1839083807370539152815021505130))).map Grid.toRows)
private def box11982_6_gram33_run0 : Option (Grid 12) := box11982_6_gram33_run0Rows.map Grid.ofRows
private theorem box11982_6_gram33_run0_eq : (box11982_6_gram32_left.bind (run row11982Orientation.signs 15 0x63212130612032106198609891a4a1839083807370539152815021505130)) = box11982_6_gram33_run0 := by decide +kernel

private theorem box11982_6_gram33_run : box11982_6_gram32_left.bind (run row11982Orientation.signs 15 0x63212130612032106198609891a4a1839083807370539152815021505130) = box11982_6_gram33_run0 :=
  box11982_6_gram33_run0_eq

def box11982_6_gram33 : Tree 12 := .close 15 0x63212130612032106198609891a4a1839083807370539152815021505130
private theorem box11982_6_gram33_checked : box11982_6_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box11982_6_gram33_run (by decide +kernel)

private def box11982_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram32_right.bind (run row11982Orientation.signs 12 0x90529271905190312150513091a4a1835183817090857085))).map Grid.toRows)
private def box11982_6_gram34_run0 : Option (Grid 12) := box11982_6_gram34_run0Rows.map Grid.ofRows
private theorem box11982_6_gram34_run0_eq : (box11982_6_gram32_right.bind (run row11982Orientation.signs 12 0x90529271905190312150513091a4a1835183817090857085)) = box11982_6_gram34_run0 := by decide +kernel

private theorem box11982_6_gram34_run : box11982_6_gram32_right.bind (run row11982Orientation.signs 12 0x90529271905190312150513091a4a1835183817090857085) = box11982_6_gram34_run0 :=
  box11982_6_gram34_run0_eq

def box11982_6_gram34 : Tree 12 := .close 12 0x90529271905190312150513091a4a1835183817090857085
private theorem box11982_6_gram34_checked : box11982_6_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram34_run (by decide +kernel)

def box11982_6_gram32 : Tree 12 := .split 12 0x518381308073a9537053978593857085a875a37581738753 0 5 (54939790837545) box11982_6_gram33 box11982_6_gram34
private theorem box11982_6_gram32_checked : box11982_6_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram32_run box11982_6_gram32_left_eq box11982_6_gram32_right_eq box11982_6_gram33_checked box11982_6_gram34_checked

private def box11982_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram31_right.bind (run row11982Orientation.signs 32 0x932191502130512093103210219790879286908690767685728591a49783a1738073a95370536072703265b996878276327693857085a3759375768387538053))).map Grid.toRows)
private def box11982_6_gram35_run0 : Option (Grid 12) := box11982_6_gram35_run0Rows.map Grid.ofRows
private theorem box11982_6_gram35_run0_eq : (box11982_6_gram31_right.bind (run row11982Orientation.signs 32 0x932191502130512093103210219790879286908690767685728591a49783a1738073a95370536072703265b996878276327693857085a3759375768387538053)) = box11982_6_gram35_run0 := by decide +kernel

private theorem box11982_6_gram35_run : box11982_6_gram31_right.bind (run row11982Orientation.signs 32 0x932191502130512093103210219790879286908690767685728591a49783a1738073a95370536072703265b996878276327693857085a3759375768387538053) = box11982_6_gram35_run0 :=
  box11982_6_gram35_run0_eq

def box11982_6_gram35 : Tree 12 := .close 32 0x932191502130512093103210219790879286908690767685728591a49783a1738073a95370536072703265b996878276327693857085a3759375768387538053
private theorem box11982_6_gram35_checked : box11982_6_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram35_run (by decide +kernel)

def box11982_6_gram31 : Tree 12 := .split 1 0x9085 3 5 (-108524268366936) box11982_6_gram32 box11982_6_gram35
private theorem box11982_6_gram31_checked : box11982_6_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box11982_6_gram31_run box11982_6_gram31_left_eq box11982_6_gram31_right_eq box11982_6_gram32_checked box11982_6_gram35_checked

def box11982_6_gram29 : Tree 12 := .split 5 0x92b69687a875a3758753 0 5 (43314563253689) box11982_6_gram30 box11982_6_gram31
private theorem box11982_6_gram29_checked : box11982_6_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram29_run box11982_6_gram29_left_eq box11982_6_gram29_right_eq box11982_6_gram30_checked box11982_6_gram31_checked

private def box11982_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram28_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_6_gram36_run0 : Option (Grid 12) := box11982_6_gram36_run0Rows.map Grid.ofRows
private theorem box11982_6_gram36_run0_eq : (box11982_6_gram28_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_6_gram36_run0 := by decide +kernel

private theorem box11982_6_gram36_run : box11982_6_gram28_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_6_gram36_run0 :=
  box11982_6_gram36_run0_eq

def box11982_6_gram36 : Tree 12 := .close 2 0x96878753
private theorem box11982_6_gram36_checked : box11982_6_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram36_run (by decide +kernel)

def box11982_6_gram28 : Tree 12 := .split 0 0x0 3 5 (-88954335142914) box11982_6_gram29 box11982_6_gram36
private theorem box11982_6_gram28_checked : box11982_6_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram28_run box11982_6_gram28_left_eq box11982_6_gram28_right_eq box11982_6_gram29_checked box11982_6_gram36_checked

private theorem box11982_6_gram37_run : box11982_6_gram27_right.bind (run row11982Orientation.signs 0 0x0) = box11982_6_gram27_right :=
  run_from_zero row11982Orientation.signs 0 box11982_6_gram27_right

private def box11982_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram27_right 0 0 3 5 (-88954335142914) false).map Grid.toRows)
private def box11982_6_gram37_left : Option (Grid 12) := box11982_6_gram37_leftRows.map Grid.ofRows
private theorem box11982_6_gram37_left_eq : splitChild? row11982Orientation.signs box11982_6_gram27_right 0 0 3 5 (-88954335142914) false = box11982_6_gram37_left := by decide +kernel

private def box11982_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram27_right 0 0 3 5 (-88954335142914) true).map Grid.toRows)
private def box11982_6_gram37_right : Option (Grid 12) := box11982_6_gram37_rightRows.map Grid.ofRows
private theorem box11982_6_gram37_right_eq : splitChild? row11982Orientation.signs box11982_6_gram27_right 0 0 3 5 (-88954335142914) true = box11982_6_gram37_right := by decide +kernel

private def box11982_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram37_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753))).map Grid.toRows)
private def box11982_6_gram38_run0 : Option (Grid 12) := box11982_6_gram38_run0Rows.map Grid.ofRows
private theorem box11982_6_gram38_run0_eq : (box11982_6_gram37_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753)) = box11982_6_gram38_run0 := by decide +kernel

private theorem box11982_6_gram38_run : box11982_6_gram37_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753) = box11982_6_gram38_run0 :=
  box11982_6_gram38_run0_eq

private def box11982_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram38_run0 0 0 0 5 (89815473589112) false).map Grid.toRows)
private def box11982_6_gram38_left : Option (Grid 12) := box11982_6_gram38_leftRows.map Grid.ofRows
private theorem box11982_6_gram38_left_eq : splitChild? row11982Orientation.signs box11982_6_gram38_run0 0 0 0 5 (89815473589112) false = box11982_6_gram38_left := by decide +kernel

private def box11982_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram38_run0 0 0 0 5 (89815473589112) true).map Grid.toRows)
private def box11982_6_gram38_right : Option (Grid 12) := box11982_6_gram38_rightRows.map Grid.ofRows
private theorem box11982_6_gram38_right_eq : splitChild? row11982Orientation.signs box11982_6_gram38_run0 0 0 0 5 (89815473589112) true = box11982_6_gram38_right := by decide +kernel

private theorem box11982_6_gram39_run : box11982_6_gram38_left.bind (run row11982Orientation.signs 0 0x0) = box11982_6_gram38_left :=
  run_from_zero row11982Orientation.signs 0 box11982_6_gram38_left

private def box11982_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram38_left 0 0 3 5 (-108524268366936) false).map Grid.toRows)
private def box11982_6_gram39_left : Option (Grid 12) := box11982_6_gram39_leftRows.map Grid.ofRows
private theorem box11982_6_gram39_left_eq : splitChild? row11982Orientation.signs box11982_6_gram38_left 0 0 3 5 (-108524268366936) false = box11982_6_gram39_left := by decide +kernel

private def box11982_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram38_left 0 0 3 5 (-108524268366936) true).map Grid.toRows)
private def box11982_6_gram39_right : Option (Grid 12) := box11982_6_gram39_rightRows.map Grid.ofRows
private theorem box11982_6_gram39_right_eq : splitChild? row11982Orientation.signs box11982_6_gram38_left 0 0 3 5 (-108524268366936) true = box11982_6_gram39_right := by decide +kernel

private def box11982_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram39_left.bind (run row11982Orientation.signs 17 0x97319721932121303210219791a4a183a9539172817097859385a875a37587537053))).map Grid.toRows)
private def box11982_6_gram40_run0 : Option (Grid 12) := box11982_6_gram40_run0Rows.map Grid.ofRows
private theorem box11982_6_gram40_run0_eq : (box11982_6_gram39_left.bind (run row11982Orientation.signs 17 0x97319721932121303210219791a4a183a9539172817097859385a875a37587537053)) = box11982_6_gram40_run0 := by decide +kernel

private theorem box11982_6_gram40_run : box11982_6_gram39_left.bind (run row11982Orientation.signs 17 0x97319721932121303210219791a4a183a9539172817097859385a875a37587537053) = box11982_6_gram40_run0 :=
  box11982_6_gram40_run0_eq

def box11982_6_gram40 : Tree 12 := .close 17 0x97319721932121303210219791a4a183a9539172817097859385a875a37587537053
private theorem box11982_6_gram40_checked : box11982_6_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box11982_6_gram40_run (by decide +kernel)

private def box11982_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram39_right.bind (run row11982Orientation.signs 15 0xa83181a0a194a083a173a953a053917297859385a875a375937587538053))).map Grid.toRows)
private def box11982_6_gram41_run0 : Option (Grid 12) := box11982_6_gram41_run0Rows.map Grid.ofRows
private theorem box11982_6_gram41_run0_eq : (box11982_6_gram39_right.bind (run row11982Orientation.signs 15 0xa83181a0a194a083a173a953a053917297859385a875a375937587538053)) = box11982_6_gram41_run0 := by decide +kernel

private theorem box11982_6_gram41_run : box11982_6_gram39_right.bind (run row11982Orientation.signs 15 0xa83181a0a194a083a173a953a053917297859385a875a375937587538053) = box11982_6_gram41_run0 :=
  box11982_6_gram41_run0_eq

def box11982_6_gram41 : Tree 12 := .close 15 0xa83181a0a194a083a173a953a053917297859385a875a375937587538053
private theorem box11982_6_gram41_checked : box11982_6_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram41_run (by decide +kernel)

def box11982_6_gram39 : Tree 12 := .split 0 0x0 3 5 (-108524268366936) box11982_6_gram40 box11982_6_gram41
private theorem box11982_6_gram39_checked : box11982_6_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram39_run box11982_6_gram39_left_eq box11982_6_gram39_right_eq box11982_6_gram40_checked box11982_6_gram41_checked

private def box11982_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram38_right.bind (run row11982Orientation.signs 1 0x6130))).map Grid.toRows)
private def box11982_6_gram42_run0 : Option (Grid 12) := box11982_6_gram42_run0Rows.map Grid.ofRows
private theorem box11982_6_gram42_run0_eq : (box11982_6_gram38_right.bind (run row11982Orientation.signs 1 0x6130)) = box11982_6_gram42_run0 := by decide +kernel

private theorem box11982_6_gram42_run : box11982_6_gram38_right.bind (run row11982Orientation.signs 1 0x6130) = box11982_6_gram42_run0 :=
  box11982_6_gram42_run0_eq

private def box11982_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram42_run0 0 0 3 5 (-108524268366936) false).map Grid.toRows)
private def box11982_6_gram42_left : Option (Grid 12) := box11982_6_gram42_leftRows.map Grid.ofRows
private theorem box11982_6_gram42_left_eq : splitChild? row11982Orientation.signs box11982_6_gram42_run0 0 0 3 5 (-108524268366936) false = box11982_6_gram42_left := by decide +kernel

private def box11982_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_6_gram42_run0 0 0 3 5 (-108524268366936) true).map Grid.toRows)
private def box11982_6_gram42_right : Option (Grid 12) := box11982_6_gram42_rightRows.map Grid.ofRows
private theorem box11982_6_gram42_right_eq : splitChild? row11982Orientation.signs box11982_6_gram42_run0 0 0 3 5 (-108524268366936) true = box11982_6_gram42_right := by decide +kernel

private def box11982_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram42_left.bind (run row11982Orientation.signs 13 0x6198619791a4a183a95391728170617097859385a37587537053))).map Grid.toRows)
private def box11982_6_gram43_run0 : Option (Grid 12) := box11982_6_gram43_run0Rows.map Grid.ofRows
private theorem box11982_6_gram43_run0_eq : (box11982_6_gram42_left.bind (run row11982Orientation.signs 13 0x6198619791a4a183a95391728170617097859385a37587537053)) = box11982_6_gram43_run0 := by decide +kernel

private theorem box11982_6_gram43_run : box11982_6_gram42_left.bind (run row11982Orientation.signs 13 0x6198619791a4a183a95391728170617097859385a37587537053) = box11982_6_gram43_run0 :=
  box11982_6_gram43_run0_eq

def box11982_6_gram43 : Tree 12 := .close 13 0x6198619791a4a183a95391728170617097859385a37587537053
private theorem box11982_6_gram43_checked : box11982_6_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box11982_6_gram43_run (by decide +kernel)

private def box11982_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram42_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053))).map Grid.toRows)
private def box11982_6_gram44_run0 : Option (Grid 12) := box11982_6_gram44_run0Rows.map Grid.ofRows
private theorem box11982_6_gram44_run0_eq : (box11982_6_gram42_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053)) = box11982_6_gram44_run0 := by decide +kernel

private theorem box11982_6_gram44_run : box11982_6_gram42_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053) = box11982_6_gram44_run0 :=
  box11982_6_gram44_run0_eq

def box11982_6_gram44 : Tree 12 := .close 12 0xa194a183a9539172817097859385a875a375937587537053
private theorem box11982_6_gram44_checked : box11982_6_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram44_run (by decide +kernel)

def box11982_6_gram42 : Tree 12 := .split 1 0x6130 3 5 (-108524268366936) box11982_6_gram43 box11982_6_gram44
private theorem box11982_6_gram42_checked : box11982_6_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram38_right = true :=
  Tree.checkToFrom_split_eq box11982_6_gram42_run box11982_6_gram42_left_eq box11982_6_gram42_right_eq box11982_6_gram43_checked box11982_6_gram44_checked

def box11982_6_gram38 : Tree 12 := .split 5 0x92b6b2639687b3758753 0 5 (89815473589112) box11982_6_gram39 box11982_6_gram42
private theorem box11982_6_gram38_checked : box11982_6_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram37_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram38_run box11982_6_gram38_left_eq box11982_6_gram38_right_eq box11982_6_gram39_checked box11982_6_gram42_checked

private def box11982_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram37_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_6_gram45_run0 : Option (Grid 12) := box11982_6_gram45_run0Rows.map Grid.ofRows
private theorem box11982_6_gram45_run0_eq : (box11982_6_gram37_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_6_gram45_run0 := by decide +kernel

private theorem box11982_6_gram45_run : box11982_6_gram37_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_6_gram45_run0 :=
  box11982_6_gram45_run0_eq

def box11982_6_gram45 : Tree 12 := .close 2 0x96878753
private theorem box11982_6_gram45_checked : box11982_6_gram45.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram45_run (by decide +kernel)

def box11982_6_gram37 : Tree 12 := .split 0 0x0 3 5 (-88954335142914) box11982_6_gram38 box11982_6_gram45
private theorem box11982_6_gram37_checked : box11982_6_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box11982_6_gram37_run box11982_6_gram37_left_eq box11982_6_gram37_right_eq box11982_6_gram38_checked box11982_6_gram45_checked

def box11982_6_gram27 : Tree 12 := .split 3 0x937565735173 0 5 (66565018421401) box11982_6_gram28 box11982_6_gram37
private theorem box11982_6_gram27_checked : box11982_6_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_6_gram27_run box11982_6_gram27_left_eq box11982_6_gram27_right_eq box11982_6_gram28_checked box11982_6_gram37_checked

def box11982_6_gram1 : Tree 12 := .split 0 0x0 3 5 (-128094201590957) box11982_6_gram2 box11982_6_gram27
private theorem box11982_6_gram1_checked : box11982_6_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_6_gram1_run box11982_6_gram1_left_eq box11982_6_gram1_right_eq box11982_6_gram2_checked box11982_6_gram27_checked

private def box11982_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram0_right.bind (run row11982Orientation.signs 32 0x90319130931091a4a9839172978093802170908690767095a183816390529780613092b690767095937560525310968790767095978590859075657360526580538087505120))).map Grid.toRows)
private def box11982_6_gram46_run0 : Option (Grid 12) := box11982_6_gram46_run0Rows.map Grid.ofRows
private theorem box11982_6_gram46_run0_eq : (box11982_6_gram0_right.bind (run row11982Orientation.signs 32 0x90319130931091a4a9839172978093802170908690767095a183816390529780613092b690767095937560525310968790767095978590859075657360526580538087505120)) = box11982_6_gram46_run0 := by decide +kernel

private def box11982_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_6_gram46_run0.bind (run row11982Orientation.signs 3 0x903191309310))).map Grid.toRows)
private def box11982_6_gram46_run32 : Option (Grid 12) := box11982_6_gram46_run32Rows.map Grid.ofRows
private theorem box11982_6_gram46_run32_eq : (box11982_6_gram46_run0.bind (run row11982Orientation.signs 3 0x903191309310)) = box11982_6_gram46_run32 := by decide +kernel

private theorem box11982_6_gram46_run : box11982_6_gram0_right.bind (run row11982Orientation.signs 35 0x90319130931091a4a9839172978093802170908690767095a183816390529780613092b690767095937560525310968790767095978590859075657360526580538087505120) = box11982_6_gram46_run32 :=
  run_from_eq row11982Orientation.signs 32 3 0x90319130931091a4a9839172978093802170908690767095a183816390529780613092b690767095937560525310968790767095978590859075657360526580538087505120 box11982_6_gram46_run0_eq (box11982_6_gram46_run32_eq)

def box11982_6_gram46 : Tree 12 := .close 35 0x90319130931091a4a9839172978093802170908690767095a183816390529780613092b690767095937560525310968790767095978590859075657360526580538087505120
private theorem box11982_6_gram46_checked : box11982_6_gram46.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box11982_6_gram46_run (by decide +kernel)

def box11982_6_gram0 : Tree 12 := .split 18 0x70322130b276327676326032327692b5b263b37276323276763232766072763240313270 0 5 (113065928756824) box11982_6_gram1 box11982_6_gram46
private theorem box11982_6_gram0_checked : box11982_6_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_6_start = true :=
  Tree.checkToFrom_split_eq box11982_6_gram0_run box11982_6_gram0_left_eq box11982_6_gram0_right_eq box11982_6_gram1_checked box11982_6_gram46_checked

def box11982_6 : CoherenceTree 12 := .box box11982_6_gram0

theorem box11982_6_checked : box11982_6.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11982_6_gram0)
    box11982_6_start_eq box11982_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
