module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11982_1_start : Option (Grid 12) := box11982_1_startRows.map Grid.ofRows
private theorem box11982_1_start_eq : (some (angleStart row11982Pattern row11982Cuts (204157319045446, 204526754952379))) = box11982_1_start := by decide +kernel

private def box11982_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_start.bind (run row11982Orientation.signs 5 0x53a892b5b26340313270))).map Grid.toRows)
private def box11982_1_gram0_run0 : Option (Grid 12) := box11982_1_gram0_run0Rows.map Grid.ofRows
private theorem box11982_1_gram0_run0_eq : (box11982_1_start.bind (run row11982Orientation.signs 5 0x53a892b5b26340313270)) = box11982_1_gram0_run0 := by decide +kernel

private theorem box11982_1_gram0_run : box11982_1_start.bind (run row11982Orientation.signs 5 0x53a892b5b26340313270) = box11982_1_gram0_run0 :=
  box11982_1_gram0_run0_eq

private def box11982_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram0_run0 0 0 0 5 (109603744591009) false).map Grid.toRows)
private def box11982_1_gram0_left : Option (Grid 12) := box11982_1_gram0_leftRows.map Grid.ofRows
private theorem box11982_1_gram0_left_eq : splitChild? row11982Orientation.signs box11982_1_gram0_run0 0 0 0 5 (109603744591009) false = box11982_1_gram0_left := by decide +kernel

private def box11982_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram0_run0 0 0 0 5 (109603744591009) true).map Grid.toRows)
private def box11982_1_gram0_right : Option (Grid 12) := box11982_1_gram0_rightRows.map Grid.ofRows
private theorem box11982_1_gram0_right_eq : splitChild? row11982Orientation.signs box11982_1_gram0_run0 0 0 0 5 (109603744591009) true = box11982_1_gram0_right := by decide +kernel

private def box11982_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram0_left.bind (run row11982Orientation.signs 6 0xb27621303276763232767632))).map Grid.toRows)
private def box11982_1_gram1_run0 : Option (Grid 12) := box11982_1_gram1_run0Rows.map Grid.ofRows
private theorem box11982_1_gram1_run0_eq : (box11982_1_gram0_left.bind (run row11982Orientation.signs 6 0xb27621303276763232767632)) = box11982_1_gram1_run0 := by decide +kernel

private theorem box11982_1_gram1_run : box11982_1_gram0_left.bind (run row11982Orientation.signs 6 0xb27621303276763232767632) = box11982_1_gram1_run0 :=
  box11982_1_gram1_run0_eq

private def box11982_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram1_run0 0 0 3 5 (-124929373640301) false).map Grid.toRows)
private def box11982_1_gram1_left : Option (Grid 12) := box11982_1_gram1_leftRows.map Grid.ofRows
private theorem box11982_1_gram1_left_eq : splitChild? row11982Orientation.signs box11982_1_gram1_run0 0 0 3 5 (-124929373640301) false = box11982_1_gram1_left := by decide +kernel

private def box11982_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram1_run0 0 0 3 5 (-124929373640301) true).map Grid.toRows)
private def box11982_1_gram1_right : Option (Grid 12) := box11982_1_gram1_rightRows.map Grid.ofRows
private theorem box11982_1_gram1_right_eq : splitChild? row11982Orientation.signs box11982_1_gram1_run0 0 0 3 5 (-124929373640301) true = box11982_1_gram1_right := by decide +kernel

private theorem box11982_1_gram2_run : box11982_1_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_1_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_1_gram1_left

private def box11982_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram1_left 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11982_1_gram2_left : Option (Grid 12) := box11982_1_gram2_leftRows.map Grid.ofRows
private theorem box11982_1_gram2_left_eq : splitChild? row11982Orientation.signs box11982_1_gram1_left 0 0 0 5 (62142239410324) false = box11982_1_gram2_left := by decide +kernel

private def box11982_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram1_left 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11982_1_gram2_right : Option (Grid 12) := box11982_1_gram2_rightRows.map Grid.ofRows
private theorem box11982_1_gram2_right_eq : splitChild? row11982Orientation.signs box11982_1_gram1_left 0 0 0 5 (62142239410324) true = box11982_1_gram2_right := by decide +kernel

private theorem box11982_1_gram3_run : box11982_1_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_1_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_1_gram2_left

private def box11982_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram2_left 0 0 3 5 (-164728064296340) false).map Grid.toRows)
private def box11982_1_gram3_left : Option (Grid 12) := box11982_1_gram3_leftRows.map Grid.ofRows
private theorem box11982_1_gram3_left_eq : splitChild? row11982Orientation.signs box11982_1_gram2_left 0 0 3 5 (-164728064296340) false = box11982_1_gram3_left := by decide +kernel

private def box11982_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram2_left 0 0 3 5 (-164728064296340) true).map Grid.toRows)
private def box11982_1_gram3_right : Option (Grid 12) := box11982_1_gram3_rightRows.map Grid.ofRows
private theorem box11982_1_gram3_right_eq : splitChild? row11982Orientation.signs box11982_1_gram2_left 0 0 3 5 (-164728064296340) true = box11982_1_gram3_right := by decide +kernel

private def box11982_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram3_left.bind (run row11982Orientation.signs 2 0x81738753))).map Grid.toRows)
private def box11982_1_gram4_run0 : Option (Grid 12) := box11982_1_gram4_run0Rows.map Grid.ofRows
private theorem box11982_1_gram4_run0_eq : (box11982_1_gram3_left.bind (run row11982Orientation.signs 2 0x81738753)) = box11982_1_gram4_run0 := by decide +kernel

private theorem box11982_1_gram4_run : box11982_1_gram3_left.bind (run row11982Orientation.signs 2 0x81738753) = box11982_1_gram4_run0 :=
  box11982_1_gram4_run0_eq

private def box11982_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram4_run0 0 0 0 5 (38411486819982) false).map Grid.toRows)
private def box11982_1_gram4_left : Option (Grid 12) := box11982_1_gram4_leftRows.map Grid.ofRows
private theorem box11982_1_gram4_left_eq : splitChild? row11982Orientation.signs box11982_1_gram4_run0 0 0 0 5 (38411486819982) false = box11982_1_gram4_left := by decide +kernel

private def box11982_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram4_run0 0 0 0 5 (38411486819982) true).map Grid.toRows)
private def box11982_1_gram4_right : Option (Grid 12) := box11982_1_gram4_rightRows.map Grid.ofRows
private theorem box11982_1_gram4_right_eq : splitChild? row11982Orientation.signs box11982_1_gram4_run0 0 0 0 5 (38411486819982) true = box11982_1_gram4_right := by decide +kernel

private def box11982_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram4_left.bind (run row11982Orientation.signs 24 0x51a4a154a18354a1a375a15454a1531051a4a154a1838150a37551a4a183513281506130213051837032603232505130))).map Grid.toRows)
private def box11982_1_gram5_run0 : Option (Grid 12) := box11982_1_gram5_run0Rows.map Grid.ofRows
private theorem box11982_1_gram5_run0_eq : (box11982_1_gram4_left.bind (run row11982Orientation.signs 24 0x51a4a154a18354a1a375a15454a1531051a4a154a1838150a37551a4a183513281506130213051837032603232505130)) = box11982_1_gram5_run0 := by decide +kernel

private theorem box11982_1_gram5_run : box11982_1_gram4_left.bind (run row11982Orientation.signs 24 0x51a4a154a18354a1a375a15454a1531051a4a154a1838150a37551a4a183513281506130213051837032603232505130) = box11982_1_gram5_run0 :=
  box11982_1_gram5_run0_eq

private def box11982_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram5_run0 0 0 3 5 (-184366734601313) false).map Grid.toRows)
private def box11982_1_gram5_left : Option (Grid 12) := box11982_1_gram5_leftRows.map Grid.ofRows
private theorem box11982_1_gram5_left_eq : splitChild? row11982Orientation.signs box11982_1_gram5_run0 0 0 3 5 (-184366734601313) false = box11982_1_gram5_left := by decide +kernel

private def box11982_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram5_run0 0 0 3 5 (-184366734601313) true).map Grid.toRows)
private def box11982_1_gram5_right : Option (Grid 12) := box11982_1_gram5_rightRows.map Grid.ofRows
private theorem box11982_1_gram5_right_eq : splitChild? row11982Orientation.signs box11982_1_gram5_run0 0 0 3 5 (-184366734601313) true = box11982_1_gram5_right := by decide +kernel

private def box11982_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram5_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_1_gram6_run0 : Option (Grid 12) := box11982_1_gram6_run0Rows.map Grid.ofRows
private theorem box11982_1_gram6_run0_eq : (box11982_1_gram5_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_1_gram6_run0 := by decide +kernel

private theorem box11982_1_gram6_run : box11982_1_gram5_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_1_gram6_run0 :=
  box11982_1_gram6_run0_eq

def box11982_1_gram6 : Tree 12 := .close 1 0x5130
private theorem box11982_1_gram6_checked : box11982_1_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram6_run (by decide +kernel)

private def box11982_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram5_right.bind (run row11982Orientation.signs 32 0xa16464a361a3a6936493a63296326132a2519251a94192319321432195809350925091502130321063a86498928696b590b542a5b0959085a1548073a2532153a652a63265325132703242519051904184a054a0213043103210b075a07591a451a4a183215340a17051a87551a4a15487a3a183a253a053a65254a1a875a3758275a075a15451837083827380738753a25354a1))).map Grid.toRows)
private def box11982_1_gram7_run0 : Option (Grid 12) := box11982_1_gram7_run0Rows.map Grid.ofRows
private theorem box11982_1_gram7_run0_eq : (box11982_1_gram5_right.bind (run row11982Orientation.signs 32 0xa16464a361a3a6936493a63296326132a2519251a94192319321432195809350925091502130321063a86498928696b590b542a5b0959085a1548073a2532153a652a63265325132703242519051904184a054a0213043103210b075a07591a451a4a183215340a17051a87551a4a15487a3a183a253a053a65254a1a875a3758275a075a15451837083827380738753a25354a1)) = box11982_1_gram7_run0 := by decide +kernel

private def box11982_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram7_run0.bind (run row11982Orientation.signs 32 0xa16464a361a3a6936493a63296326132a2519251a94192319321432195809350925091502130321063a86498928696b590b542a5b0959085a1548073a2532153a652a63265325132703242519051904184a054a0))).map Grid.toRows)
private def box11982_1_gram7_run32 : Option (Grid 12) := box11982_1_gram7_run32Rows.map Grid.ofRows
private theorem box11982_1_gram7_run32_eq : (box11982_1_gram7_run0.bind (run row11982Orientation.signs 32 0xa16464a361a3a6936493a63296326132a2519251a94192319321432195809350925091502130321063a86498928696b590b542a5b0959085a1548073a2532153a652a63265325132703242519051904184a054a0)) = box11982_1_gram7_run32 := by decide +kernel

private def box11982_1_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram7_run32.bind (run row11982Orientation.signs 10 0xa16464a361a3a6936493a63296326132a2519251))).map Grid.toRows)
private def box11982_1_gram7_run64 : Option (Grid 12) := box11982_1_gram7_run64Rows.map Grid.ofRows
private theorem box11982_1_gram7_run64_eq : (box11982_1_gram7_run32.bind (run row11982Orientation.signs 10 0xa16464a361a3a6936493a63296326132a2519251)) = box11982_1_gram7_run64 := by decide +kernel

private theorem box11982_1_gram7_run : box11982_1_gram5_right.bind (run row11982Orientation.signs 74 0xa16464a361a3a6936493a63296326132a2519251a94192319321432195809350925091502130321063a86498928696b590b542a5b0959085a1548073a2532153a652a63265325132703242519051904184a054a0213043103210b075a07591a451a4a183215340a17051a87551a4a15487a3a183a253a053a65254a1a875a3758275a075a15451837083827380738753a25354a1) = box11982_1_gram7_run64 :=
  run_from_eq row11982Orientation.signs 32 42 0xa16464a361a3a6936493a63296326132a2519251a94192319321432195809350925091502130321063a86498928696b590b542a5b0959085a1548073a2532153a652a63265325132703242519051904184a054a0213043103210b075a07591a451a4a183215340a17051a87551a4a15487a3a183a253a053a65254a1a875a3758275a075a15451837083827380738753a25354a1 box11982_1_gram7_run0_eq (run_from_eq row11982Orientation.signs 32 10 0xa16464a361a3a6936493a63296326132a2519251a94192319321432195809350925091502130321063a86498928696b590b542a5b0959085a1548073a2532153a652a63265325132703242519051904184a054a0 box11982_1_gram7_run32_eq (box11982_1_gram7_run64_eq))

def box11982_1_gram7 : Tree 12 := .close 74 0xa16464a361a3a6936493a63296326132a2519251a94192319321432195809350925091502130321063a86498928696b590b542a5b0959085a1548073a2532153a652a63265325132703242519051904184a054a0213043103210b075a07591a451a4a183215340a17051a87551a4a15487a3a183a253a053a65254a1a875a3758275a075a15451837083827380738753a25354a1
private theorem box11982_1_gram7_checked : box11982_1_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram7_run (by decide +kernel)

def box11982_1_gram5 : Tree 12 := .split 24 0x51a4a154a18354a1a375a15454a1531051a4a154a1838150a37551a4a183513281506130213051837032603232505130 3 5 (-184366734601313) box11982_1_gram6 box11982_1_gram7
private theorem box11982_1_gram5_checked : box11982_1_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram5_run box11982_1_gram5_left_eq box11982_1_gram5_right_eq box11982_1_gram6_checked box11982_1_gram7_checked

private def box11982_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram4_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_1_gram8_run0 : Option (Grid 12) := box11982_1_gram8_run0Rows.map Grid.ofRows
private theorem box11982_1_gram8_run0_eq : (box11982_1_gram4_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_1_gram8_run0 := by decide +kernel

private theorem box11982_1_gram8_run : box11982_1_gram4_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_1_gram8_run0 :=
  box11982_1_gram8_run0_eq

def box11982_1_gram8 : Tree 12 := .close 1 0x5130
private theorem box11982_1_gram8_checked : box11982_1_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram8_run (by decide +kernel)

def box11982_1_gram4 : Tree 12 := .split 2 0x81738753 0 5 (38411486819982) box11982_1_gram5 box11982_1_gram8
private theorem box11982_1_gram4_checked : box11982_1_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram4_run box11982_1_gram4_left_eq box11982_1_gram4_right_eq box11982_1_gram5_checked box11982_1_gram8_checked

private def box11982_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram3_right.bind (run row11982Orientation.signs 4 0x9687518381738753))).map Grid.toRows)
private def box11982_1_gram9_run0 : Option (Grid 12) := box11982_1_gram9_run0Rows.map Grid.ofRows
private theorem box11982_1_gram9_run0_eq : (box11982_1_gram3_right.bind (run row11982Orientation.signs 4 0x9687518381738753)) = box11982_1_gram9_run0 := by decide +kernel

private theorem box11982_1_gram9_run : box11982_1_gram3_right.bind (run row11982Orientation.signs 4 0x9687518381738753) = box11982_1_gram9_run0 :=
  box11982_1_gram9_run0_eq

private def box11982_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram9_run0 0 0 0 5 (38411486819982) false).map Grid.toRows)
private def box11982_1_gram9_left : Option (Grid 12) := box11982_1_gram9_leftRows.map Grid.ofRows
private theorem box11982_1_gram9_left_eq : splitChild? row11982Orientation.signs box11982_1_gram9_run0 0 0 0 5 (38411486819982) false = box11982_1_gram9_left := by decide +kernel

private def box11982_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram9_run0 0 0 0 5 (38411486819982) true).map Grid.toRows)
private def box11982_1_gram9_right : Option (Grid 12) := box11982_1_gram9_rightRows.map Grid.ofRows
private theorem box11982_1_gram9_right_eq : splitChild? row11982Orientation.signs box11982_1_gram9_run0 0 0 0 5 (38411486819982) true = box11982_1_gram9_right := by decide +kernel

private def box11982_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram9_left.bind (run row11982Orientation.signs 6 0x213092b69085703260323250))).map Grid.toRows)
private def box11982_1_gram10_run0 : Option (Grid 12) := box11982_1_gram10_run0Rows.map Grid.ofRows
private theorem box11982_1_gram10_run0_eq : (box11982_1_gram9_left.bind (run row11982Orientation.signs 6 0x213092b69085703260323250)) = box11982_1_gram10_run0 := by decide +kernel

private theorem box11982_1_gram10_run : box11982_1_gram9_left.bind (run row11982Orientation.signs 6 0x213092b69085703260323250) = box11982_1_gram10_run0 :=
  box11982_1_gram10_run0_eq

private def box11982_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram10_run0 0 0 3 5 (-144828718968321) false).map Grid.toRows)
private def box11982_1_gram10_left : Option (Grid 12) := box11982_1_gram10_leftRows.map Grid.ofRows
private theorem box11982_1_gram10_left_eq : splitChild? row11982Orientation.signs box11982_1_gram10_run0 0 0 3 5 (-144828718968321) false = box11982_1_gram10_left := by decide +kernel

private def box11982_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram10_run0 0 0 3 5 (-144828718968321) true).map Grid.toRows)
private def box11982_1_gram10_right : Option (Grid 12) := box11982_1_gram10_rightRows.map Grid.ofRows
private theorem box11982_1_gram10_right_eq : splitChild? row11982Orientation.signs box11982_1_gram10_run0 0 0 3 5 (-144828718968321) true = box11982_1_gram10_right := by decide +kernel

private def box11982_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram10_left.bind (run row11982Orientation.signs 32 0x936296323291923193509150215021303210928691a451a4a183817290519150215021303210968791a451a4a18390419721815021505120928691a451a4a183817221309687a985a875a3758275827387533250))).map Grid.toRows)
private def box11982_1_gram11_run0 : Option (Grid 12) := box11982_1_gram11_run0Rows.map Grid.ofRows
private theorem box11982_1_gram11_run0_eq : (box11982_1_gram10_left.bind (run row11982Orientation.signs 32 0x936296323291923193509150215021303210928691a451a4a183817290519150215021303210968791a451a4a18390419721815021505120928691a451a4a183817221309687a985a875a3758275827387533250)) = box11982_1_gram11_run0 := by decide +kernel

private def box11982_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram11_run0.bind (run row11982Orientation.signs 10 0x9362963232919231935091502150213032109286))).map Grid.toRows)
private def box11982_1_gram11_run32 : Option (Grid 12) := box11982_1_gram11_run32Rows.map Grid.ofRows
private theorem box11982_1_gram11_run32_eq : (box11982_1_gram11_run0.bind (run row11982Orientation.signs 10 0x9362963232919231935091502150213032109286)) = box11982_1_gram11_run32 := by decide +kernel

private theorem box11982_1_gram11_run : box11982_1_gram10_left.bind (run row11982Orientation.signs 42 0x936296323291923193509150215021303210928691a451a4a183817290519150215021303210968791a451a4a18390419721815021505120928691a451a4a183817221309687a985a875a3758275827387533250) = box11982_1_gram11_run32 :=
  run_from_eq row11982Orientation.signs 32 10 0x936296323291923193509150215021303210928691a451a4a183817290519150215021303210968791a451a4a18390419721815021505120928691a451a4a183817221309687a985a875a3758275827387533250 box11982_1_gram11_run0_eq (box11982_1_gram11_run32_eq)

def box11982_1_gram11 : Tree 12 := .close 42 0x936296323291923193509150215021303210928691a451a4a183817290519150215021303210968791a451a4a18390419721815021505120928691a451a4a183817221309687a985a875a3758275827387533250
private theorem box11982_1_gram11_checked : box11982_1_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram11_run (by decide +kernel)

private def box11982_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram10_right.bind (run row11982Orientation.signs 29 0x916591a4a194a18396539172817261727132613251326580815072302130652061203210a9859785a875a3758273807387537053705121505130))).map Grid.toRows)
private def box11982_1_gram12_run0 : Option (Grid 12) := box11982_1_gram12_run0Rows.map Grid.ofRows
private theorem box11982_1_gram12_run0_eq : (box11982_1_gram10_right.bind (run row11982Orientation.signs 29 0x916591a4a194a18396539172817261727132613251326580815072302130652061203210a9859785a875a3758273807387537053705121505130)) = box11982_1_gram12_run0 := by decide +kernel

private theorem box11982_1_gram12_run : box11982_1_gram10_right.bind (run row11982Orientation.signs 29 0x916591a4a194a18396539172817261727132613251326580815072302130652061203210a9859785a875a3758273807387537053705121505130) = box11982_1_gram12_run0 :=
  box11982_1_gram12_run0_eq

def box11982_1_gram12 : Tree 12 := .close 29 0x916591a4a194a18396539172817261727132613251326580815072302130652061203210a9859785a875a3758273807387537053705121505130
private theorem box11982_1_gram12_checked : box11982_1_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram12_run (by decide +kernel)

def box11982_1_gram10 : Tree 12 := .split 6 0x213092b69085703260323250 3 5 (-144828718968321) box11982_1_gram11 box11982_1_gram12
private theorem box11982_1_gram10_checked : box11982_1_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram10_run box11982_1_gram10_left_eq box11982_1_gram10_right_eq box11982_1_gram11_checked box11982_1_gram12_checked

private def box11982_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram9_right.bind (run row11982Orientation.signs 3 0x213090853250))).map Grid.toRows)
private def box11982_1_gram13_run0 : Option (Grid 12) := box11982_1_gram13_run0Rows.map Grid.ofRows
private theorem box11982_1_gram13_run0_eq : (box11982_1_gram9_right.bind (run row11982Orientation.signs 3 0x213090853250)) = box11982_1_gram13_run0 := by decide +kernel

private theorem box11982_1_gram13_run : box11982_1_gram9_right.bind (run row11982Orientation.signs 3 0x213090853250) = box11982_1_gram13_run0 :=
  box11982_1_gram13_run0_eq

private def box11982_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram13_run0 0 0 3 5 (-144828718968321) false).map Grid.toRows)
private def box11982_1_gram13_left : Option (Grid 12) := box11982_1_gram13_leftRows.map Grid.ofRows
private theorem box11982_1_gram13_left_eq : splitChild? row11982Orientation.signs box11982_1_gram13_run0 0 0 3 5 (-144828718968321) false = box11982_1_gram13_left := by decide +kernel

private def box11982_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram13_run0 0 0 3 5 (-144828718968321) true).map Grid.toRows)
private def box11982_1_gram13_right : Option (Grid 12) := box11982_1_gram13_rightRows.map Grid.ofRows
private theorem box11982_1_gram13_right_eq : splitChild? row11982Orientation.signs box11982_1_gram13_run0 0 0 3 5 (-144828718968321) true = box11982_1_gram13_right := by decide +kernel

private def box11982_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram13_left.bind (run row11982Orientation.signs 29 0x93212130321093a8219592719751a941915091a451a4a18390418150928691a451a4a18381509687a985a875a375827551838273817387535130))).map Grid.toRows)
private def box11982_1_gram14_run0 : Option (Grid 12) := box11982_1_gram14_run0Rows.map Grid.ofRows
private theorem box11982_1_gram14_run0_eq : (box11982_1_gram13_left.bind (run row11982Orientation.signs 29 0x93212130321093a8219592719751a941915091a451a4a18390418150928691a451a4a18381509687a985a875a375827551838273817387535130)) = box11982_1_gram14_run0 := by decide +kernel

private theorem box11982_1_gram14_run : box11982_1_gram13_left.bind (run row11982Orientation.signs 29 0x93212130321093a8219592719751a941915091a451a4a18390418150928691a451a4a18381509687a985a875a375827551838273817387535130) = box11982_1_gram14_run0 :=
  box11982_1_gram14_run0_eq

def box11982_1_gram14 : Tree 12 := .close 29 0x93212130321093a8219592719751a941915091a451a4a18390418150928691a451a4a18381509687a985a875a375827551838273817387535130
private theorem box11982_1_gram14_checked : box11982_1_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram14_run (by decide +kernel)

private def box11982_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram13_right.bind (run row11982Orientation.signs 15 0x92719041928691a4a1839687a9859785a875a37582755183827381738753))).map Grid.toRows)
private def box11982_1_gram15_run0 : Option (Grid 12) := box11982_1_gram15_run0Rows.map Grid.ofRows
private theorem box11982_1_gram15_run0_eq : (box11982_1_gram13_right.bind (run row11982Orientation.signs 15 0x92719041928691a4a1839687a9859785a875a37582755183827381738753)) = box11982_1_gram15_run0 := by decide +kernel

private theorem box11982_1_gram15_run : box11982_1_gram13_right.bind (run row11982Orientation.signs 15 0x92719041928691a4a1839687a9859785a875a37582755183827381738753) = box11982_1_gram15_run0 :=
  box11982_1_gram15_run0_eq

private def box11982_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram15_run0 0 0 0 5 (50276863115153) false).map Grid.toRows)
private def box11982_1_gram15_left : Option (Grid 12) := box11982_1_gram15_leftRows.map Grid.ofRows
private theorem box11982_1_gram15_left_eq : splitChild? row11982Orientation.signs box11982_1_gram15_run0 0 0 0 5 (50276863115153) false = box11982_1_gram15_left := by decide +kernel

private def box11982_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram15_run0 0 0 0 5 (50276863115153) true).map Grid.toRows)
private def box11982_1_gram15_right : Option (Grid 12) := box11982_1_gram15_rightRows.map Grid.ofRows
private theorem box11982_1_gram15_right_eq : splitChild? row11982Orientation.signs box11982_1_gram15_run0 0 0 0 5 (50276863115153) true = box11982_1_gram15_right := by decide +kernel

private def box11982_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram15_left.bind (run row11982Orientation.signs 12 0x952092b690b5b295b095b075925190517051915021505130))).map Grid.toRows)
private def box11982_1_gram16_run0 : Option (Grid 12) := box11982_1_gram16_run0Rows.map Grid.ofRows
private theorem box11982_1_gram16_run0_eq : (box11982_1_gram15_left.bind (run row11982Orientation.signs 12 0x952092b690b5b295b095b075925190517051915021505130)) = box11982_1_gram16_run0 := by decide +kernel

private theorem box11982_1_gram16_run : box11982_1_gram15_left.bind (run row11982Orientation.signs 12 0x952092b690b5b295b095b075925190517051915021505130) = box11982_1_gram16_run0 :=
  box11982_1_gram16_run0_eq

def box11982_1_gram16 : Tree 12 := .close 12 0x952092b690b5b295b095b075925190517051915021505130
private theorem box11982_1_gram16_checked : box11982_1_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram16_run (by decide +kernel)

private def box11982_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram15_right.bind (run row11982Orientation.signs 19 0x9321935021303210219591a451a4a1839051903191508150908591a4a1835183817221505130))).map Grid.toRows)
private def box11982_1_gram17_run0 : Option (Grid 12) := box11982_1_gram17_run0Rows.map Grid.ofRows
private theorem box11982_1_gram17_run0_eq : (box11982_1_gram15_right.bind (run row11982Orientation.signs 19 0x9321935021303210219591a451a4a1839051903191508150908591a4a1835183817221505130)) = box11982_1_gram17_run0 := by decide +kernel

private theorem box11982_1_gram17_run : box11982_1_gram15_right.bind (run row11982Orientation.signs 19 0x9321935021303210219591a451a4a1839051903191508150908591a4a1835183817221505130) = box11982_1_gram17_run0 :=
  box11982_1_gram17_run0_eq

def box11982_1_gram17 : Tree 12 := .close 19 0x9321935021303210219591a451a4a1839051903191508150908591a4a1835183817221505130
private theorem box11982_1_gram17_checked : box11982_1_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram17_run (by decide +kernel)

def box11982_1_gram15 : Tree 12 := .split 15 0x92719041928691a4a1839687a9859785a875a37582755183827381738753 0 5 (50276863115153) box11982_1_gram16 box11982_1_gram17
private theorem box11982_1_gram15_checked : box11982_1_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box11982_1_gram15_run box11982_1_gram15_left_eq box11982_1_gram15_right_eq box11982_1_gram16_checked box11982_1_gram17_checked

def box11982_1_gram13 : Tree 12 := .split 3 0x213090853250 3 5 (-144828718968321) box11982_1_gram14 box11982_1_gram15
private theorem box11982_1_gram13_checked : box11982_1_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box11982_1_gram13_run box11982_1_gram13_left_eq box11982_1_gram13_right_eq box11982_1_gram14_checked box11982_1_gram15_checked

def box11982_1_gram9 : Tree 12 := .split 4 0x9687518381738753 0 5 (38411486819982) box11982_1_gram10 box11982_1_gram13
private theorem box11982_1_gram9_checked : box11982_1_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_1_gram9_run box11982_1_gram9_left_eq box11982_1_gram9_right_eq box11982_1_gram10_checked box11982_1_gram13_checked

def box11982_1_gram3 : Tree 12 := .split 0 0x0 3 5 (-164728064296340) box11982_1_gram4 box11982_1_gram9
private theorem box11982_1_gram3_checked : box11982_1_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram3_run box11982_1_gram3_left_eq box11982_1_gram3_right_eq box11982_1_gram4_checked box11982_1_gram9_checked

private theorem box11982_1_gram18_run : box11982_1_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_1_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_1_gram2_right

private def box11982_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram2_right 0 0 3 5 (-160125948209585) false).map Grid.toRows)
private def box11982_1_gram18_left : Option (Grid 12) := box11982_1_gram18_leftRows.map Grid.ofRows
private theorem box11982_1_gram18_left_eq : splitChild? row11982Orientation.signs box11982_1_gram2_right 0 0 3 5 (-160125948209585) false = box11982_1_gram18_left := by decide +kernel

private def box11982_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram2_right 0 0 3 5 (-160125948209585) true).map Grid.toRows)
private def box11982_1_gram18_right : Option (Grid 12) := box11982_1_gram18_rightRows.map Grid.ofRows
private theorem box11982_1_gram18_right_eq : splitChild? row11982Orientation.signs box11982_1_gram2_right 0 0 3 5 (-160125948209585) true = box11982_1_gram18_right := by decide +kernel

private def box11982_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram18_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_1_gram19_run0 : Option (Grid 12) := box11982_1_gram19_run0Rows.map Grid.ofRows
private theorem box11982_1_gram19_run0_eq : (box11982_1_gram18_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_1_gram19_run0 := by decide +kernel

private theorem box11982_1_gram19_run : box11982_1_gram18_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_1_gram19_run0 :=
  box11982_1_gram19_run0_eq

def box11982_1_gram19 : Tree 12 := .close 1 0x5130
private theorem box11982_1_gram19_checked : box11982_1_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram19_run (by decide +kernel)

private def box11982_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram18_right.bind (run row11982Orientation.signs 3 0xa875a3758753))).map Grid.toRows)
private def box11982_1_gram20_run0 : Option (Grid 12) := box11982_1_gram20_run0Rows.map Grid.ofRows
private theorem box11982_1_gram20_run0_eq : (box11982_1_gram18_right.bind (run row11982Orientation.signs 3 0xa875a3758753)) = box11982_1_gram20_run0 := by decide +kernel

private theorem box11982_1_gram20_run : box11982_1_gram18_right.bind (run row11982Orientation.signs 3 0xa875a3758753) = box11982_1_gram20_run0 :=
  box11982_1_gram20_run0_eq

private def box11982_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram20_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box11982_1_gram20_left : Option (Grid 12) := box11982_1_gram20_leftRows.map Grid.ofRows
private theorem box11982_1_gram20_left_eq : splitChild? row11982Orientation.signs box11982_1_gram20_run0 0 0 0 5 (85872992000666) false = box11982_1_gram20_left := by decide +kernel

private def box11982_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram20_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box11982_1_gram20_right : Option (Grid 12) := box11982_1_gram20_rightRows.map Grid.ofRows
private theorem box11982_1_gram20_right_eq : splitChild? row11982Orientation.signs box11982_1_gram20_run0 0 0 0 5 (85872992000666) true = box11982_1_gram20_right := by decide +kernel

private def box11982_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram20_left.bind (run row11982Orientation.signs 6 0x5183817092b6708582735130))).map Grid.toRows)
private def box11982_1_gram21_run0 : Option (Grid 12) := box11982_1_gram21_run0Rows.map Grid.ofRows
private theorem box11982_1_gram21_run0_eq : (box11982_1_gram20_left.bind (run row11982Orientation.signs 6 0x5183817092b6708582735130)) = box11982_1_gram21_run0 := by decide +kernel

private theorem box11982_1_gram21_run : box11982_1_gram20_left.bind (run row11982Orientation.signs 6 0x5183817092b6708582735130) = box11982_1_gram21_run0 :=
  box11982_1_gram21_run0_eq

private def box11982_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram21_run0 0 0 3 5 (-142527660924943) false).map Grid.toRows)
private def box11982_1_gram21_left : Option (Grid 12) := box11982_1_gram21_leftRows.map Grid.ofRows
private theorem box11982_1_gram21_left_eq : splitChild? row11982Orientation.signs box11982_1_gram21_run0 0 0 3 5 (-142527660924943) false = box11982_1_gram21_left := by decide +kernel

private def box11982_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram21_run0 0 0 3 5 (-142527660924943) true).map Grid.toRows)
private def box11982_1_gram21_right : Option (Grid 12) := box11982_1_gram21_rightRows.map Grid.ofRows
private theorem box11982_1_gram21_right_eq : splitChild? row11982Orientation.signs box11982_1_gram21_run0 0 0 3 5 (-142527660924943) true = box11982_1_gram21_right := by decide +kernel

private def box11982_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram21_left.bind (run row11982Orientation.signs 32 0x509454a140a1a051905190414031432142a04350a2503250215042a59085a07591a451a4a154a1839183708380738753a2538153a0537053817240514031435021505130))).map Grid.toRows)
private def box11982_1_gram22_run0 : Option (Grid 12) := box11982_1_gram22_run0Rows.map Grid.ofRows
private theorem box11982_1_gram22_run0_eq : (box11982_1_gram21_left.bind (run row11982Orientation.signs 32 0x509454a140a1a051905190414031432142a04350a2503250215042a59085a07591a451a4a154a1839183708380738753a2538153a0537053817240514031435021505130)) = box11982_1_gram22_run0 := by decide +kernel

private def box11982_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram22_run0.bind (run row11982Orientation.signs 2 0x509454a1))).map Grid.toRows)
private def box11982_1_gram22_run32 : Option (Grid 12) := box11982_1_gram22_run32Rows.map Grid.ofRows
private theorem box11982_1_gram22_run32_eq : (box11982_1_gram22_run0.bind (run row11982Orientation.signs 2 0x509454a1)) = box11982_1_gram22_run32 := by decide +kernel

private theorem box11982_1_gram22_run : box11982_1_gram21_left.bind (run row11982Orientation.signs 34 0x509454a140a1a051905190414031432142a04350a2503250215042a59085a07591a451a4a154a1839183708380738753a2538153a0537053817240514031435021505130) = box11982_1_gram22_run32 :=
  run_from_eq row11982Orientation.signs 32 2 0x509454a140a1a051905190414031432142a04350a2503250215042a59085a07591a451a4a154a1839183708380738753a2538153a0537053817240514031435021505130 box11982_1_gram22_run0_eq (box11982_1_gram22_run32_eq)

def box11982_1_gram22 : Tree 12 := .close 34 0x509454a140a1a051905190414031432142a04350a2503250215042a59085a07591a451a4a154a1839183708380738753a2538153a0537053817240514031435021505130
private theorem box11982_1_gram22_checked : box11982_1_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram22_run (by decide +kernel)

private def box11982_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram21_right.bind (run row11982Orientation.signs 20 0x973197219321215032109286219591a451a4a183817021509687a9857085a875a375827582738753))).map Grid.toRows)
private def box11982_1_gram23_run0 : Option (Grid 12) := box11982_1_gram23_run0Rows.map Grid.ofRows
private theorem box11982_1_gram23_run0_eq : (box11982_1_gram21_right.bind (run row11982Orientation.signs 20 0x973197219321215032109286219591a451a4a183817021509687a9857085a875a375827582738753)) = box11982_1_gram23_run0 := by decide +kernel

private theorem box11982_1_gram23_run : box11982_1_gram21_right.bind (run row11982Orientation.signs 20 0x973197219321215032109286219591a451a4a183817021509687a9857085a875a375827582738753) = box11982_1_gram23_run0 :=
  box11982_1_gram23_run0_eq

def box11982_1_gram23 : Tree 12 := .close 20 0x973197219321215032109286219591a451a4a183817021509687a9857085a875a375827582738753
private theorem box11982_1_gram23_checked : box11982_1_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram23_run (by decide +kernel)

def box11982_1_gram21 : Tree 12 := .split 6 0x5183817092b6708582735130 3 5 (-142527660924943) box11982_1_gram22 box11982_1_gram23
private theorem box11982_1_gram21_checked : box11982_1_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram21_run box11982_1_gram21_left_eq box11982_1_gram21_right_eq box11982_1_gram22_checked box11982_1_gram23_checked

private def box11982_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram20_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_1_gram24_run0 : Option (Grid 12) := box11982_1_gram24_run0Rows.map Grid.ofRows
private theorem box11982_1_gram24_run0_eq : (box11982_1_gram20_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_1_gram24_run0 := by decide +kernel

private theorem box11982_1_gram24_run : box11982_1_gram20_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_1_gram24_run0 :=
  box11982_1_gram24_run0_eq

def box11982_1_gram24 : Tree 12 := .close 1 0x5130
private theorem box11982_1_gram24_checked : box11982_1_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram24_run (by decide +kernel)

def box11982_1_gram20 : Tree 12 := .split 3 0xa875a3758753 0 5 (85872992000666) box11982_1_gram21 box11982_1_gram24
private theorem box11982_1_gram20_checked : box11982_1_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box11982_1_gram20_run box11982_1_gram20_left_eq box11982_1_gram20_right_eq box11982_1_gram21_checked box11982_1_gram24_checked

def box11982_1_gram18 : Tree 12 := .split 0 0x0 3 5 (-160125948209585) box11982_1_gram19 box11982_1_gram20
private theorem box11982_1_gram18_checked : box11982_1_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_1_gram18_run box11982_1_gram18_left_eq box11982_1_gram18_right_eq box11982_1_gram19_checked box11982_1_gram20_checked

def box11982_1_gram2 : Tree 12 := .split 0 0x0 0 5 (62142239410324) box11982_1_gram3 box11982_1_gram18
private theorem box11982_1_gram2_checked : box11982_1_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram2_run box11982_1_gram2_left_eq box11982_1_gram2_right_eq box11982_1_gram3_checked box11982_1_gram18_checked

private def box11982_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram1_right.bind (run row11982Orientation.signs 4 0x92b6968765738753))).map Grid.toRows)
private def box11982_1_gram25_run0 : Option (Grid 12) := box11982_1_gram25_run0Rows.map Grid.ofRows
private theorem box11982_1_gram25_run0_eq : (box11982_1_gram1_right.bind (run row11982Orientation.signs 4 0x92b6968765738753)) = box11982_1_gram25_run0 := by decide +kernel

private theorem box11982_1_gram25_run : box11982_1_gram1_right.bind (run row11982Orientation.signs 4 0x92b6968765738753) = box11982_1_gram25_run0 :=
  box11982_1_gram25_run0_eq

private def box11982_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram25_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box11982_1_gram25_left : Option (Grid 12) := box11982_1_gram25_leftRows.map Grid.ofRows
private theorem box11982_1_gram25_left_eq : splitChild? row11982Orientation.signs box11982_1_gram25_run0 0 0 0 5 (62142239410324) false = box11982_1_gram25_left := by decide +kernel

private def box11982_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram25_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box11982_1_gram25_right : Option (Grid 12) := box11982_1_gram25_rightRows.map Grid.ofRows
private theorem box11982_1_gram25_right_eq : splitChild? row11982Orientation.signs box11982_1_gram25_run0 0 0 0 5 (62142239410324) true = box11982_1_gram25_right := by decide +kernel

private def box11982_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram25_left.bind (run row11982Orientation.signs 6 0x512021303270706260327085))).map Grid.toRows)
private def box11982_1_gram26_run0 : Option (Grid 12) := box11982_1_gram26_run0Rows.map Grid.ofRows
private theorem box11982_1_gram26_run0_eq : (box11982_1_gram25_left.bind (run row11982Orientation.signs 6 0x512021303270706260327085)) = box11982_1_gram26_run0 := by decide +kernel

private theorem box11982_1_gram26_run : box11982_1_gram25_left.bind (run row11982Orientation.signs 6 0x512021303270706260327085) = box11982_1_gram26_run0 :=
  box11982_1_gram26_run0_eq

private def box11982_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram26_run0 0 0 3 5 (-85130682984262) false).map Grid.toRows)
private def box11982_1_gram26_left : Option (Grid 12) := box11982_1_gram26_leftRows.map Grid.ofRows
private theorem box11982_1_gram26_left_eq : splitChild? row11982Orientation.signs box11982_1_gram26_run0 0 0 3 5 (-85130682984262) false = box11982_1_gram26_left := by decide +kernel

private def box11982_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram26_run0 0 0 3 5 (-85130682984262) true).map Grid.toRows)
private def box11982_1_gram26_right : Option (Grid 12) := box11982_1_gram26_rightRows.map Grid.ofRows
private theorem box11982_1_gram26_right_eq : splitChild? row11982Orientation.signs box11982_1_gram26_run0 0 0 3 5 (-85130682984262) true = box11982_1_gram26_right := by decide +kernel

private def box11982_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram26_left.bind (run row11982Orientation.signs 5 0xb2637085a875b3758753))).map Grid.toRows)
private def box11982_1_gram27_run0 : Option (Grid 12) := box11982_1_gram27_run0Rows.map Grid.ofRows
private theorem box11982_1_gram27_run0_eq : (box11982_1_gram26_left.bind (run row11982Orientation.signs 5 0xb2637085a875b3758753)) = box11982_1_gram27_run0 := by decide +kernel

private theorem box11982_1_gram27_run : box11982_1_gram26_left.bind (run row11982Orientation.signs 5 0xb2637085a875b3758753) = box11982_1_gram27_run0 :=
  box11982_1_gram27_run0_eq

private def box11982_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram27_run0 0 0 0 5 (38411486819982) false).map Grid.toRows)
private def box11982_1_gram27_left : Option (Grid 12) := box11982_1_gram27_leftRows.map Grid.ofRows
private theorem box11982_1_gram27_left_eq : splitChild? row11982Orientation.signs box11982_1_gram27_run0 0 0 0 5 (38411486819982) false = box11982_1_gram27_left := by decide +kernel

private def box11982_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram27_run0 0 0 0 5 (38411486819982) true).map Grid.toRows)
private def box11982_1_gram27_right : Option (Grid 12) := box11982_1_gram27_rightRows.map Grid.ofRows
private theorem box11982_1_gram27_right_eq : splitChild? row11982Orientation.signs box11982_1_gram27_run0 0 0 0 5 (38411486819982) true = box11982_1_gram27_right := by decide +kernel

private def box11982_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram27_left.bind (run row11982Orientation.signs 26 0xa194a983a18391508150513051209365906551835062603265803270813021309083807370536072706260323270652090857085))).map Grid.toRows)
private def box11982_1_gram28_run0 : Option (Grid 12) := box11982_1_gram28_run0Rows.map Grid.ofRows
private theorem box11982_1_gram28_run0_eq : (box11982_1_gram27_left.bind (run row11982Orientation.signs 26 0xa194a983a18391508150513051209365906551835062603265803270813021309083807370536072706260323270652090857085)) = box11982_1_gram28_run0 := by decide +kernel

private theorem box11982_1_gram28_run : box11982_1_gram27_left.bind (run row11982Orientation.signs 26 0xa194a983a18391508150513051209365906551835062603265803270813021309083807370536072706260323270652090857085) = box11982_1_gram28_run0 :=
  box11982_1_gram28_run0_eq

def box11982_1_gram28 : Tree 12 := .close 26 0xa194a983a18391508150513051209365906551835062603265803270813021309083807370536072706260323270652090857085
private theorem box11982_1_gram28_checked : box11982_1_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram27_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram28_run (by decide +kernel)

private def box11982_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram27_right.bind (run row11982Orientation.signs 1 0x9085))).map Grid.toRows)
private def box11982_1_gram29_run0 : Option (Grid 12) := box11982_1_gram29_run0Rows.map Grid.ofRows
private theorem box11982_1_gram29_run0_eq : (box11982_1_gram27_right.bind (run row11982Orientation.signs 1 0x9085)) = box11982_1_gram29_run0 := by decide +kernel

private theorem box11982_1_gram29_run : box11982_1_gram27_right.bind (run row11982Orientation.signs 1 0x9085) = box11982_1_gram29_run0 :=
  box11982_1_gram29_run0_eq

private def box11982_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram29_run0 0 0 3 5 (-105030028312282) false).map Grid.toRows)
private def box11982_1_gram29_left : Option (Grid 12) := box11982_1_gram29_leftRows.map Grid.ofRows
private theorem box11982_1_gram29_left_eq : splitChild? row11982Orientation.signs box11982_1_gram29_run0 0 0 3 5 (-105030028312282) false = box11982_1_gram29_left := by decide +kernel

private def box11982_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram29_run0 0 0 3 5 (-105030028312282) true).map Grid.toRows)
private def box11982_1_gram29_right : Option (Grid 12) := box11982_1_gram29_rightRows.map Grid.ofRows
private theorem box11982_1_gram29_right_eq : splitChild? row11982Orientation.signs box11982_1_gram29_run0 0 0 3 5 (-105030028312282) true = box11982_1_gram29_right := by decide +kernel

private def box11982_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram29_left.bind (run row11982Orientation.signs 32 0xa094a98340a1a0319031a1309365906591a4a194a983a183a05391726052658072308130213092b690b597859385a875a375a0758173b0738073875370533250))).map Grid.toRows)
private def box11982_1_gram30_run0 : Option (Grid 12) := box11982_1_gram30_run0Rows.map Grid.ofRows
private theorem box11982_1_gram30_run0_eq : (box11982_1_gram29_left.bind (run row11982Orientation.signs 32 0xa094a98340a1a0319031a1309365906591a4a194a983a183a05391726052658072308130213092b690b597859385a875a375a0758173b0738073875370533250)) = box11982_1_gram30_run0 := by decide +kernel

private theorem box11982_1_gram30_run : box11982_1_gram29_left.bind (run row11982Orientation.signs 32 0xa094a98340a1a0319031a1309365906591a4a194a983a183a05391726052658072308130213092b690b597859385a875a375a0758173b0738073875370533250) = box11982_1_gram30_run0 :=
  box11982_1_gram30_run0_eq

def box11982_1_gram30 : Tree 12 := .close 32 0xa094a98340a1a0319031a1309365906591a4a194a983a183a05391726052658072308130213092b690b597859385a875a375a0758173b0738073875370533250
private theorem box11982_1_gram30_checked : box11982_1_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram30_run (by decide +kernel)

private def box11982_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram29_right.bind (run row11982Orientation.signs 19 0xa194a98391727230a130213092b63276978576859385a085a875a3759375a075807387537053))).map Grid.toRows)
private def box11982_1_gram31_run0 : Option (Grid 12) := box11982_1_gram31_run0Rows.map Grid.ofRows
private theorem box11982_1_gram31_run0_eq : (box11982_1_gram29_right.bind (run row11982Orientation.signs 19 0xa194a98391727230a130213092b63276978576859385a085a875a3759375a075807387537053)) = box11982_1_gram31_run0 := by decide +kernel

private theorem box11982_1_gram31_run : box11982_1_gram29_right.bind (run row11982Orientation.signs 19 0xa194a98391727230a130213092b63276978576859385a085a875a3759375a075807387537053) = box11982_1_gram31_run0 :=
  box11982_1_gram31_run0_eq

def box11982_1_gram31 : Tree 12 := .close 19 0xa194a98391727230a130213092b63276978576859385a085a875a3759375a075807387537053
private theorem box11982_1_gram31_checked : box11982_1_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram31_run (by decide +kernel)

def box11982_1_gram29 : Tree 12 := .split 1 0x9085 3 5 (-105030028312282) box11982_1_gram30 box11982_1_gram31
private theorem box11982_1_gram29_checked : box11982_1_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box11982_1_gram29_run box11982_1_gram29_left_eq box11982_1_gram29_right_eq box11982_1_gram30_checked box11982_1_gram31_checked

def box11982_1_gram27 : Tree 12 := .split 5 0xb2637085a875b3758753 0 5 (38411486819982) box11982_1_gram28 box11982_1_gram29
private theorem box11982_1_gram27_checked : box11982_1_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram26_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram27_run box11982_1_gram27_left_eq box11982_1_gram27_right_eq box11982_1_gram28_checked box11982_1_gram29_checked

private def box11982_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram26_right.bind (run row11982Orientation.signs 27 0x105351925362953292715021215051302130321065b96398219796879287978692768276978576859385937565836573517387539653))).map Grid.toRows)
private def box11982_1_gram32_run0 : Option (Grid 12) := box11982_1_gram32_run0Rows.map Grid.ofRows
private theorem box11982_1_gram32_run0_eq : (box11982_1_gram26_right.bind (run row11982Orientation.signs 27 0x105351925362953292715021215051302130321065b96398219796879287978692768276978576859385937565836573517387539653)) = box11982_1_gram32_run0 := by decide +kernel

private theorem box11982_1_gram32_run : box11982_1_gram26_right.bind (run row11982Orientation.signs 27 0x105351925362953292715021215051302130321065b96398219796879287978692768276978576859385937565836573517387539653) = box11982_1_gram32_run0 :=
  box11982_1_gram32_run0_eq

def box11982_1_gram32 : Tree 12 := .close 27 0x105351925362953292715021215051302130321065b96398219796879287978692768276978576859385937565836573517387539653
private theorem box11982_1_gram32_checked : box11982_1_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram26_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram32_run (by decide +kernel)

def box11982_1_gram26 : Tree 12 := .split 6 0x512021303270706260327085 3 5 (-85130682984262) box11982_1_gram27 box11982_1_gram32
private theorem box11982_1_gram26_checked : box11982_1_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram25_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram26_run box11982_1_gram26_left_eq box11982_1_gram26_right_eq box11982_1_gram27_checked box11982_1_gram32_checked

private theorem box11982_1_gram33_run : box11982_1_gram25_right.bind (run row11982Orientation.signs 0 0x0) = box11982_1_gram25_right :=
  run_from_zero row11982Orientation.signs 0 box11982_1_gram25_right

private def box11982_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram25_right 0 0 3 5 (-85130682984262) false).map Grid.toRows)
private def box11982_1_gram33_left : Option (Grid 12) := box11982_1_gram33_leftRows.map Grid.ofRows
private theorem box11982_1_gram33_left_eq : splitChild? row11982Orientation.signs box11982_1_gram25_right 0 0 3 5 (-85130682984262) false = box11982_1_gram33_left := by decide +kernel

private def box11982_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram25_right 0 0 3 5 (-85130682984262) true).map Grid.toRows)
private def box11982_1_gram33_right : Option (Grid 12) := box11982_1_gram33_rightRows.map Grid.ofRows
private theorem box11982_1_gram33_right_eq : splitChild? row11982Orientation.signs box11982_1_gram25_right 0 0 3 5 (-85130682984262) true = box11982_1_gram33_right := by decide +kernel

private def box11982_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram33_left.bind (run row11982Orientation.signs 4 0xb2639687b3758753))).map Grid.toRows)
private def box11982_1_gram34_run0 : Option (Grid 12) := box11982_1_gram34_run0Rows.map Grid.ofRows
private theorem box11982_1_gram34_run0_eq : (box11982_1_gram33_left.bind (run row11982Orientation.signs 4 0xb2639687b3758753)) = box11982_1_gram34_run0 := by decide +kernel

private theorem box11982_1_gram34_run : box11982_1_gram33_left.bind (run row11982Orientation.signs 4 0xb2639687b3758753) = box11982_1_gram34_run0 :=
  box11982_1_gram34_run0_eq

private def box11982_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram34_run0 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box11982_1_gram34_left : Option (Grid 12) := box11982_1_gram34_leftRows.map Grid.ofRows
private theorem box11982_1_gram34_left_eq : splitChild? row11982Orientation.signs box11982_1_gram34_run0 0 0 0 5 (85872992000666) false = box11982_1_gram34_left := by decide +kernel

private def box11982_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram34_run0 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box11982_1_gram34_right : Option (Grid 12) := box11982_1_gram34_rightRows.map Grid.ofRows
private theorem box11982_1_gram34_right_eq : splitChild? row11982Orientation.signs box11982_1_gram34_run0 0 0 0 5 (85872992000666) true = box11982_1_gram34_right := by decide +kernel

private def box11982_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram34_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_1_gram35_run0 : Option (Grid 12) := box11982_1_gram35_run0Rows.map Grid.ofRows
private theorem box11982_1_gram35_run0_eq : (box11982_1_gram34_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_1_gram35_run0 := by decide +kernel

private theorem box11982_1_gram35_run : box11982_1_gram34_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_1_gram35_run0 :=
  box11982_1_gram35_run0_eq

private def box11982_1_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram35_run0 0 0 3 5 (-105030028312282) false).map Grid.toRows)
private def box11982_1_gram35_left : Option (Grid 12) := box11982_1_gram35_leftRows.map Grid.ofRows
private theorem box11982_1_gram35_left_eq : splitChild? row11982Orientation.signs box11982_1_gram35_run0 0 0 3 5 (-105030028312282) false = box11982_1_gram35_left := by decide +kernel

private def box11982_1_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram35_run0 0 0 3 5 (-105030028312282) true).map Grid.toRows)
private def box11982_1_gram35_right : Option (Grid 12) := box11982_1_gram35_rightRows.map Grid.ofRows
private theorem box11982_1_gram35_right_eq : splitChild? row11982Orientation.signs box11982_1_gram35_run0 0 0 3 5 (-105030028312282) true = box11982_1_gram35_right := by decide +kernel

private def box11982_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram35_left.bind (run row11982Orientation.signs 25 0x97319721932121303210219792b692b591a4a983a183b2639172817092b6b276978593857085a875b375a375875376323250))).map Grid.toRows)
private def box11982_1_gram36_run0 : Option (Grid 12) := box11982_1_gram36_run0Rows.map Grid.ofRows
private theorem box11982_1_gram36_run0_eq : (box11982_1_gram35_left.bind (run row11982Orientation.signs 25 0x97319721932121303210219792b692b591a4a983a183b2639172817092b6b276978593857085a875b375a375875376323250)) = box11982_1_gram36_run0 := by decide +kernel

private theorem box11982_1_gram36_run : box11982_1_gram35_left.bind (run row11982Orientation.signs 25 0x97319721932121303210219792b692b591a4a983a183b2639172817092b6b276978593857085a875b375a375875376323250) = box11982_1_gram36_run0 :=
  box11982_1_gram36_run0_eq

def box11982_1_gram36 : Tree 12 := .close 25 0x97319721932121303210219792b692b591a4a983a183b2639172817092b6b276978593857085a875b375a375875376323250
private theorem box11982_1_gram36_checked : box11982_1_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram35_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram36_run (by decide +kernel)

private def box11982_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram35_right.bind (run row11982Orientation.signs 24 0xa15051a75197a07591a4a194a983a173a05370539172213092b6b27632769785768593857085a875a375937551738753))).map Grid.toRows)
private def box11982_1_gram37_run0 : Option (Grid 12) := box11982_1_gram37_run0Rows.map Grid.ofRows
private theorem box11982_1_gram37_run0_eq : (box11982_1_gram35_right.bind (run row11982Orientation.signs 24 0xa15051a75197a07591a4a194a983a173a05370539172213092b6b27632769785768593857085a875a375937551738753)) = box11982_1_gram37_run0 := by decide +kernel

private theorem box11982_1_gram37_run : box11982_1_gram35_right.bind (run row11982Orientation.signs 24 0xa15051a75197a07591a4a194a983a173a05370539172213092b6b27632769785768593857085a875a375937551738753) = box11982_1_gram37_run0 :=
  box11982_1_gram37_run0_eq

def box11982_1_gram37 : Tree 12 := .close 24 0xa15051a75197a07591a4a194a983a173a05370539172213092b6b27632769785768593857085a875a375937551738753
private theorem box11982_1_gram37_checked : box11982_1_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram35_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram37_run (by decide +kernel)

def box11982_1_gram35 : Tree 12 := .split 1 0x5130 3 5 (-105030028312282) box11982_1_gram36 box11982_1_gram37
private theorem box11982_1_gram35_checked : box11982_1_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram34_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram35_run box11982_1_gram35_left_eq box11982_1_gram35_right_eq box11982_1_gram36_checked box11982_1_gram37_checked

private def box11982_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram34_right.bind (run row11982Orientation.signs 3 0x613060526580))).map Grid.toRows)
private def box11982_1_gram38_run0 : Option (Grid 12) := box11982_1_gram38_run0Rows.map Grid.ofRows
private theorem box11982_1_gram38_run0_eq : (box11982_1_gram34_right.bind (run row11982Orientation.signs 3 0x613060526580)) = box11982_1_gram38_run0 := by decide +kernel

private theorem box11982_1_gram38_run : box11982_1_gram34_right.bind (run row11982Orientation.signs 3 0x613060526580) = box11982_1_gram38_run0 :=
  box11982_1_gram38_run0_eq

private def box11982_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram38_run0 0 0 3 5 (-105030028312282) false).map Grid.toRows)
private def box11982_1_gram38_left : Option (Grid 12) := box11982_1_gram38_leftRows.map Grid.ofRows
private theorem box11982_1_gram38_left_eq : splitChild? row11982Orientation.signs box11982_1_gram38_run0 0 0 3 5 (-105030028312282) false = box11982_1_gram38_left := by decide +kernel

private def box11982_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram38_run0 0 0 3 5 (-105030028312282) true).map Grid.toRows)
private def box11982_1_gram38_right : Option (Grid 12) := box11982_1_gram38_rightRows.map Grid.ofRows
private theorem box11982_1_gram38_right_eq : splitChild? row11982Orientation.signs box11982_1_gram38_run0 0 0 3 5 (-105030028312282) true = box11982_1_gram38_right := by decide +kernel

private def box11982_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram38_left.bind (run row11982Orientation.signs 22 0x61986197819591a451a4a194a983a1837183518391728170968792b697859385a875a3758753705376323250))).map Grid.toRows)
private def box11982_1_gram39_run0 : Option (Grid 12) := box11982_1_gram39_run0Rows.map Grid.ofRows
private theorem box11982_1_gram39_run0_eq : (box11982_1_gram38_left.bind (run row11982Orientation.signs 22 0x61986197819591a451a4a194a983a1837183518391728170968792b697859385a875a3758753705376323250)) = box11982_1_gram39_run0 := by decide +kernel

private theorem box11982_1_gram39_run : box11982_1_gram38_left.bind (run row11982Orientation.signs 22 0x61986197819591a451a4a194a983a1837183518391728170968792b697859385a875a3758753705376323250) = box11982_1_gram39_run0 :=
  box11982_1_gram39_run0_eq

def box11982_1_gram39 : Tree 12 := .close 22 0x61986197819591a451a4a194a983a1837183518391728170968792b697859385a875a3758753705376323250
private theorem box11982_1_gram39_checked : box11982_1_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram39_run (by decide +kernel)

private def box11982_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram38_right.bind (run row11982Orientation.signs 18 0xa194a983a18391728170213092b6b2763276978576859385a875a3759375658387537053))).map Grid.toRows)
private def box11982_1_gram40_run0 : Option (Grid 12) := box11982_1_gram40_run0Rows.map Grid.ofRows
private theorem box11982_1_gram40_run0_eq : (box11982_1_gram38_right.bind (run row11982Orientation.signs 18 0xa194a983a18391728170213092b6b2763276978576859385a875a3759375658387537053)) = box11982_1_gram40_run0 := by decide +kernel

private theorem box11982_1_gram40_run : box11982_1_gram38_right.bind (run row11982Orientation.signs 18 0xa194a983a18391728170213092b6b2763276978576859385a875a3759375658387537053) = box11982_1_gram40_run0 :=
  box11982_1_gram40_run0_eq

def box11982_1_gram40 : Tree 12 := .close 18 0xa194a983a18391728170213092b6b2763276978576859385a875a3759375658387537053
private theorem box11982_1_gram40_checked : box11982_1_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram40_run (by decide +kernel)

def box11982_1_gram38 : Tree 12 := .split 3 0x613060526580 3 5 (-105030028312282) box11982_1_gram39 box11982_1_gram40
private theorem box11982_1_gram38_checked : box11982_1_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram34_right = true :=
  Tree.checkToFrom_split_eq box11982_1_gram38_run box11982_1_gram38_left_eq box11982_1_gram38_right_eq box11982_1_gram39_checked box11982_1_gram40_checked

def box11982_1_gram34 : Tree 12 := .split 4 0xb2639687b3758753 0 5 (85872992000666) box11982_1_gram35 box11982_1_gram38
private theorem box11982_1_gram34_checked : box11982_1_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram33_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram34_run box11982_1_gram34_left_eq box11982_1_gram34_right_eq box11982_1_gram35_checked box11982_1_gram38_checked

private def box11982_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram33_right.bind (run row11982Orientation.signs 20 0x8653536263526532321065b963982197968792879786927682769785768593859375658365738753))).map Grid.toRows)
private def box11982_1_gram41_run0 : Option (Grid 12) := box11982_1_gram41_run0Rows.map Grid.ofRows
private theorem box11982_1_gram41_run0_eq : (box11982_1_gram33_right.bind (run row11982Orientation.signs 20 0x8653536263526532321065b963982197968792879786927682769785768593859375658365738753)) = box11982_1_gram41_run0 := by decide +kernel

private theorem box11982_1_gram41_run : box11982_1_gram33_right.bind (run row11982Orientation.signs 20 0x8653536263526532321065b963982197968792879786927682769785768593859375658365738753) = box11982_1_gram41_run0 :=
  box11982_1_gram41_run0_eq

def box11982_1_gram41 : Tree 12 := .close 20 0x8653536263526532321065b963982197968792879786927682769785768593859375658365738753
private theorem box11982_1_gram41_checked : box11982_1_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram41_run (by decide +kernel)

def box11982_1_gram33 : Tree 12 := .split 0 0x0 3 5 (-85130682984262) box11982_1_gram34 box11982_1_gram41
private theorem box11982_1_gram33_checked : box11982_1_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram25_right = true :=
  Tree.checkToFrom_split_eq box11982_1_gram33_run box11982_1_gram33_left_eq box11982_1_gram33_right_eq box11982_1_gram34_checked box11982_1_gram41_checked

def box11982_1_gram25 : Tree 12 := .split 4 0x92b6968765738753 0 5 (62142239410324) box11982_1_gram26 box11982_1_gram33
private theorem box11982_1_gram25_checked : box11982_1_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_1_gram25_run box11982_1_gram25_left_eq box11982_1_gram25_right_eq box11982_1_gram26_checked box11982_1_gram33_checked

def box11982_1_gram1 : Tree 12 := .split 6 0xb27621303276763232767632 3 5 (-124929373640301) box11982_1_gram2 box11982_1_gram25
private theorem box11982_1_gram1_checked : box11982_1_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_1_gram1_run box11982_1_gram1_left_eq box11982_1_gram1_right_eq box11982_1_gram2_checked box11982_1_gram25_checked

private def box11982_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750))).map Grid.toRows)
private def box11982_1_gram42_run0 : Option (Grid 12) := box11982_1_gram42_run0Rows.map Grid.ofRows
private theorem box11982_1_gram42_run0_eq : (box11982_1_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750)) = box11982_1_gram42_run0 := by decide +kernel

private theorem box11982_1_gram42_run : box11982_1_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750) = box11982_1_gram42_run0 :=
  box11982_1_gram42_run0_eq

private def box11982_1_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram42_run0 0 0 3 5 (-105047770124529) false).map Grid.toRows)
private def box11982_1_gram42_left : Option (Grid 12) := box11982_1_gram42_leftRows.map Grid.ofRows
private theorem box11982_1_gram42_left_eq : splitChild? row11982Orientation.signs box11982_1_gram42_run0 0 0 3 5 (-105047770124529) false = box11982_1_gram42_left := by decide +kernel

private def box11982_1_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_1_gram42_run0 0 0 3 5 (-105047770124529) true).map Grid.toRows)
private def box11982_1_gram42_right : Option (Grid 12) := box11982_1_gram42_rightRows.map Grid.ofRows
private theorem box11982_1_gram42_right_eq : splitChild? row11982Orientation.signs box11982_1_gram42_run0 0 0 3 5 (-105047770124529) true = box11982_1_gram42_right := by decide +kernel

private def box11982_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram42_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_1_gram43_run0 : Option (Grid 12) := box11982_1_gram43_run0Rows.map Grid.ofRows
private theorem box11982_1_gram43_run0_eq : (box11982_1_gram42_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_1_gram43_run0 := by decide +kernel

private theorem box11982_1_gram43_run : box11982_1_gram42_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_1_gram43_run0 :=
  box11982_1_gram43_run0_eq

def box11982_1_gram43 : Tree 12 := .close 1 0x5130
private theorem box11982_1_gram43_checked : box11982_1_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram42_left = true :=
  Tree.checkToFrom_close_eq box11982_1_gram43_run (by decide +kernel)

private def box11982_1_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_1_gram42_right.bind (run row11982Orientation.signs 18 0x3160631061986197968791a4a183a9539172213092b6b276327697857685938593758753))).map Grid.toRows)
private def box11982_1_gram44_run0 : Option (Grid 12) := box11982_1_gram44_run0Rows.map Grid.ofRows
private theorem box11982_1_gram44_run0_eq : (box11982_1_gram42_right.bind (run row11982Orientation.signs 18 0x3160631061986197968791a4a183a9539172213092b6b276327697857685938593758753)) = box11982_1_gram44_run0 := by decide +kernel

private theorem box11982_1_gram44_run : box11982_1_gram42_right.bind (run row11982Orientation.signs 18 0x3160631061986197968791a4a183a9539172213092b6b276327697857685938593758753) = box11982_1_gram44_run0 :=
  box11982_1_gram44_run0_eq

def box11982_1_gram44 : Tree 12 := .close 18 0x3160631061986197968791a4a183a9539172213092b6b276327697857685938593758753
private theorem box11982_1_gram44_checked : box11982_1_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram42_right = true :=
  Tree.checkToFrom_close_eq box11982_1_gram44_run (by decide +kernel)

def box11982_1_gram42 : Tree 12 := .split 6 0x816361309687605265808750 3 5 (-105047770124529) box11982_1_gram43 box11982_1_gram44
private theorem box11982_1_gram42_checked : box11982_1_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box11982_1_gram42_run box11982_1_gram42_left_eq box11982_1_gram42_right_eq box11982_1_gram43_checked box11982_1_gram44_checked

def box11982_1_gram0 : Tree 12 := .split 5 0x53a892b5b26340313270 0 5 (109603744591009) box11982_1_gram1 box11982_1_gram42
private theorem box11982_1_gram0_checked : box11982_1_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_1_start = true :=
  Tree.checkToFrom_split_eq box11982_1_gram0_run box11982_1_gram0_left_eq box11982_1_gram0_right_eq box11982_1_gram1_checked box11982_1_gram42_checked

def box11982_1 : CoherenceTree 12 := .box box11982_1_gram0

theorem box11982_1_checked : box11982_1.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11982_1_gram0)
    box11982_1_start_eq box11982_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
