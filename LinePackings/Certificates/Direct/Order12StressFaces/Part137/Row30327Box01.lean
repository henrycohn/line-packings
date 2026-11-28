module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30327_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30327_1_start : Option (Grid 12) := box30327_1_startRows.map Grid.ofRows
private theorem box30327_1_start_eq : (some (angleStart row30327Pattern row30327Cuts (204157319045446, 204526754952379))) = box30327_1_start := by decide +kernel

private def box30327_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_start.bind (run row30327Orientation.signs 8 0x218553b8a3b781b582a542a571a465a2))).map Grid.toRows)
private def box30327_1_gram0_run0 : Option (Grid 12) := box30327_1_gram0_run0Rows.map Grid.ofRows
private theorem box30327_1_gram0_run0_eq : (box30327_1_start.bind (run row30327Orientation.signs 8 0x218553b8a3b781b582a542a571a465a2)) = box30327_1_gram0_run0 := by decide +kernel

private theorem box30327_1_gram0_run : box30327_1_start.bind (run row30327Orientation.signs 8 0x218553b8a3b781b582a542a571a465a2) = box30327_1_gram0_run0 :=
  box30327_1_gram0_run0_eq

private def box30327_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram0_run0 0 0 0 5 (109603744591009) false).map Grid.toRows)
private def box30327_1_gram0_left : Option (Grid 12) := box30327_1_gram0_leftRows.map Grid.ofRows
private theorem box30327_1_gram0_left_eq : splitChild? row30327Orientation.signs box30327_1_gram0_run0 0 0 0 5 (109603744591009) false = box30327_1_gram0_left := by decide +kernel

private def box30327_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram0_run0 0 0 0 5 (109603744591009) true).map Grid.toRows)
private def box30327_1_gram0_right : Option (Grid 12) := box30327_1_gram0_rightRows.map Grid.ofRows
private theorem box30327_1_gram0_right_eq : splitChild? row30327Orientation.signs box30327_1_gram0_run0 0 0 0 5 (109603744591009) true = box30327_1_gram0_right := by decide +kernel

private def box30327_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram0_left.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_1_gram1_run0 : Option (Grid 12) := box30327_1_gram1_run0Rows.map Grid.ofRows
private theorem box30327_1_gram1_run0_eq : (box30327_1_gram0_left.bind (run row30327Orientation.signs 1 0x2150)) = box30327_1_gram1_run0 := by decide +kernel

private theorem box30327_1_gram1_run : box30327_1_gram0_left.bind (run row30327Orientation.signs 1 0x2150) = box30327_1_gram1_run0 :=
  box30327_1_gram1_run0_eq

private def box30327_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram1_run0 0 0 0 8 (109603744591009) false).map Grid.toRows)
private def box30327_1_gram1_left : Option (Grid 12) := box30327_1_gram1_leftRows.map Grid.ofRows
private theorem box30327_1_gram1_left_eq : splitChild? row30327Orientation.signs box30327_1_gram1_run0 0 0 0 8 (109603744591009) false = box30327_1_gram1_left := by decide +kernel

private def box30327_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram1_run0 0 0 0 8 (109603744591009) true).map Grid.toRows)
private def box30327_1_gram1_right : Option (Grid 12) := box30327_1_gram1_rightRows.map Grid.ofRows
private theorem box30327_1_gram1_right_eq : splitChild? row30327Orientation.signs box30327_1_gram1_run0 0 0 0 8 (109603744591009) true = box30327_1_gram1_right := by decide +kernel

private def box30327_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram1_left.bind (run row30327Orientation.signs 8 0x82535382823053203210318081208210))).map Grid.toRows)
private def box30327_1_gram2_run0 : Option (Grid 12) := box30327_1_gram2_run0Rows.map Grid.ofRows
private theorem box30327_1_gram2_run0_eq : (box30327_1_gram1_left.bind (run row30327Orientation.signs 8 0x82535382823053203210318081208210)) = box30327_1_gram2_run0 := by decide +kernel

private theorem box30327_1_gram2_run : box30327_1_gram1_left.bind (run row30327Orientation.signs 8 0x82535382823053203210318081208210) = box30327_1_gram2_run0 :=
  box30327_1_gram2_run0_eq

def box30327_1_gram2 : Tree 12 := .close 8 0x82535382823053203210318081208210
private theorem box30327_1_gram2_checked : box30327_1_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_1_gram2_run (by decide +kernel)

private theorem box30327_1_gram3_run : box30327_1_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_1_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_1_gram1_right

private def box30327_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram1_right 0 0 0 8 (157065249771694) false).map Grid.toRows)
private def box30327_1_gram3_left : Option (Grid 12) := box30327_1_gram3_leftRows.map Grid.ofRows
private theorem box30327_1_gram3_left_eq : splitChild? row30327Orientation.signs box30327_1_gram1_right 0 0 0 8 (157065249771694) false = box30327_1_gram3_left := by decide +kernel

private def box30327_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram1_right 0 0 0 8 (157065249771694) true).map Grid.toRows)
private def box30327_1_gram3_right : Option (Grid 12) := box30327_1_gram3_rightRows.map Grid.ofRows
private theorem box30327_1_gram3_right_eq : splitChild? row30327Orientation.signs box30327_1_gram1_right 0 0 0 8 (157065249771694) true = box30327_1_gram3_right := by decide +kernel

private def box30327_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram3_left.bind (run row30327Orientation.signs 6 0x805353805310508231808210))).map Grid.toRows)
private def box30327_1_gram4_run0 : Option (Grid 12) := box30327_1_gram4_run0Rows.map Grid.ofRows
private theorem box30327_1_gram4_run0_eq : (box30327_1_gram3_left.bind (run row30327Orientation.signs 6 0x805353805310508231808210)) = box30327_1_gram4_run0 := by decide +kernel

private theorem box30327_1_gram4_run : box30327_1_gram3_left.bind (run row30327Orientation.signs 6 0x805353805310508231808210) = box30327_1_gram4_run0 :=
  box30327_1_gram4_run0_eq

def box30327_1_gram4 : Tree 12 := .close 6 0x805353805310508231808210
private theorem box30327_1_gram4_checked : box30327_1_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_1_gram4_run (by decide +kernel)

private def box30327_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram3_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_1_gram5_run0 : Option (Grid 12) := box30327_1_gram5_run0Rows.map Grid.ofRows
private theorem box30327_1_gram5_run0_eq : (box30327_1_gram3_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_1_gram5_run0 := by decide +kernel

private theorem box30327_1_gram5_run : box30327_1_gram3_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_1_gram5_run0 :=
  box30327_1_gram5_run0_eq

private def box30327_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram5_run0 0 0 0 5 (62142239410324) false).map Grid.toRows)
private def box30327_1_gram5_left : Option (Grid 12) := box30327_1_gram5_leftRows.map Grid.ofRows
private theorem box30327_1_gram5_left_eq : splitChild? row30327Orientation.signs box30327_1_gram5_run0 0 0 0 5 (62142239410324) false = box30327_1_gram5_left := by decide +kernel

private def box30327_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram5_run0 0 0 0 5 (62142239410324) true).map Grid.toRows)
private def box30327_1_gram5_right : Option (Grid 12) := box30327_1_gram5_rightRows.map Grid.ofRows
private theorem box30327_1_gram5_right_eq : splitChild? row30327Orientation.signs box30327_1_gram5_run0 0 0 0 5 (62142239410324) true = box30327_1_gram5_right := by decide +kernel

private def box30327_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram5_left.bind (run row30327Orientation.signs 2 0x85305310))).map Grid.toRows)
private def box30327_1_gram6_run0 : Option (Grid 12) := box30327_1_gram6_run0Rows.map Grid.ofRows
private theorem box30327_1_gram6_run0_eq : (box30327_1_gram5_left.bind (run row30327Orientation.signs 2 0x85305310)) = box30327_1_gram6_run0 := by decide +kernel

private theorem box30327_1_gram6_run : box30327_1_gram5_left.bind (run row30327Orientation.signs 2 0x85305310) = box30327_1_gram6_run0 :=
  box30327_1_gram6_run0_eq

def box30327_1_gram6 : Tree 12 := .close 2 0x85305310
private theorem box30327_1_gram6_checked : box30327_1_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_1_gram6_run (by decide +kernel)

private theorem box30327_1_gram7_run : box30327_1_gram5_right.bind (run row30327Orientation.signs 0 0x0) = box30327_1_gram5_right :=
  run_from_zero row30327Orientation.signs 0 box30327_1_gram5_right

private def box30327_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram5_right 0 0 0 5 (85872992000666) false).map Grid.toRows)
private def box30327_1_gram7_left : Option (Grid 12) := box30327_1_gram7_leftRows.map Grid.ofRows
private theorem box30327_1_gram7_left_eq : splitChild? row30327Orientation.signs box30327_1_gram5_right 0 0 0 5 (85872992000666) false = box30327_1_gram7_left := by decide +kernel

private def box30327_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram5_right 0 0 0 5 (85872992000666) true).map Grid.toRows)
private def box30327_1_gram7_right : Option (Grid 12) := box30327_1_gram7_rightRows.map Grid.ofRows
private theorem box30327_1_gram7_right_eq : splitChild? row30327Orientation.signs box30327_1_gram5_right 0 0 0 5 (85872992000666) true = box30327_1_gram7_right := by decide +kernel

private def box30327_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram7_left.bind (run row30327Orientation.signs 3 0x805353805310))).map Grid.toRows)
private def box30327_1_gram8_run0 : Option (Grid 12) := box30327_1_gram8_run0Rows.map Grid.ofRows
private theorem box30327_1_gram8_run0_eq : (box30327_1_gram7_left.bind (run row30327Orientation.signs 3 0x805353805310)) = box30327_1_gram8_run0 := by decide +kernel

private theorem box30327_1_gram8_run : box30327_1_gram7_left.bind (run row30327Orientation.signs 3 0x805353805310) = box30327_1_gram8_run0 :=
  box30327_1_gram8_run0_eq

def box30327_1_gram8 : Tree 12 := .close 3 0x805353805310
private theorem box30327_1_gram8_checked : box30327_1_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_1_gram8_run (by decide +kernel)

private def box30327_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150))).map Grid.toRows)
private def box30327_1_gram9_run0 : Option (Grid 12) := box30327_1_gram9_run0Rows.map Grid.ofRows
private theorem box30327_1_gram9_run0_eq : (box30327_1_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150)) = box30327_1_gram9_run0 := by decide +kernel

private theorem box30327_1_gram9_run : box30327_1_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150) = box30327_1_gram9_run0 :=
  box30327_1_gram9_run0_eq

private def box30327_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram9_run0 0 0 0 8 (180796002362036) false).map Grid.toRows)
private def box30327_1_gram9_left : Option (Grid 12) := box30327_1_gram9_leftRows.map Grid.ofRows
private theorem box30327_1_gram9_left_eq : splitChild? row30327Orientation.signs box30327_1_gram9_run0 0 0 0 8 (180796002362036) false = box30327_1_gram9_left := by decide +kernel

private def box30327_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram9_run0 0 0 0 8 (180796002362036) true).map Grid.toRows)
private def box30327_1_gram9_right : Option (Grid 12) := box30327_1_gram9_rightRows.map Grid.ofRows
private theorem box30327_1_gram9_right_eq : splitChild? row30327Orientation.signs box30327_1_gram9_run0 0 0 0 8 (180796002362036) true = box30327_1_gram9_right := by decide +kernel

private def box30327_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram9_left.bind (run row30327Orientation.signs 3 0x325153803180))).map Grid.toRows)
private def box30327_1_gram10_run0 : Option (Grid 12) := box30327_1_gram10_run0Rows.map Grid.ofRows
private theorem box30327_1_gram10_run0_eq : (box30327_1_gram9_left.bind (run row30327Orientation.signs 3 0x325153803180)) = box30327_1_gram10_run0 := by decide +kernel

private theorem box30327_1_gram10_run : box30327_1_gram9_left.bind (run row30327Orientation.signs 3 0x325153803180) = box30327_1_gram10_run0 :=
  box30327_1_gram10_run0_eq

def box30327_1_gram10 : Tree 12 := .close 3 0x325153803180
private theorem box30327_1_gram10_checked : box30327_1_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box30327_1_gram10_run (by decide +kernel)

private def box30327_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram9_right.bind (run row30327Orientation.signs 4 0x3251538031808130))).map Grid.toRows)
private def box30327_1_gram11_run0 : Option (Grid 12) := box30327_1_gram11_run0Rows.map Grid.ofRows
private theorem box30327_1_gram11_run0_eq : (box30327_1_gram9_right.bind (run row30327Orientation.signs 4 0x3251538031808130)) = box30327_1_gram11_run0 := by decide +kernel

private theorem box30327_1_gram11_run : box30327_1_gram9_right.bind (run row30327Orientation.signs 4 0x3251538031808130) = box30327_1_gram11_run0 :=
  box30327_1_gram11_run0_eq

def box30327_1_gram11 : Tree 12 := .close 4 0x3251538031808130
private theorem box30327_1_gram11_checked : box30327_1_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box30327_1_gram11_run (by decide +kernel)

def box30327_1_gram9 : Tree 12 := .split 3 0x532032102150 0 8 (180796002362036) box30327_1_gram10 box30327_1_gram11
private theorem box30327_1_gram9_checked : box30327_1_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box30327_1_gram9_run box30327_1_gram9_left_eq box30327_1_gram9_right_eq box30327_1_gram10_checked box30327_1_gram11_checked

def box30327_1_gram7 : Tree 12 := .split 0 0x0 0 5 (85872992000666) box30327_1_gram8 box30327_1_gram9
private theorem box30327_1_gram7_checked : box30327_1_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_1_gram7_run box30327_1_gram7_left_eq box30327_1_gram7_right_eq box30327_1_gram8_checked box30327_1_gram9_checked

def box30327_1_gram5 : Tree 12 := .split 2 0x31808130 0 5 (62142239410324) box30327_1_gram6 box30327_1_gram7
private theorem box30327_1_gram5_checked : box30327_1_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_1_gram5_run box30327_1_gram5_left_eq box30327_1_gram5_right_eq box30327_1_gram6_checked box30327_1_gram7_checked

def box30327_1_gram3 : Tree 12 := .split 0 0x0 0 8 (157065249771694) box30327_1_gram4 box30327_1_gram5
private theorem box30327_1_gram3_checked : box30327_1_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_1_gram3_run box30327_1_gram3_left_eq box30327_1_gram3_right_eq box30327_1_gram4_checked box30327_1_gram5_checked

def box30327_1_gram1 : Tree 12 := .split 1 0x2150 0 8 (109603744591009) box30327_1_gram2 box30327_1_gram3
private theorem box30327_1_gram1_checked : box30327_1_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_1_gram1_run box30327_1_gram1_left_eq box30327_1_gram1_right_eq box30327_1_gram2_checked box30327_1_gram3_checked

private def box30327_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram0_right.bind (run row30327Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30327_1_gram12_run0 : Option (Grid 12) := box30327_1_gram12_run0Rows.map Grid.ofRows
private theorem box30327_1_gram12_run0_eq : (box30327_1_gram0_right.bind (run row30327Orientation.signs 1 0x4051)) = box30327_1_gram12_run0 := by decide +kernel

private theorem box30327_1_gram12_run : box30327_1_gram0_right.bind (run row30327Orientation.signs 1 0x4051) = box30327_1_gram12_run0 :=
  box30327_1_gram12_run0_eq

private def box30327_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram12_run0 0 0 0 8 (109603744591009) false).map Grid.toRows)
private def box30327_1_gram12_left : Option (Grid 12) := box30327_1_gram12_leftRows.map Grid.ofRows
private theorem box30327_1_gram12_left_eq : splitChild? row30327Orientation.signs box30327_1_gram12_run0 0 0 0 8 (109603744591009) false = box30327_1_gram12_left := by decide +kernel

private def box30327_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram12_run0 0 0 0 8 (109603744591009) true).map Grid.toRows)
private def box30327_1_gram12_right : Option (Grid 12) := box30327_1_gram12_rightRows.map Grid.ofRows
private theorem box30327_1_gram12_right_eq : splitChild? row30327Orientation.signs box30327_1_gram12_run0 0 0 0 8 (109603744591009) true = box30327_1_gram12_right := by decide +kernel

private theorem box30327_1_gram13_run : box30327_1_gram12_left.bind (run row30327Orientation.signs 0 0x0) = box30327_1_gram12_left :=
  run_from_zero row30327Orientation.signs 0 box30327_1_gram12_left

private def box30327_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram12_left 0 0 0 5 (157065249771694) false).map Grid.toRows)
private def box30327_1_gram13_left : Option (Grid 12) := box30327_1_gram13_leftRows.map Grid.ofRows
private theorem box30327_1_gram13_left_eq : splitChild? row30327Orientation.signs box30327_1_gram12_left 0 0 0 5 (157065249771694) false = box30327_1_gram13_left := by decide +kernel

private def box30327_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram12_left 0 0 0 5 (157065249771694) true).map Grid.toRows)
private def box30327_1_gram13_right : Option (Grid 12) := box30327_1_gram13_rightRows.map Grid.ofRows
private theorem box30327_1_gram13_right_eq : splitChild? row30327Orientation.signs box30327_1_gram12_left 0 0 0 5 (157065249771694) true = box30327_1_gram13_right := by decide +kernel

private def box30327_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram13_left.bind (run row30327Orientation.signs 3 0x805282102150))).map Grid.toRows)
private def box30327_1_gram14_run0 : Option (Grid 12) := box30327_1_gram14_run0Rows.map Grid.ofRows
private theorem box30327_1_gram14_run0_eq : (box30327_1_gram13_left.bind (run row30327Orientation.signs 3 0x805282102150)) = box30327_1_gram14_run0 := by decide +kernel

private theorem box30327_1_gram14_run : box30327_1_gram13_left.bind (run row30327Orientation.signs 3 0x805282102150) = box30327_1_gram14_run0 :=
  box30327_1_gram14_run0_eq

def box30327_1_gram14 : Tree 12 := .close 3 0x805282102150
private theorem box30327_1_gram14_checked : box30327_1_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_1_gram14_run (by decide +kernel)

private def box30327_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram13_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_1_gram15_run0 : Option (Grid 12) := box30327_1_gram15_run0Rows.map Grid.ofRows
private theorem box30327_1_gram15_run0_eq : (box30327_1_gram13_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_1_gram15_run0 := by decide +kernel

private theorem box30327_1_gram15_run : box30327_1_gram13_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_1_gram15_run0 :=
  box30327_1_gram15_run0_eq

private def box30327_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram15_run0 0 0 0 8 (62142239410324) false).map Grid.toRows)
private def box30327_1_gram15_left : Option (Grid 12) := box30327_1_gram15_leftRows.map Grid.ofRows
private theorem box30327_1_gram15_left_eq : splitChild? row30327Orientation.signs box30327_1_gram15_run0 0 0 0 8 (62142239410324) false = box30327_1_gram15_left := by decide +kernel

private def box30327_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram15_run0 0 0 0 8 (62142239410324) true).map Grid.toRows)
private def box30327_1_gram15_right : Option (Grid 12) := box30327_1_gram15_rightRows.map Grid.ofRows
private theorem box30327_1_gram15_right_eq : splitChild? row30327Orientation.signs box30327_1_gram15_run0 0 0 0 8 (62142239410324) true = box30327_1_gram15_right := by decide +kernel

private def box30327_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram15_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_1_gram16_run0 : Option (Grid 12) := box30327_1_gram16_run0Rows.map Grid.ofRows
private theorem box30327_1_gram16_run0_eq : (box30327_1_gram15_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_1_gram16_run0 := by decide +kernel

private theorem box30327_1_gram16_run : box30327_1_gram15_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_1_gram16_run0 :=
  box30327_1_gram16_run0_eq

def box30327_1_gram16 : Tree 12 := .close 2 0x85208210
private theorem box30327_1_gram16_checked : box30327_1_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_1_gram16_run (by decide +kernel)

private def box30327_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram15_right.bind (run row30327Orientation.signs 24 0x108550828052814221808210421042a640a62185a08564a28152605242514051218081505082815254a1821021858150))).map Grid.toRows)
private def box30327_1_gram17_run0 : Option (Grid 12) := box30327_1_gram17_run0Rows.map Grid.ofRows
private theorem box30327_1_gram17_run0_eq : (box30327_1_gram15_right.bind (run row30327Orientation.signs 24 0x108550828052814221808210421042a640a62185a08564a28152605242514051218081505082815254a1821021858150)) = box30327_1_gram17_run0 := by decide +kernel

private theorem box30327_1_gram17_run : box30327_1_gram15_right.bind (run row30327Orientation.signs 24 0x108550828052814221808210421042a640a62185a08564a28152605242514051218081505082815254a1821021858150) = box30327_1_gram17_run0 :=
  box30327_1_gram17_run0_eq

def box30327_1_gram17 : Tree 12 := .close 24 0x108550828052814221808210421042a640a62185a08564a28152605242514051218081505082815254a1821021858150
private theorem box30327_1_gram17_checked : box30327_1_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box30327_1_gram17_run (by decide +kernel)

def box30327_1_gram15 : Tree 12 := .split 1 0x2150 0 8 (62142239410324) box30327_1_gram16 box30327_1_gram17
private theorem box30327_1_gram15_checked : box30327_1_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box30327_1_gram15_run box30327_1_gram15_left_eq box30327_1_gram15_right_eq box30327_1_gram16_checked box30327_1_gram17_checked

def box30327_1_gram13 : Tree 12 := .split 0 0x0 0 5 (157065249771694) box30327_1_gram14 box30327_1_gram15
private theorem box30327_1_gram13_checked : box30327_1_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box30327_1_gram13_run box30327_1_gram13_left_eq box30327_1_gram13_right_eq box30327_1_gram14_checked box30327_1_gram15_checked

private theorem box30327_1_gram18_run : box30327_1_gram12_right.bind (run row30327Orientation.signs 0 0x0) = box30327_1_gram12_right :=
  run_from_zero row30327Orientation.signs 0 box30327_1_gram12_right

private def box30327_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram12_right 0 0 0 5 (157065249771694) false).map Grid.toRows)
private def box30327_1_gram18_left : Option (Grid 12) := box30327_1_gram18_leftRows.map Grid.ofRows
private theorem box30327_1_gram18_left_eq : splitChild? row30327Orientation.signs box30327_1_gram12_right 0 0 0 5 (157065249771694) false = box30327_1_gram18_left := by decide +kernel

private def box30327_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram12_right 0 0 0 5 (157065249771694) true).map Grid.toRows)
private def box30327_1_gram18_right : Option (Grid 12) := box30327_1_gram18_rightRows.map Grid.ofRows
private theorem box30327_1_gram18_right_eq : splitChild? row30327Orientation.signs box30327_1_gram12_right 0 0 0 5 (157065249771694) true = box30327_1_gram18_right := by decide +kernel

private def box30327_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram18_left.bind (run row30327Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30327_1_gram19_run0 : Option (Grid 12) := box30327_1_gram19_run0Rows.map Grid.ofRows
private theorem box30327_1_gram19_run0_eq : (box30327_1_gram18_left.bind (run row30327Orientation.signs 2 0xa0512150)) = box30327_1_gram19_run0 := by decide +kernel

private theorem box30327_1_gram19_run : box30327_1_gram18_left.bind (run row30327Orientation.signs 2 0xa0512150) = box30327_1_gram19_run0 :=
  box30327_1_gram19_run0_eq

private def box30327_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram19_run0 0 0 0 8 (157065249771694) false).map Grid.toRows)
private def box30327_1_gram19_left : Option (Grid 12) := box30327_1_gram19_leftRows.map Grid.ofRows
private theorem box30327_1_gram19_left_eq : splitChild? row30327Orientation.signs box30327_1_gram19_run0 0 0 0 8 (157065249771694) false = box30327_1_gram19_left := by decide +kernel

private def box30327_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram19_run0 0 0 0 8 (157065249771694) true).map Grid.toRows)
private def box30327_1_gram19_right : Option (Grid 12) := box30327_1_gram19_rightRows.map Grid.ofRows
private theorem box30327_1_gram19_right_eq : splitChild? row30327Orientation.signs box30327_1_gram19_run0 0 0 0 8 (157065249771694) true = box30327_1_gram19_right := by decide +kernel

private def box30327_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram19_left.bind (run row30327Orientation.signs 6 0x64a2421040a660a2a0838210))).map Grid.toRows)
private def box30327_1_gram20_run0 : Option (Grid 12) := box30327_1_gram20_run0Rows.map Grid.ofRows
private theorem box30327_1_gram20_run0_eq : (box30327_1_gram19_left.bind (run row30327Orientation.signs 6 0x64a2421040a660a2a0838210)) = box30327_1_gram20_run0 := by decide +kernel

private theorem box30327_1_gram20_run : box30327_1_gram19_left.bind (run row30327Orientation.signs 6 0x64a2421040a660a2a0838210) = box30327_1_gram20_run0 :=
  box30327_1_gram20_run0_eq

private def box30327_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram20_run0 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box30327_1_gram20_left : Option (Grid 12) := box30327_1_gram20_leftRows.map Grid.ofRows
private theorem box30327_1_gram20_left_eq : splitChild? row30327Orientation.signs box30327_1_gram20_run0 0 0 0 5 (133334497181351) false = box30327_1_gram20_left := by decide +kernel

private def box30327_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram20_run0 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box30327_1_gram20_right : Option (Grid 12) := box30327_1_gram20_rightRows.map Grid.ofRows
private theorem box30327_1_gram20_right_eq : splitChild? row30327Orientation.signs box30327_1_gram20_run0 0 0 0 5 (133334497181351) true = box30327_1_gram20_right := by decide +kernel

private def box30327_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram20_left.bind (run row30327Orientation.signs 8 0x8041812040a660a28052a05181502150))).map Grid.toRows)
private def box30327_1_gram21_run0 : Option (Grid 12) := box30327_1_gram21_run0Rows.map Grid.ofRows
private theorem box30327_1_gram21_run0_eq : (box30327_1_gram20_left.bind (run row30327Orientation.signs 8 0x8041812040a660a28052a05181502150)) = box30327_1_gram21_run0 := by decide +kernel

private theorem box30327_1_gram21_run : box30327_1_gram20_left.bind (run row30327Orientation.signs 8 0x8041812040a660a28052a05181502150) = box30327_1_gram21_run0 :=
  box30327_1_gram21_run0_eq

def box30327_1_gram21 : Tree 12 := .close 8 0x8041812040a660a28052a05181502150
private theorem box30327_1_gram21_checked : box30327_1_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box30327_1_gram21_run (by decide +kernel)

private def box30327_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram20_right.bind (run row30327Orientation.signs 4 0x8052825082108150))).map Grid.toRows)
private def box30327_1_gram22_run0 : Option (Grid 12) := box30327_1_gram22_run0Rows.map Grid.ofRows
private theorem box30327_1_gram22_run0_eq : (box30327_1_gram20_right.bind (run row30327Orientation.signs 4 0x8052825082108150)) = box30327_1_gram22_run0 := by decide +kernel

private theorem box30327_1_gram22_run : box30327_1_gram20_right.bind (run row30327Orientation.signs 4 0x8052825082108150) = box30327_1_gram22_run0 :=
  box30327_1_gram22_run0_eq

def box30327_1_gram22 : Tree 12 := .close 4 0x8052825082108150
private theorem box30327_1_gram22_checked : box30327_1_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box30327_1_gram22_run (by decide +kernel)

def box30327_1_gram20 : Tree 12 := .split 6 0x64a2421040a660a2a0838210 0 5 (133334497181351) box30327_1_gram21 box30327_1_gram22
private theorem box30327_1_gram20_checked : box30327_1_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box30327_1_gram20_run box30327_1_gram20_left_eq box30327_1_gram20_right_eq box30327_1_gram21_checked box30327_1_gram22_checked

private def box30327_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram19_right.bind (run row30327Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box30327_1_gram23_run0 : Option (Grid 12) := box30327_1_gram23_run0Rows.map Grid.ofRows
private theorem box30327_1_gram23_run0_eq : (box30327_1_gram19_right.bind (run row30327Orientation.signs 1 0x54a1)) = box30327_1_gram23_run0 := by decide +kernel

private theorem box30327_1_gram23_run : box30327_1_gram19_right.bind (run row30327Orientation.signs 1 0x54a1) = box30327_1_gram23_run0 :=
  box30327_1_gram23_run0_eq

private def box30327_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram23_run0 0 0 0 5 (133334497181351) false).map Grid.toRows)
private def box30327_1_gram23_left : Option (Grid 12) := box30327_1_gram23_leftRows.map Grid.ofRows
private theorem box30327_1_gram23_left_eq : splitChild? row30327Orientation.signs box30327_1_gram23_run0 0 0 0 5 (133334497181351) false = box30327_1_gram23_left := by decide +kernel

private def box30327_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram23_run0 0 0 0 5 (133334497181351) true).map Grid.toRows)
private def box30327_1_gram23_right : Option (Grid 12) := box30327_1_gram23_rightRows.map Grid.ofRows
private theorem box30327_1_gram23_right_eq : splitChild? row30327Orientation.signs box30327_1_gram23_run0 0 0 0 5 (133334497181351) true = box30327_1_gram23_right := by decide +kernel

private def box30327_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram23_left.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_1_gram24_run0 : Option (Grid 12) := box30327_1_gram24_run0Rows.map Grid.ofRows
private theorem box30327_1_gram24_run0_eq : (box30327_1_gram23_left.bind (run row30327Orientation.signs 1 0x2150)) = box30327_1_gram24_run0 := by decide +kernel

private theorem box30327_1_gram24_run : box30327_1_gram23_left.bind (run row30327Orientation.signs 1 0x2150) = box30327_1_gram24_run0 :=
  box30327_1_gram24_run0_eq

private def box30327_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram24_run0 0 0 0 8 (180796002362036) false).map Grid.toRows)
private def box30327_1_gram24_left : Option (Grid 12) := box30327_1_gram24_leftRows.map Grid.ofRows
private theorem box30327_1_gram24_left_eq : splitChild? row30327Orientation.signs box30327_1_gram24_run0 0 0 0 8 (180796002362036) false = box30327_1_gram24_left := by decide +kernel

private def box30327_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram24_run0 0 0 0 8 (180796002362036) true).map Grid.toRows)
private def box30327_1_gram24_right : Option (Grid 12) := box30327_1_gram24_rightRows.map Grid.ofRows
private theorem box30327_1_gram24_right_eq : splitChild? row30327Orientation.signs box30327_1_gram24_run0 0 0 0 8 (180796002362036) true = box30327_1_gram24_right := by decide +kernel

private def box30327_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram24_left.bind (run row30327Orientation.signs 6 0x80535380532032a882508210))).map Grid.toRows)
private def box30327_1_gram25_run0 : Option (Grid 12) := box30327_1_gram25_run0Rows.map Grid.ofRows
private theorem box30327_1_gram25_run0_eq : (box30327_1_gram24_left.bind (run row30327Orientation.signs 6 0x80535380532032a882508210)) = box30327_1_gram25_run0 := by decide +kernel

private theorem box30327_1_gram25_run : box30327_1_gram24_left.bind (run row30327Orientation.signs 6 0x80535380532032a882508210) = box30327_1_gram25_run0 :=
  box30327_1_gram25_run0_eq

def box30327_1_gram25 : Tree 12 := .close 6 0x80535380532032a882508210
private theorem box30327_1_gram25_checked : box30327_1_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box30327_1_gram25_run (by decide +kernel)

private def box30327_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram24_right.bind (run row30327Orientation.signs 11 0x83505083805353805320325131505310318081508130))).map Grid.toRows)
private def box30327_1_gram26_run0 : Option (Grid 12) := box30327_1_gram26_run0Rows.map Grid.ofRows
private theorem box30327_1_gram26_run0_eq : (box30327_1_gram24_right.bind (run row30327Orientation.signs 11 0x83505083805353805320325131505310318081508130)) = box30327_1_gram26_run0 := by decide +kernel

private theorem box30327_1_gram26_run : box30327_1_gram24_right.bind (run row30327Orientation.signs 11 0x83505083805353805320325131505310318081508130) = box30327_1_gram26_run0 :=
  box30327_1_gram26_run0_eq

def box30327_1_gram26 : Tree 12 := .close 11 0x83505083805353805320325131505310318081508130
private theorem box30327_1_gram26_checked : box30327_1_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box30327_1_gram26_run (by decide +kernel)

def box30327_1_gram24 : Tree 12 := .split 1 0x2150 0 8 (180796002362036) box30327_1_gram25 box30327_1_gram26
private theorem box30327_1_gram24_checked : box30327_1_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram23_left = true :=
  Tree.checkToFrom_split_eq box30327_1_gram24_run box30327_1_gram24_left_eq box30327_1_gram24_right_eq box30327_1_gram25_checked box30327_1_gram26_checked

private def box30327_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram23_right.bind (run row30327Orientation.signs 32 0xb076769470b3b0939073b04364a260a2b052904176a074a04210a4b8b2a893a791a742a67496b48543857694a974b964a964a2548254a154a05471b370b3a083b153b04364a2b0524052a142543176a074a053203120421074a9a4b8b3a8b2a842a6b485a3854385a964a25482543254a05470b3a083b05364a2b0524052a942435053405410421053a8b2a8a3b5b4a5438582544052534053205410421042a632a464a2405243805410421042a640a6a08564a26052425140512150))).map Grid.toRows)
private def box30327_1_gram27_run0 : Option (Grid 12) := box30327_1_gram27_run0Rows.map Grid.ofRows
private theorem box30327_1_gram27_run0_eq : (box30327_1_gram23_right.bind (run row30327Orientation.signs 32 0xb076769470b3b0939073b04364a260a2b052904176a074a04210a4b8b2a893a791a742a67496b48543857694a974b964a964a2548254a154a05471b370b3a083b153b04364a2b0524052a142543176a074a053203120421074a9a4b8b3a8b2a842a6b485a3854385a964a25482543254a05470b3a083b05364a2b0524052a942435053405410421053a8b2a8a3b5b4a5438582544052534053205410421042a632a464a2405243805410421042a640a6a08564a26052425140512150)) = box30327_1_gram27_run0 := by decide +kernel

private def box30327_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram27_run0.bind (run row30327Orientation.signs 32 0xb076769470b3b0939073b04364a260a2b052904176a074a04210a4b8b2a893a791a742a67496b48543857694a974b964a964a2548254a154a05471b370b3a083b153b04364a2b0524052a142543176a074a053203120421074a9a4b8b3a8b2a842a6b485a3854385a964a25482543254a05470b3a083b05364a2b052))).map Grid.toRows)
private def box30327_1_gram27_run32 : Option (Grid 12) := box30327_1_gram27_run32Rows.map Grid.ofRows
private theorem box30327_1_gram27_run32_eq : (box30327_1_gram27_run0.bind (run row30327Orientation.signs 32 0xb076769470b3b0939073b04364a260a2b052904176a074a04210a4b8b2a893a791a742a67496b48543857694a974b964a964a2548254a154a05471b370b3a083b153b04364a2b0524052a142543176a074a053203120421074a9a4b8b3a8b2a842a6b485a3854385a964a25482543254a05470b3a083b05364a2b052)) = box30327_1_gram27_run32 := by decide +kernel

private def box30327_1_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram27_run32.bind (run row30327Orientation.signs 30 0xb076769470b3b0939073b04364a260a2b052904176a074a04210a4b8b2a893a791a742a67496b48543857694a974b964a964a2548254a154a05471b3))).map Grid.toRows)
private def box30327_1_gram27_run64 : Option (Grid 12) := box30327_1_gram27_run64Rows.map Grid.ofRows
private theorem box30327_1_gram27_run64_eq : (box30327_1_gram27_run32.bind (run row30327Orientation.signs 30 0xb076769470b3b0939073b04364a260a2b052904176a074a04210a4b8b2a893a791a742a67496b48543857694a974b964a964a2548254a154a05471b3)) = box30327_1_gram27_run64 := by decide +kernel

private theorem box30327_1_gram27_run : box30327_1_gram23_right.bind (run row30327Orientation.signs 94 0xb076769470b3b0939073b04364a260a2b052904176a074a04210a4b8b2a893a791a742a67496b48543857694a974b964a964a2548254a154a05471b370b3a083b153b04364a2b0524052a142543176a074a053203120421074a9a4b8b3a8b2a842a6b485a3854385a964a25482543254a05470b3a083b05364a2b0524052a942435053405410421053a8b2a8a3b5b4a5438582544052534053205410421042a632a464a2405243805410421042a640a6a08564a26052425140512150) = box30327_1_gram27_run64 :=
  run_from_eq row30327Orientation.signs 32 62 0xb076769470b3b0939073b04364a260a2b052904176a074a04210a4b8b2a893a791a742a67496b48543857694a974b964a964a2548254a154a05471b370b3a083b153b04364a2b0524052a142543176a074a053203120421074a9a4b8b3a8b2a842a6b485a3854385a964a25482543254a05470b3a083b05364a2b0524052a942435053405410421053a8b2a8a3b5b4a5438582544052534053205410421042a632a464a2405243805410421042a640a6a08564a26052425140512150 box30327_1_gram27_run0_eq (run_from_eq row30327Orientation.signs 32 30 0xb076769470b3b0939073b04364a260a2b052904176a074a04210a4b8b2a893a791a742a67496b48543857694a974b964a964a2548254a154a05471b370b3a083b153b04364a2b0524052a142543176a074a053203120421074a9a4b8b3a8b2a842a6b485a3854385a964a25482543254a05470b3a083b05364a2b052 box30327_1_gram27_run32_eq (box30327_1_gram27_run64_eq))

def box30327_1_gram27 : Tree 12 := .close 94 0xb076769470b3b0939073b04364a260a2b052904176a074a04210a4b8b2a893a791a742a67496b48543857694a974b964a964a2548254a154a05471b370b3a083b153b04364a2b0524052a142543176a074a053203120421074a9a4b8b3a8b2a842a6b485a3854385a964a25482543254a05470b3a083b05364a2b0524052a942435053405410421053a8b2a8a3b5b4a5438582544052534053205410421042a632a464a2405243805410421042a640a6a08564a26052425140512150
private theorem box30327_1_gram27_checked : box30327_1_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box30327_1_gram27_run (by decide +kernel)

def box30327_1_gram23 : Tree 12 := .split 1 0x54a1 0 5 (133334497181351) box30327_1_gram24 box30327_1_gram27
private theorem box30327_1_gram23_checked : box30327_1_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box30327_1_gram23_run box30327_1_gram23_left_eq box30327_1_gram23_right_eq box30327_1_gram24_checked box30327_1_gram27_checked

def box30327_1_gram19 : Tree 12 := .split 2 0xa0512150 0 8 (157065249771694) box30327_1_gram20 box30327_1_gram23
private theorem box30327_1_gram19_checked : box30327_1_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box30327_1_gram19_run box30327_1_gram19_left_eq box30327_1_gram19_right_eq box30327_1_gram20_checked box30327_1_gram23_checked

private def box30327_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram18_right.bind (run row30327Orientation.signs 15 0x4051541040a24051541042a664a260a2421040a6a085a052605240512150))).map Grid.toRows)
private def box30327_1_gram28_run0 : Option (Grid 12) := box30327_1_gram28_run0Rows.map Grid.ofRows
private theorem box30327_1_gram28_run0_eq : (box30327_1_gram18_right.bind (run row30327Orientation.signs 15 0x4051541040a24051541042a664a260a2421040a6a085a052605240512150)) = box30327_1_gram28_run0 := by decide +kernel

private theorem box30327_1_gram28_run : box30327_1_gram18_right.bind (run row30327Orientation.signs 15 0x4051541040a24051541042a664a260a2421040a6a085a052605240512150) = box30327_1_gram28_run0 :=
  box30327_1_gram28_run0_eq

private def box30327_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram28_run0 0 0 0 8 (157065249771694) false).map Grid.toRows)
private def box30327_1_gram28_left : Option (Grid 12) := box30327_1_gram28_leftRows.map Grid.ofRows
private theorem box30327_1_gram28_left_eq : splitChild? row30327Orientation.signs box30327_1_gram28_run0 0 0 0 8 (157065249771694) false = box30327_1_gram28_left := by decide +kernel

private def box30327_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram28_run0 0 0 0 8 (157065249771694) true).map Grid.toRows)
private def box30327_1_gram28_right : Option (Grid 12) := box30327_1_gram28_rightRows.map Grid.ofRows
private theorem box30327_1_gram28_right_eq : splitChild? row30327Orientation.signs box30327_1_gram28_run0 0 0 0 8 (157065249771694) true = box30327_1_gram28_right := by decide +kernel

private def box30327_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram28_left.bind (run row30327Orientation.signs 9 0x40a240515410421042a664a240a24210a085))).map Grid.toRows)
private def box30327_1_gram29_run0 : Option (Grid 12) := box30327_1_gram29_run0Rows.map Grid.ofRows
private theorem box30327_1_gram29_run0_eq : (box30327_1_gram28_left.bind (run row30327Orientation.signs 9 0x40a240515410421042a664a240a24210a085)) = box30327_1_gram29_run0 := by decide +kernel

private theorem box30327_1_gram29_run : box30327_1_gram28_left.bind (run row30327Orientation.signs 9 0x40a240515410421042a664a240a24210a085) = box30327_1_gram29_run0 :=
  box30327_1_gram29_run0_eq

private def box30327_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram29_run0 0 0 0 5 (180796002362036) false).map Grid.toRows)
private def box30327_1_gram29_left : Option (Grid 12) := box30327_1_gram29_leftRows.map Grid.ofRows
private theorem box30327_1_gram29_left_eq : splitChild? row30327Orientation.signs box30327_1_gram29_run0 0 0 0 5 (180796002362036) false = box30327_1_gram29_left := by decide +kernel

private def box30327_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_1_gram29_run0 0 0 0 5 (180796002362036) true).map Grid.toRows)
private def box30327_1_gram29_right : Option (Grid 12) := box30327_1_gram29_rightRows.map Grid.ofRows
private theorem box30327_1_gram29_right_eq : splitChild? row30327Orientation.signs box30327_1_gram29_run0 0 0 0 5 (180796002362036) true = box30327_1_gram29_right := by decide +kernel

private def box30327_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram29_left.bind (run row30327Orientation.signs 6 0x504154204052405142505410))).map Grid.toRows)
private def box30327_1_gram30_run0 : Option (Grid 12) := box30327_1_gram30_run0Rows.map Grid.ofRows
private theorem box30327_1_gram30_run0_eq : (box30327_1_gram29_left.bind (run row30327Orientation.signs 6 0x504154204052405142505410)) = box30327_1_gram30_run0 := by decide +kernel

private theorem box30327_1_gram30_run : box30327_1_gram29_left.bind (run row30327Orientation.signs 6 0x504154204052405142505410) = box30327_1_gram30_run0 :=
  box30327_1_gram30_run0_eq

def box30327_1_gram30 : Tree 12 := .close 6 0x504154204052405142505410
private theorem box30327_1_gram30_checked : box30327_1_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box30327_1_gram30_run (by decide +kernel)

private def box30327_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram29_right.bind (run row30327Orientation.signs 7 0x5420541040525042405142505410))).map Grid.toRows)
private def box30327_1_gram31_run0 : Option (Grid 12) := box30327_1_gram31_run0Rows.map Grid.ofRows
private theorem box30327_1_gram31_run0_eq : (box30327_1_gram29_right.bind (run row30327Orientation.signs 7 0x5420541040525042405142505410)) = box30327_1_gram31_run0 := by decide +kernel

private theorem box30327_1_gram31_run : box30327_1_gram29_right.bind (run row30327Orientation.signs 7 0x5420541040525042405142505410) = box30327_1_gram31_run0 :=
  box30327_1_gram31_run0_eq

def box30327_1_gram31 : Tree 12 := .close 7 0x5420541040525042405142505410
private theorem box30327_1_gram31_checked : box30327_1_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box30327_1_gram31_run (by decide +kernel)

def box30327_1_gram29 : Tree 12 := .split 9 0x40a240515410421042a664a240a24210a085 0 5 (180796002362036) box30327_1_gram30 box30327_1_gram31
private theorem box30327_1_gram29_checked : box30327_1_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box30327_1_gram29_run box30327_1_gram29_left_eq box30327_1_gram29_right_eq box30327_1_gram30_checked box30327_1_gram31_checked

private def box30327_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_1_gram28_right.bind (run row30327Orientation.signs 14 0x5041542042a664a24052405142a054104052405142a0541040a6a084))).map Grid.toRows)
private def box30327_1_gram32_run0 : Option (Grid 12) := box30327_1_gram32_run0Rows.map Grid.ofRows
private theorem box30327_1_gram32_run0_eq : (box30327_1_gram28_right.bind (run row30327Orientation.signs 14 0x5041542042a664a24052405142a054104052405142a0541040a6a084)) = box30327_1_gram32_run0 := by decide +kernel

private theorem box30327_1_gram32_run : box30327_1_gram28_right.bind (run row30327Orientation.signs 14 0x5041542042a664a24052405142a054104052405142a0541040a6a084) = box30327_1_gram32_run0 :=
  box30327_1_gram32_run0_eq

def box30327_1_gram32 : Tree 12 := .close 14 0x5041542042a664a24052405142a054104052405142a0541040a6a084
private theorem box30327_1_gram32_checked : box30327_1_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box30327_1_gram32_run (by decide +kernel)

def box30327_1_gram28 : Tree 12 := .split 15 0x4051541040a24051541042a664a260a2421040a6a085a052605240512150 0 8 (157065249771694) box30327_1_gram29 box30327_1_gram32
private theorem box30327_1_gram28_checked : box30327_1_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box30327_1_gram28_run box30327_1_gram28_left_eq box30327_1_gram28_right_eq box30327_1_gram29_checked box30327_1_gram32_checked

def box30327_1_gram18 : Tree 12 := .split 0 0x0 0 5 (157065249771694) box30327_1_gram19 box30327_1_gram28
private theorem box30327_1_gram18_checked : box30327_1_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box30327_1_gram18_run box30327_1_gram18_left_eq box30327_1_gram18_right_eq box30327_1_gram19_checked box30327_1_gram28_checked

def box30327_1_gram12 : Tree 12 := .split 1 0x4051 0 8 (109603744591009) box30327_1_gram13 box30327_1_gram18
private theorem box30327_1_gram12_checked : box30327_1_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_1_gram12_run box30327_1_gram12_left_eq box30327_1_gram12_right_eq box30327_1_gram13_checked box30327_1_gram18_checked

def box30327_1_gram0 : Tree 12 := .split 8 0x218553b8a3b781b582a542a571a465a2 0 5 (109603744591009) box30327_1_gram1 box30327_1_gram12
private theorem box30327_1_gram0_checked : box30327_1_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_1_start = true :=
  Tree.checkToFrom_split_eq box30327_1_gram0_run box30327_1_gram0_left_eq box30327_1_gram0_right_eq box30327_1_gram1_checked box30327_1_gram12_checked

def box30327_1 : CoherenceTree 12 := .box box30327_1_gram0

theorem box30327_1_checked : box30327_1.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30327_1_gram0)
    box30327_1_start_eq box30327_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
