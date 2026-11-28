module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30327_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30327_6_start : Option (Grid 12) := box30327_6_startRows.map Grid.ofRows
private theorem box30327_6_start_eq : (some (angleStart row30327Pattern row30327Cuts (206004498580110, 206373934487043))) = box30327_6_start := by decide +kernel

private def box30327_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_start.bind (run row30327Orientation.signs 7 0x218553b881b582a542a565a254a1))).map Grid.toRows)
private def box30327_6_gram0_run0 : Option (Grid 12) := box30327_6_gram0_run0Rows.map Grid.ofRows
private theorem box30327_6_gram0_run0_eq : (box30327_6_start.bind (run row30327Orientation.signs 7 0x218553b881b582a542a565a254a1)) = box30327_6_gram0_run0 := by decide +kernel

private theorem box30327_6_gram0_run : box30327_6_start.bind (run row30327Orientation.signs 7 0x218553b881b582a542a565a254a1) = box30327_6_gram0_run0 :=
  box30327_6_gram0_run0_eq

private def box30327_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram0_run0 0 0 0 5 (113219021286510) false).map Grid.toRows)
private def box30327_6_gram0_left : Option (Grid 12) := box30327_6_gram0_leftRows.map Grid.ofRows
private theorem box30327_6_gram0_left_eq : splitChild? row30327Orientation.signs box30327_6_gram0_run0 0 0 0 5 (113219021286510) false = box30327_6_gram0_left := by decide +kernel

private def box30327_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram0_run0 0 0 0 5 (113219021286510) true).map Grid.toRows)
private def box30327_6_gram0_right : Option (Grid 12) := box30327_6_gram0_rightRows.map Grid.ofRows
private theorem box30327_6_gram0_right_eq : splitChild? row30327Orientation.signs box30327_6_gram0_run0 0 0 0 5 (113219021286510) true = box30327_6_gram0_right := by decide +kernel

private def box30327_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram0_left.bind (run row30327Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30327_6_gram1_run0 : Option (Grid 12) := box30327_6_gram1_run0Rows.map Grid.ofRows
private theorem box30327_6_gram1_run0_eq : (box30327_6_gram0_left.bind (run row30327Orientation.signs 2 0x32102150)) = box30327_6_gram1_run0 := by decide +kernel

private theorem box30327_6_gram1_run : box30327_6_gram0_left.bind (run row30327Orientation.signs 2 0x32102150) = box30327_6_gram1_run0 :=
  box30327_6_gram1_run0_eq

private def box30327_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram1_run0 0 0 0 8 (113219021286510) false).map Grid.toRows)
private def box30327_6_gram1_left : Option (Grid 12) := box30327_6_gram1_leftRows.map Grid.ofRows
private theorem box30327_6_gram1_left_eq : splitChild? row30327Orientation.signs box30327_6_gram1_run0 0 0 0 8 (113219021286510) false = box30327_6_gram1_left := by decide +kernel

private def box30327_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram1_run0 0 0 0 8 (113219021286510) true).map Grid.toRows)
private def box30327_6_gram1_right : Option (Grid 12) := box30327_6_gram1_rightRows.map Grid.ofRows
private theorem box30327_6_gram1_right_eq : splitChild? row30327Orientation.signs box30327_6_gram1_run0 0 0 0 8 (113219021286510) true = box30327_6_gram1_right := by decide +kernel

private def box30327_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram1_left.bind (run row30327Orientation.signs 11 0x8130312032a8a3b58053823053203210318081208210))).map Grid.toRows)
private def box30327_6_gram2_run0 : Option (Grid 12) := box30327_6_gram2_run0Rows.map Grid.ofRows
private theorem box30327_6_gram2_run0_eq : (box30327_6_gram1_left.bind (run row30327Orientation.signs 11 0x8130312032a8a3b58053823053203210318081208210)) = box30327_6_gram2_run0 := by decide +kernel

private theorem box30327_6_gram2_run : box30327_6_gram1_left.bind (run row30327Orientation.signs 11 0x8130312032a8a3b58053823053203210318081208210) = box30327_6_gram2_run0 :=
  box30327_6_gram2_run0_eq

def box30327_6_gram2 : Tree 12 := .close 11 0x8130312032a8a3b58053823053203210318081208210
private theorem box30327_6_gram2_checked : box30327_6_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram2_run (by decide +kernel)

private theorem box30327_6_gram3_run : box30327_6_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_6_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_6_gram1_right

private def box30327_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram1_right 0 0 0 8 (159796477886776) false).map Grid.toRows)
private def box30327_6_gram3_left : Option (Grid 12) := box30327_6_gram3_leftRows.map Grid.ofRows
private theorem box30327_6_gram3_left_eq : splitChild? row30327Orientation.signs box30327_6_gram1_right 0 0 0 8 (159796477886776) false = box30327_6_gram3_left := by decide +kernel

private def box30327_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram1_right 0 0 0 8 (159796477886776) true).map Grid.toRows)
private def box30327_6_gram3_right : Option (Grid 12) := box30327_6_gram3_rightRows.map Grid.ofRows
private theorem box30327_6_gram3_right_eq : splitChild? row30327Orientation.signs box30327_6_gram1_right 0 0 0 8 (159796477886776) true = box30327_6_gram3_right := by decide +kernel

private def box30327_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram3_left.bind (run row30327Orientation.signs 13 0x8053508280528250532082b532b5b28550835310b2a831808210))).map Grid.toRows)
private def box30327_6_gram4_run0 : Option (Grid 12) := box30327_6_gram4_run0Rows.map Grid.ofRows
private theorem box30327_6_gram4_run0_eq : (box30327_6_gram3_left.bind (run row30327Orientation.signs 13 0x8053508280528250532082b532b5b28550835310b2a831808210)) = box30327_6_gram4_run0 := by decide +kernel

private theorem box30327_6_gram4_run : box30327_6_gram3_left.bind (run row30327Orientation.signs 13 0x8053508280528250532082b532b5b28550835310b2a831808210) = box30327_6_gram4_run0 :=
  box30327_6_gram4_run0_eq

def box30327_6_gram4 : Tree 12 := .close 13 0x8053508280528250532082b532b5b28550835310b2a831808210
private theorem box30327_6_gram4_checked : box30327_6_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram4_run (by decide +kernel)

private def box30327_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram3_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_6_gram5_run0 : Option (Grid 12) := box30327_6_gram5_run0Rows.map Grid.ofRows
private theorem box30327_6_gram5_run0_eq : (box30327_6_gram3_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_6_gram5_run0 := by decide +kernel

private theorem box30327_6_gram5_run : box30327_6_gram3_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_6_gram5_run0 :=
  box30327_6_gram5_run0_eq

private def box30327_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram5_run0 0 0 0 5 (66641564686244) false).map Grid.toRows)
private def box30327_6_gram5_left : Option (Grid 12) := box30327_6_gram5_leftRows.map Grid.ofRows
private theorem box30327_6_gram5_left_eq : splitChild? row30327Orientation.signs box30327_6_gram5_run0 0 0 0 5 (66641564686244) false = box30327_6_gram5_left := by decide +kernel

private def box30327_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram5_run0 0 0 0 5 (66641564686244) true).map Grid.toRows)
private def box30327_6_gram5_right : Option (Grid 12) := box30327_6_gram5_rightRows.map Grid.ofRows
private theorem box30327_6_gram5_right_eq : splitChild? row30327Orientation.signs box30327_6_gram5_run0 0 0 0 5 (66641564686244) true = box30327_6_gram5_right := by decide +kernel

private def box30327_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram5_left.bind (run row30327Orientation.signs 3 0x805353805310))).map Grid.toRows)
private def box30327_6_gram6_run0 : Option (Grid 12) := box30327_6_gram6_run0Rows.map Grid.ofRows
private theorem box30327_6_gram6_run0_eq : (box30327_6_gram5_left.bind (run row30327Orientation.signs 3 0x805353805310)) = box30327_6_gram6_run0 := by decide +kernel

private theorem box30327_6_gram6_run : box30327_6_gram5_left.bind (run row30327Orientation.signs 3 0x805353805310) = box30327_6_gram6_run0 :=
  box30327_6_gram6_run0_eq

def box30327_6_gram6 : Tree 12 := .close 3 0x805353805310
private theorem box30327_6_gram6_checked : box30327_6_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram6_run (by decide +kernel)

private def box30327_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram5_right.bind (run row30327Orientation.signs 1 0x5320))).map Grid.toRows)
private def box30327_6_gram7_run0 : Option (Grid 12) := box30327_6_gram7_run0Rows.map Grid.ofRows
private theorem box30327_6_gram7_run0_eq : (box30327_6_gram5_right.bind (run row30327Orientation.signs 1 0x5320)) = box30327_6_gram7_run0 := by decide +kernel

private theorem box30327_6_gram7_run : box30327_6_gram5_right.bind (run row30327Orientation.signs 1 0x5320) = box30327_6_gram7_run0 :=
  box30327_6_gram7_run0_eq

private def box30327_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram7_run0 0 0 0 8 (183085206186909) false).map Grid.toRows)
private def box30327_6_gram7_left : Option (Grid 12) := box30327_6_gram7_leftRows.map Grid.ofRows
private theorem box30327_6_gram7_left_eq : splitChild? row30327Orientation.signs box30327_6_gram7_run0 0 0 0 8 (183085206186909) false = box30327_6_gram7_left := by decide +kernel

private def box30327_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram7_run0 0 0 0 8 (183085206186909) true).map Grid.toRows)
private def box30327_6_gram7_right : Option (Grid 12) := box30327_6_gram7_rightRows.map Grid.ofRows
private theorem box30327_6_gram7_right_eq : splitChild? row30327Orientation.signs box30327_6_gram7_run0 0 0 0 8 (183085206186909) true = box30327_6_gram7_right := by decide +kernel

private def box30327_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram7_left.bind (run row30327Orientation.signs 3 0x308550835380))).map Grid.toRows)
private def box30327_6_gram8_run0 : Option (Grid 12) := box30327_6_gram8_run0Rows.map Grid.ofRows
private theorem box30327_6_gram8_run0_eq : (box30327_6_gram7_left.bind (run row30327Orientation.signs 3 0x308550835380)) = box30327_6_gram8_run0 := by decide +kernel

private theorem box30327_6_gram8_run : box30327_6_gram7_left.bind (run row30327Orientation.signs 3 0x308550835380) = box30327_6_gram8_run0 :=
  box30327_6_gram8_run0_eq

def box30327_6_gram8 : Tree 12 := .close 3 0x308550835380
private theorem box30327_6_gram8_checked : box30327_6_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram8_run (by decide +kernel)

private def box30327_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram7_right.bind (run row30327Orientation.signs 6 0x805353805083531031808130))).map Grid.toRows)
private def box30327_6_gram9_run0 : Option (Grid 12) := box30327_6_gram9_run0Rows.map Grid.ofRows
private theorem box30327_6_gram9_run0_eq : (box30327_6_gram7_right.bind (run row30327Orientation.signs 6 0x805353805083531031808130)) = box30327_6_gram9_run0 := by decide +kernel

private theorem box30327_6_gram9_run : box30327_6_gram7_right.bind (run row30327Orientation.signs 6 0x805353805083531031808130) = box30327_6_gram9_run0 :=
  box30327_6_gram9_run0_eq

def box30327_6_gram9 : Tree 12 := .close 6 0x805353805083531031808130
private theorem box30327_6_gram9_checked : box30327_6_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box30327_6_gram9_run (by decide +kernel)

def box30327_6_gram7 : Tree 12 := .split 1 0x5320 0 8 (183085206186909) box30327_6_gram8 box30327_6_gram9
private theorem box30327_6_gram7_checked : box30327_6_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram7_run box30327_6_gram7_left_eq box30327_6_gram7_right_eq box30327_6_gram8_checked box30327_6_gram9_checked

def box30327_6_gram5 : Tree 12 := .split 2 0x31808130 0 5 (66641564686244) box30327_6_gram6 box30327_6_gram7
private theorem box30327_6_gram5_checked : box30327_6_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram5_run box30327_6_gram5_left_eq box30327_6_gram5_right_eq box30327_6_gram6_checked box30327_6_gram7_checked

def box30327_6_gram3 : Tree 12 := .split 0 0x0 0 8 (159796477886776) box30327_6_gram4 box30327_6_gram5
private theorem box30327_6_gram3_checked : box30327_6_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram3_run box30327_6_gram3_left_eq box30327_6_gram3_right_eq box30327_6_gram4_checked box30327_6_gram5_checked

def box30327_6_gram1 : Tree 12 := .split 2 0x32102150 0 8 (113219021286510) box30327_6_gram2 box30327_6_gram3
private theorem box30327_6_gram1_checked : box30327_6_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_6_gram1_run box30327_6_gram1_left_eq box30327_6_gram1_right_eq box30327_6_gram2_checked box30327_6_gram3_checked

private theorem box30327_6_gram10_run : box30327_6_gram0_right.bind (run row30327Orientation.signs 0 0x0) = box30327_6_gram0_right :=
  run_from_zero row30327Orientation.signs 0 box30327_6_gram0_right

private def box30327_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram0_right 0 0 0 8 (113219021286510) false).map Grid.toRows)
private def box30327_6_gram10_left : Option (Grid 12) := box30327_6_gram10_leftRows.map Grid.ofRows
private theorem box30327_6_gram10_left_eq : splitChild? row30327Orientation.signs box30327_6_gram0_right 0 0 0 8 (113219021286510) false = box30327_6_gram10_left := by decide +kernel

private def box30327_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram0_right 0 0 0 8 (113219021286510) true).map Grid.toRows)
private def box30327_6_gram10_right : Option (Grid 12) := box30327_6_gram10_rightRows.map Grid.ofRows
private theorem box30327_6_gram10_right_eq : splitChild? row30327Orientation.signs box30327_6_gram0_right 0 0 0 8 (113219021286510) true = box30327_6_gram10_right := by decide +kernel

private theorem box30327_6_gram11_run : box30327_6_gram10_left.bind (run row30327Orientation.signs 0 0x0) = box30327_6_gram10_left :=
  run_from_zero row30327Orientation.signs 0 box30327_6_gram10_left

private def box30327_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram10_left 0 0 0 5 (159796477886776) false).map Grid.toRows)
private def box30327_6_gram11_left : Option (Grid 12) := box30327_6_gram11_leftRows.map Grid.ofRows
private theorem box30327_6_gram11_left_eq : splitChild? row30327Orientation.signs box30327_6_gram10_left 0 0 0 5 (159796477886776) false = box30327_6_gram11_left := by decide +kernel

private def box30327_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram10_left 0 0 0 5 (159796477886776) true).map Grid.toRows)
private def box30327_6_gram11_right : Option (Grid 12) := box30327_6_gram11_rightRows.map Grid.ofRows
private theorem box30327_6_gram11_right_eq : splitChild? row30327Orientation.signs box30327_6_gram10_left 0 0 0 5 (159796477886776) true = box30327_6_gram11_right := by decide +kernel

private def box30327_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram11_left.bind (run row30327Orientation.signs 3 0x805282102150))).map Grid.toRows)
private def box30327_6_gram12_run0 : Option (Grid 12) := box30327_6_gram12_run0Rows.map Grid.ofRows
private theorem box30327_6_gram12_run0_eq : (box30327_6_gram11_left.bind (run row30327Orientation.signs 3 0x805282102150)) = box30327_6_gram12_run0 := by decide +kernel

private theorem box30327_6_gram12_run : box30327_6_gram11_left.bind (run row30327Orientation.signs 3 0x805282102150) = box30327_6_gram12_run0 :=
  box30327_6_gram12_run0_eq

def box30327_6_gram12 : Tree 12 := .close 3 0x805282102150
private theorem box30327_6_gram12_checked : box30327_6_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram12_run (by decide +kernel)

private def box30327_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram11_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_6_gram13_run0 : Option (Grid 12) := box30327_6_gram13_run0Rows.map Grid.ofRows
private theorem box30327_6_gram13_run0_eq : (box30327_6_gram11_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_6_gram13_run0 := by decide +kernel

private theorem box30327_6_gram13_run : box30327_6_gram11_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_6_gram13_run0 :=
  box30327_6_gram13_run0_eq

private def box30327_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram13_run0 0 0 0 8 (66641564686244) false).map Grid.toRows)
private def box30327_6_gram13_left : Option (Grid 12) := box30327_6_gram13_leftRows.map Grid.ofRows
private theorem box30327_6_gram13_left_eq : splitChild? row30327Orientation.signs box30327_6_gram13_run0 0 0 0 8 (66641564686244) false = box30327_6_gram13_left := by decide +kernel

private def box30327_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram13_run0 0 0 0 8 (66641564686244) true).map Grid.toRows)
private def box30327_6_gram13_right : Option (Grid 12) := box30327_6_gram13_rightRows.map Grid.ofRows
private theorem box30327_6_gram13_right_eq : splitChild? row30327Orientation.signs box30327_6_gram13_run0 0 0 0 8 (66641564686244) true = box30327_6_gram13_right := by decide +kernel

private def box30327_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram13_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_6_gram14_run0 : Option (Grid 12) := box30327_6_gram14_run0Rows.map Grid.ofRows
private theorem box30327_6_gram14_run0_eq : (box30327_6_gram13_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_6_gram14_run0 := by decide +kernel

private theorem box30327_6_gram14_run : box30327_6_gram13_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_6_gram14_run0 :=
  box30327_6_gram14_run0_eq

def box30327_6_gram14 : Tree 12 := .close 2 0x85208210
private theorem box30327_6_gram14_checked : box30327_6_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram14_run (by decide +kernel)

private def box30327_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram13_right.bind (run row30327Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30327_6_gram15_run0 : Option (Grid 12) := box30327_6_gram15_run0Rows.map Grid.ofRows
private theorem box30327_6_gram15_run0_eq : (box30327_6_gram13_right.bind (run row30327Orientation.signs 1 0x8210)) = box30327_6_gram15_run0 := by decide +kernel

private theorem box30327_6_gram15_run : box30327_6_gram13_right.bind (run row30327Orientation.signs 1 0x8210) = box30327_6_gram15_run0 :=
  box30327_6_gram15_run0_eq

private def box30327_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram15_run0 0 0 0 5 (183085206186909) false).map Grid.toRows)
private def box30327_6_gram15_left : Option (Grid 12) := box30327_6_gram15_leftRows.map Grid.ofRows
private theorem box30327_6_gram15_left_eq : splitChild? row30327Orientation.signs box30327_6_gram15_run0 0 0 0 5 (183085206186909) false = box30327_6_gram15_left := by decide +kernel

private def box30327_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram15_run0 0 0 0 5 (183085206186909) true).map Grid.toRows)
private def box30327_6_gram15_right : Option (Grid 12) := box30327_6_gram15_rightRows.map Grid.ofRows
private theorem box30327_6_gram15_right_eq : splitChild? row30327Orientation.signs box30327_6_gram15_run0 0 0 0 5 (183085206186909) true = box30327_6_gram15_right := by decide +kernel

private def box30327_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram15_left.bind (run row30327Orientation.signs 2 0x80528250))).map Grid.toRows)
private def box30327_6_gram16_run0 : Option (Grid 12) := box30327_6_gram16_run0Rows.map Grid.ofRows
private theorem box30327_6_gram16_run0_eq : (box30327_6_gram15_left.bind (run row30327Orientation.signs 2 0x80528250)) = box30327_6_gram16_run0 := by decide +kernel

private theorem box30327_6_gram16_run : box30327_6_gram15_left.bind (run row30327Orientation.signs 2 0x80528250) = box30327_6_gram16_run0 :=
  box30327_6_gram16_run0_eq

def box30327_6_gram16 : Tree 12 := .close 2 0x80528250
private theorem box30327_6_gram16_checked : box30327_6_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram16_run (by decide +kernel)

private def box30327_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram15_right.bind (run row30327Orientation.signs 10 0x5280825082108052821081a52185a15281502150))).map Grid.toRows)
private def box30327_6_gram17_run0 : Option (Grid 12) := box30327_6_gram17_run0Rows.map Grid.ofRows
private theorem box30327_6_gram17_run0_eq : (box30327_6_gram15_right.bind (run row30327Orientation.signs 10 0x5280825082108052821081a52185a15281502150)) = box30327_6_gram17_run0 := by decide +kernel

private theorem box30327_6_gram17_run : box30327_6_gram15_right.bind (run row30327Orientation.signs 10 0x5280825082108052821081a52185a15281502150) = box30327_6_gram17_run0 :=
  box30327_6_gram17_run0_eq

def box30327_6_gram17 : Tree 12 := .close 10 0x5280825082108052821081a52185a15281502150
private theorem box30327_6_gram17_checked : box30327_6_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box30327_6_gram17_run (by decide +kernel)

def box30327_6_gram15 : Tree 12 := .split 1 0x8210 0 5 (183085206186909) box30327_6_gram16 box30327_6_gram17
private theorem box30327_6_gram15_checked : box30327_6_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram15_run box30327_6_gram15_left_eq box30327_6_gram15_right_eq box30327_6_gram16_checked box30327_6_gram17_checked

def box30327_6_gram13 : Tree 12 := .split 1 0x2150 0 8 (66641564686244) box30327_6_gram14 box30327_6_gram15
private theorem box30327_6_gram13_checked : box30327_6_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram13_run box30327_6_gram13_left_eq box30327_6_gram13_right_eq box30327_6_gram14_checked box30327_6_gram15_checked

def box30327_6_gram11 : Tree 12 := .split 0 0x0 0 5 (159796477886776) box30327_6_gram12 box30327_6_gram13
private theorem box30327_6_gram11_checked : box30327_6_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box30327_6_gram11_run box30327_6_gram11_left_eq box30327_6_gram11_right_eq box30327_6_gram12_checked box30327_6_gram13_checked

private theorem box30327_6_gram18_run : box30327_6_gram10_right.bind (run row30327Orientation.signs 0 0x0) = box30327_6_gram10_right :=
  run_from_zero row30327Orientation.signs 0 box30327_6_gram10_right

private def box30327_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram10_right 0 0 0 5 (159796477886776) false).map Grid.toRows)
private def box30327_6_gram18_left : Option (Grid 12) := box30327_6_gram18_leftRows.map Grid.ofRows
private theorem box30327_6_gram18_left_eq : splitChild? row30327Orientation.signs box30327_6_gram10_right 0 0 0 5 (159796477886776) false = box30327_6_gram18_left := by decide +kernel

private def box30327_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram10_right 0 0 0 5 (159796477886776) true).map Grid.toRows)
private def box30327_6_gram18_right : Option (Grid 12) := box30327_6_gram18_rightRows.map Grid.ofRows
private theorem box30327_6_gram18_right_eq : splitChild? row30327Orientation.signs box30327_6_gram10_right 0 0 0 5 (159796477886776) true = box30327_6_gram18_right := by decide +kernel

private def box30327_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram18_left.bind (run row30327Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30327_6_gram19_run0 : Option (Grid 12) := box30327_6_gram19_run0Rows.map Grid.ofRows
private theorem box30327_6_gram19_run0_eq : (box30327_6_gram18_left.bind (run row30327Orientation.signs 1 0x6052)) = box30327_6_gram19_run0 := by decide +kernel

private theorem box30327_6_gram19_run : box30327_6_gram18_left.bind (run row30327Orientation.signs 1 0x6052) = box30327_6_gram19_run0 :=
  box30327_6_gram19_run0_eq

private def box30327_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram19_run0 0 0 0 8 (159796477886776) false).map Grid.toRows)
private def box30327_6_gram19_left : Option (Grid 12) := box30327_6_gram19_leftRows.map Grid.ofRows
private theorem box30327_6_gram19_left_eq : splitChild? row30327Orientation.signs box30327_6_gram19_run0 0 0 0 8 (159796477886776) false = box30327_6_gram19_left := by decide +kernel

private def box30327_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram19_run0 0 0 0 8 (159796477886776) true).map Grid.toRows)
private def box30327_6_gram19_right : Option (Grid 12) := box30327_6_gram19_rightRows.map Grid.ofRows
private theorem box30327_6_gram19_right_eq : splitChild? row30327Orientation.signs box30327_6_gram19_run0 0 0 0 8 (159796477886776) true = box30327_6_gram19_right := by decide +kernel

private theorem box30327_6_gram20_run : box30327_6_gram19_left.bind (run row30327Orientation.signs 0 0x0) = box30327_6_gram19_left :=
  run_from_zero row30327Orientation.signs 0 box30327_6_gram19_left

private def box30327_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram19_left 0 0 0 5 (136507749586643) false).map Grid.toRows)
private def box30327_6_gram20_left : Option (Grid 12) := box30327_6_gram20_leftRows.map Grid.ofRows
private theorem box30327_6_gram20_left_eq : splitChild? row30327Orientation.signs box30327_6_gram19_left 0 0 0 5 (136507749586643) false = box30327_6_gram20_left := by decide +kernel

private def box30327_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram19_left 0 0 0 5 (136507749586643) true).map Grid.toRows)
private def box30327_6_gram20_right : Option (Grid 12) := box30327_6_gram20_rightRows.map Grid.ofRows
private theorem box30327_6_gram20_right_eq : splitChild? row30327Orientation.signs box30327_6_gram19_left 0 0 0 5 (136507749586643) true = box30327_6_gram20_right := by decide +kernel

private def box30327_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram20_left.bind (run row30327Orientation.signs 4 0x5082825082102150))).map Grid.toRows)
private def box30327_6_gram21_run0 : Option (Grid 12) := box30327_6_gram21_run0Rows.map Grid.ofRows
private theorem box30327_6_gram21_run0_eq : (box30327_6_gram20_left.bind (run row30327Orientation.signs 4 0x5082825082102150)) = box30327_6_gram21_run0 := by decide +kernel

private theorem box30327_6_gram21_run : box30327_6_gram20_left.bind (run row30327Orientation.signs 4 0x5082825082102150) = box30327_6_gram21_run0 :=
  box30327_6_gram21_run0_eq

def box30327_6_gram21 : Tree 12 := .close 4 0x5082825082102150
private theorem box30327_6_gram21_checked : box30327_6_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram21_run (by decide +kernel)

private def box30327_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram20_right.bind (run row30327Orientation.signs 8 0x52808250508280528250821081502150))).map Grid.toRows)
private def box30327_6_gram22_run0 : Option (Grid 12) := box30327_6_gram22_run0Rows.map Grid.ofRows
private theorem box30327_6_gram22_run0_eq : (box30327_6_gram20_right.bind (run row30327Orientation.signs 8 0x52808250508280528250821081502150)) = box30327_6_gram22_run0 := by decide +kernel

private theorem box30327_6_gram22_run : box30327_6_gram20_right.bind (run row30327Orientation.signs 8 0x52808250508280528250821081502150) = box30327_6_gram22_run0 :=
  box30327_6_gram22_run0_eq

def box30327_6_gram22 : Tree 12 := .close 8 0x52808250508280528250821081502150
private theorem box30327_6_gram22_checked : box30327_6_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box30327_6_gram22_run (by decide +kernel)

def box30327_6_gram20 : Tree 12 := .split 0 0x0 0 5 (136507749586643) box30327_6_gram21 box30327_6_gram22
private theorem box30327_6_gram20_checked : box30327_6_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box30327_6_gram20_run box30327_6_gram20_left_eq box30327_6_gram20_right_eq box30327_6_gram21_checked box30327_6_gram22_checked

private theorem box30327_6_gram23_run : box30327_6_gram19_right.bind (run row30327Orientation.signs 0 0x0) = box30327_6_gram19_right :=
  run_from_zero row30327Orientation.signs 0 box30327_6_gram19_right

private def box30327_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram19_right 0 0 0 8 (183085206186909) false).map Grid.toRows)
private def box30327_6_gram23_left : Option (Grid 12) := box30327_6_gram23_leftRows.map Grid.ofRows
private theorem box30327_6_gram23_left_eq : splitChild? row30327Orientation.signs box30327_6_gram19_right 0 0 0 8 (183085206186909) false = box30327_6_gram23_left := by decide +kernel

private def box30327_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram19_right 0 0 0 8 (183085206186909) true).map Grid.toRows)
private def box30327_6_gram23_right : Option (Grid 12) := box30327_6_gram23_rightRows.map Grid.ofRows
private theorem box30327_6_gram23_right_eq : splitChild? row30327Orientation.signs box30327_6_gram19_right 0 0 0 8 (183085206186909) true = box30327_6_gram23_right := by decide +kernel

private def box30327_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram23_left.bind (run row30327Orientation.signs 1 0x3180))).map Grid.toRows)
private def box30327_6_gram24_run0 : Option (Grid 12) := box30327_6_gram24_run0Rows.map Grid.ofRows
private theorem box30327_6_gram24_run0_eq : (box30327_6_gram23_left.bind (run row30327Orientation.signs 1 0x3180)) = box30327_6_gram24_run0 := by decide +kernel

private theorem box30327_6_gram24_run : box30327_6_gram23_left.bind (run row30327Orientation.signs 1 0x3180) = box30327_6_gram24_run0 :=
  box30327_6_gram24_run0_eq

private def box30327_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram24_run0 0 0 0 5 (136507749586643) false).map Grid.toRows)
private def box30327_6_gram24_left : Option (Grid 12) := box30327_6_gram24_leftRows.map Grid.ofRows
private theorem box30327_6_gram24_left_eq : splitChild? row30327Orientation.signs box30327_6_gram24_run0 0 0 0 5 (136507749586643) false = box30327_6_gram24_left := by decide +kernel

private def box30327_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram24_run0 0 0 0 5 (136507749586643) true).map Grid.toRows)
private def box30327_6_gram24_right : Option (Grid 12) := box30327_6_gram24_rightRows.map Grid.ofRows
private theorem box30327_6_gram24_right_eq : splitChild? row30327Orientation.signs box30327_6_gram24_run0 0 0 0 5 (136507749586643) true = box30327_6_gram24_right := by decide +kernel

private def box30327_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram24_left.bind (run row30327Orientation.signs 5 0x80535380531031505310))).map Grid.toRows)
private def box30327_6_gram25_run0 : Option (Grid 12) := box30327_6_gram25_run0Rows.map Grid.ofRows
private theorem box30327_6_gram25_run0_eq : (box30327_6_gram24_left.bind (run row30327Orientation.signs 5 0x80535380531031505310)) = box30327_6_gram25_run0 := by decide +kernel

private theorem box30327_6_gram25_run : box30327_6_gram24_left.bind (run row30327Orientation.signs 5 0x80535380531031505310) = box30327_6_gram25_run0 :=
  box30327_6_gram25_run0_eq

def box30327_6_gram25 : Tree 12 := .close 5 0x80535380531031505310
private theorem box30327_6_gram25_checked : box30327_6_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram25_run (by decide +kernel)

private def box30327_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram24_right.bind (run row30327Orientation.signs 23 0x32a443804210a3b5405254313150534042a6438564a2543131b043805310421042a640a6b085a085605240512150))).map Grid.toRows)
private def box30327_6_gram26_run0 : Option (Grid 12) := box30327_6_gram26_run0Rows.map Grid.ofRows
private theorem box30327_6_gram26_run0_eq : (box30327_6_gram24_right.bind (run row30327Orientation.signs 23 0x32a443804210a3b5405254313150534042a6438564a2543131b043805310421042a640a6b085a085605240512150)) = box30327_6_gram26_run0 := by decide +kernel

private theorem box30327_6_gram26_run : box30327_6_gram24_right.bind (run row30327Orientation.signs 23 0x32a443804210a3b5405254313150534042a6438564a2543131b043805310421042a640a6b085a085605240512150) = box30327_6_gram26_run0 :=
  box30327_6_gram26_run0_eq

private def box30327_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram26_run0 0 0 0 5 (148152113736709) false).map Grid.toRows)
private def box30327_6_gram26_left : Option (Grid 12) := box30327_6_gram26_leftRows.map Grid.ofRows
private theorem box30327_6_gram26_left_eq : splitChild? row30327Orientation.signs box30327_6_gram26_run0 0 0 0 5 (148152113736709) false = box30327_6_gram26_left := by decide +kernel

private def box30327_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram26_run0 0 0 0 5 (148152113736709) true).map Grid.toRows)
private def box30327_6_gram26_right : Option (Grid 12) := box30327_6_gram26_rightRows.map Grid.ofRows
private theorem box30327_6_gram26_right_eq : splitChild? row30327Orientation.signs box30327_6_gram26_run0 0 0 0 5 (148152113736709) true = box30327_6_gram26_right := by decide +kernel

private def box30327_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram26_left.bind (run row30327Orientation.signs 32 0x6497749674a5769475b374b3b45364a2543176a053803120421074a9a4b8b3a853a8a2b5b485a3854385b2853285b28470b3a083b453b0538053a08240525431538082503150215053408230))).map Grid.toRows)
private def box30327_6_gram27_run0 : Option (Grid 12) := box30327_6_gram27_run0Rows.map Grid.ofRows
private theorem box30327_6_gram27_run0_eq : (box30327_6_gram26_left.bind (run row30327Orientation.signs 32 0x6497749674a5769475b374b3b45364a2543176a053803120421074a9a4b8b3a853a8a2b5b485a3854385b2853285b28470b3a083b453b0538053a08240525431538082503150215053408230)) = box30327_6_gram27_run0 := by decide +kernel

private def box30327_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram27_run0.bind (run row30327Orientation.signs 6 0x6497749674a5769475b374b3))).map Grid.toRows)
private def box30327_6_gram27_run32 : Option (Grid 12) := box30327_6_gram27_run32Rows.map Grid.ofRows
private theorem box30327_6_gram27_run32_eq : (box30327_6_gram27_run0.bind (run row30327Orientation.signs 6 0x6497749674a5769475b374b3)) = box30327_6_gram27_run32 := by decide +kernel

private theorem box30327_6_gram27_run : box30327_6_gram26_left.bind (run row30327Orientation.signs 38 0x6497749674a5769475b374b3b45364a2543176a053803120421074a9a4b8b3a853a8a2b5b485a3854385b2853285b28470b3a083b453b0538053a08240525431538082503150215053408230) = box30327_6_gram27_run32 :=
  run_from_eq row30327Orientation.signs 32 6 0x6497749674a5769475b374b3b45364a2543176a053803120421074a9a4b8b3a853a8a2b5b485a3854385b2853285b28470b3a083b453b0538053a08240525431538082503150215053408230 box30327_6_gram27_run0_eq (box30327_6_gram27_run32_eq)

def box30327_6_gram27 : Tree 12 := .close 38 0x6497749674a5769475b374b3b45364a2543176a053803120421074a9a4b8b3a853a8a2b5b485a3854385b2853285b28470b3a083b453b0538053a08240525431538082503150215053408230
private theorem box30327_6_gram27_checked : box30327_6_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram27_run (by decide +kernel)

private def box30327_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram26_right.bind (run row30327Orientation.signs 25 0x64977496769464a276a074a0421074a9a4b8b485a05470b34052a9425410b085a085605240524051b4315431315021505320))).map Grid.toRows)
private def box30327_6_gram28_run0 : Option (Grid 12) := box30327_6_gram28_run0Rows.map Grid.ofRows
private theorem box30327_6_gram28_run0_eq : (box30327_6_gram26_right.bind (run row30327Orientation.signs 25 0x64977496769464a276a074a0421074a9a4b8b485a05470b34052a9425410b085a085605240524051b4315431315021505320)) = box30327_6_gram28_run0 := by decide +kernel

private theorem box30327_6_gram28_run : box30327_6_gram26_right.bind (run row30327Orientation.signs 25 0x64977496769464a276a074a0421074a9a4b8b485a05470b34052a9425410b085a085605240524051b4315431315021505320) = box30327_6_gram28_run0 :=
  box30327_6_gram28_run0_eq

def box30327_6_gram28 : Tree 12 := .close 25 0x64977496769464a276a074a0421074a9a4b8b485a05470b34052a9425410b085a085605240524051b4315431315021505320
private theorem box30327_6_gram28_checked : box30327_6_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box30327_6_gram28_run (by decide +kernel)

def box30327_6_gram26 : Tree 12 := .split 23 0x32a443804210a3b5405254313150534042a6438564a2543131b043805310421042a640a6b085a085605240512150 0 5 (148152113736709) box30327_6_gram27 box30327_6_gram28
private theorem box30327_6_gram26_checked : box30327_6_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram26_run box30327_6_gram26_left_eq box30327_6_gram26_right_eq box30327_6_gram27_checked box30327_6_gram28_checked

def box30327_6_gram24 : Tree 12 := .split 1 0x3180 0 5 (136507749586643) box30327_6_gram25 box30327_6_gram26
private theorem box30327_6_gram24_checked : box30327_6_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box30327_6_gram24_run box30327_6_gram24_left_eq box30327_6_gram24_right_eq box30327_6_gram25_checked box30327_6_gram26_checked

private def box30327_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram23_right.bind (run row30327Orientation.signs 6 0x43803180408581b331808130))).map Grid.toRows)
private def box30327_6_gram29_run0 : Option (Grid 12) := box30327_6_gram29_run0Rows.map Grid.ofRows
private theorem box30327_6_gram29_run0_eq : (box30327_6_gram23_right.bind (run row30327Orientation.signs 6 0x43803180408581b331808130)) = box30327_6_gram29_run0 := by decide +kernel

private theorem box30327_6_gram29_run : box30327_6_gram23_right.bind (run row30327Orientation.signs 6 0x43803180408581b331808130) = box30327_6_gram29_run0 :=
  box30327_6_gram29_run0_eq

private def box30327_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram29_run0 0 0 0 5 (136507749586643) false).map Grid.toRows)
private def box30327_6_gram29_left : Option (Grid 12) := box30327_6_gram29_leftRows.map Grid.ofRows
private theorem box30327_6_gram29_left_eq : splitChild? row30327Orientation.signs box30327_6_gram29_run0 0 0 0 5 (136507749586643) false = box30327_6_gram29_left := by decide +kernel

private def box30327_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram29_run0 0 0 0 5 (136507749586643) true).map Grid.toRows)
private def box30327_6_gram29_right : Option (Grid 12) := box30327_6_gram29_rightRows.map Grid.ofRows
private theorem box30327_6_gram29_right_eq : splitChild? row30327Orientation.signs box30327_6_gram29_run0 0 0 0 5 (136507749586643) true = box30327_6_gram29_right := by decide +kernel

private def box30327_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram29_left.bind (run row30327Orientation.signs 32 0x6497749674a5769475b374b364a2543176a0531074a9a4b8b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9825431b2318230532031204210b3a8a3854385b083a0835431325053203120a38543853251b43154315320312053a8a3b54385325154313150532032103251315021505310))).map Grid.toRows)
private def box30327_6_gram30_run0 : Option (Grid 12) := box30327_6_gram30_run0Rows.map Grid.ofRows
private theorem box30327_6_gram30_run0_eq : (box30327_6_gram29_left.bind (run row30327Orientation.signs 32 0x6497749674a5769475b374b364a2543176a0531074a9a4b8b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9825431b2318230532031204210b3a8a3854385b083a0835431325053203120a38543853251b43154315320312053a8a3b54385325154313150532032103251315021505310)) = box30327_6_gram30_run0 := by decide +kernel

private def box30327_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram30_run0.bind (run row30327Orientation.signs 29 0x6497749674a5769475b374b364a2543176a0531074a9a4b8b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9825431b231))).map Grid.toRows)
private def box30327_6_gram30_run32 : Option (Grid 12) := box30327_6_gram30_run32Rows.map Grid.ofRows
private theorem box30327_6_gram30_run32_eq : (box30327_6_gram30_run0.bind (run row30327Orientation.signs 29 0x6497749674a5769475b374b364a2543176a0531074a9a4b8b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9825431b231)) = box30327_6_gram30_run32 := by decide +kernel

private theorem box30327_6_gram30_run : box30327_6_gram29_left.bind (run row30327Orientation.signs 61 0x6497749674a5769475b374b364a2543176a0531074a9a4b8b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9825431b2318230532031204210b3a8a3854385b083a0835431325053203120a38543853251b43154315320312053a8a3b54385325154313150532032103251315021505310) = box30327_6_gram30_run32 :=
  run_from_eq row30327Orientation.signs 32 29 0x6497749674a5769475b374b364a2543176a0531074a9a4b8b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9825431b2318230532031204210b3a8a3854385b083a0835431325053203120a38543853251b43154315320312053a8a3b54385325154313150532032103251315021505310 box30327_6_gram30_run0_eq (box30327_6_gram30_run32_eq)

def box30327_6_gram30 : Tree 12 := .close 61 0x6497749674a5769475b374b364a2543176a0531074a9a4b8b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9825431b2318230532031204210b3a8a3854385b083a0835431325053203120a38543853251b43154315320312053a8a3b54385325154313150532032103251315021505310
private theorem box30327_6_gram30_checked : box30327_6_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram30_run (by decide +kernel)

private def box30327_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram29_right.bind (run row30327Orientation.signs 32 0x74a67496769476a074a064977496769470b364a276a074a074a9b3a842a6a385a084a354a25470b3b04364a2a9425320a4b8b485438532a4a35443805340b43054105310421042a6b085a0854085605240512150))).map Grid.toRows)
private def box30327_6_gram31_run0 : Option (Grid 12) := box30327_6_gram31_run0Rows.map Grid.ofRows
private theorem box30327_6_gram31_run0_eq : (box30327_6_gram29_right.bind (run row30327Orientation.signs 32 0x74a67496769476a074a064977496769470b364a276a074a074a9b3a842a6a385a084a354a25470b3b04364a2a9425320a4b8b485438532a4a35443805340b43054105310421042a6b085a0854085605240512150)) = box30327_6_gram31_run0 := by decide +kernel

private def box30327_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram31_run0.bind (run row30327Orientation.signs 10 0x74a67496769476a074a064977496769470b364a2))).map Grid.toRows)
private def box30327_6_gram31_run32 : Option (Grid 12) := box30327_6_gram31_run32Rows.map Grid.ofRows
private theorem box30327_6_gram31_run32_eq : (box30327_6_gram31_run0.bind (run row30327Orientation.signs 10 0x74a67496769476a074a064977496769470b364a2)) = box30327_6_gram31_run32 := by decide +kernel

private theorem box30327_6_gram31_run : box30327_6_gram29_right.bind (run row30327Orientation.signs 42 0x74a67496769476a074a064977496769470b364a276a074a074a9b3a842a6a385a084a354a25470b3b04364a2a9425320a4b8b485438532a4a35443805340b43054105310421042a6b085a0854085605240512150) = box30327_6_gram31_run32 :=
  run_from_eq row30327Orientation.signs 32 10 0x74a67496769476a074a064977496769470b364a276a074a074a9b3a842a6a385a084a354a25470b3b04364a2a9425320a4b8b485438532a4a35443805340b43054105310421042a6b085a0854085605240512150 box30327_6_gram31_run0_eq (box30327_6_gram31_run32_eq)

def box30327_6_gram31 : Tree 12 := .close 42 0x74a67496769476a074a064977496769470b364a276a074a074a9b3a842a6a385a084a354a25470b3b04364a2a9425320a4b8b485438532a4a35443805340b43054105310421042a6b085a0854085605240512150
private theorem box30327_6_gram31_checked : box30327_6_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box30327_6_gram31_run (by decide +kernel)

def box30327_6_gram29 : Tree 12 := .split 6 0x43803180408581b331808130 0 5 (136507749586643) box30327_6_gram30 box30327_6_gram31
private theorem box30327_6_gram29_checked : box30327_6_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram29_run box30327_6_gram29_left_eq box30327_6_gram29_right_eq box30327_6_gram30_checked box30327_6_gram31_checked

def box30327_6_gram23 : Tree 12 := .split 0 0x0 0 8 (183085206186909) box30327_6_gram24 box30327_6_gram29
private theorem box30327_6_gram23_checked : box30327_6_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram23_run box30327_6_gram23_left_eq box30327_6_gram23_right_eq box30327_6_gram24_checked box30327_6_gram29_checked

def box30327_6_gram19 : Tree 12 := .split 1 0x6052 0 8 (159796477886776) box30327_6_gram20 box30327_6_gram23
private theorem box30327_6_gram19_checked : box30327_6_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box30327_6_gram19_run box30327_6_gram19_left_eq box30327_6_gram19_right_eq box30327_6_gram20_checked box30327_6_gram23_checked

private def box30327_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram18_right.bind (run row30327Orientation.signs 7 0x42a640a660a2a084a05240512150))).map Grid.toRows)
private def box30327_6_gram32_run0 : Option (Grid 12) := box30327_6_gram32_run0Rows.map Grid.ofRows
private theorem box30327_6_gram32_run0_eq : (box30327_6_gram18_right.bind (run row30327Orientation.signs 7 0x42a640a660a2a084a05240512150)) = box30327_6_gram32_run0 := by decide +kernel

private theorem box30327_6_gram32_run : box30327_6_gram18_right.bind (run row30327Orientation.signs 7 0x42a640a660a2a084a05240512150) = box30327_6_gram32_run0 :=
  box30327_6_gram32_run0_eq

private def box30327_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram32_run0 0 0 0 8 (159796477886776) false).map Grid.toRows)
private def box30327_6_gram32_left : Option (Grid 12) := box30327_6_gram32_leftRows.map Grid.ofRows
private theorem box30327_6_gram32_left_eq : splitChild? row30327Orientation.signs box30327_6_gram32_run0 0 0 0 8 (159796477886776) false = box30327_6_gram32_left := by decide +kernel

private def box30327_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram32_run0 0 0 0 8 (159796477886776) true).map Grid.toRows)
private def box30327_6_gram32_right : Option (Grid 12) := box30327_6_gram32_rightRows.map Grid.ofRows
private theorem box30327_6_gram32_right_eq : splitChild? row30327Orientation.signs box30327_6_gram32_run0 0 0 0 8 (159796477886776) true = box30327_6_gram32_right := by decide +kernel

private def box30327_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram32_left.bind (run row30327Orientation.signs 1 0x4210))).map Grid.toRows)
private def box30327_6_gram33_run0 : Option (Grid 12) := box30327_6_gram33_run0Rows.map Grid.ofRows
private theorem box30327_6_gram33_run0_eq : (box30327_6_gram32_left.bind (run row30327Orientation.signs 1 0x4210)) = box30327_6_gram33_run0 := by decide +kernel

private theorem box30327_6_gram33_run : box30327_6_gram32_left.bind (run row30327Orientation.signs 1 0x4210) = box30327_6_gram33_run0 :=
  box30327_6_gram33_run0_eq

private def box30327_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram33_run0 0 0 0 5 (183085206186909) false).map Grid.toRows)
private def box30327_6_gram33_left : Option (Grid 12) := box30327_6_gram33_leftRows.map Grid.ofRows
private theorem box30327_6_gram33_left_eq : splitChild? row30327Orientation.signs box30327_6_gram33_run0 0 0 0 5 (183085206186909) false = box30327_6_gram33_left := by decide +kernel

private def box30327_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram33_run0 0 0 0 5 (183085206186909) true).map Grid.toRows)
private def box30327_6_gram33_right : Option (Grid 12) := box30327_6_gram33_rightRows.map Grid.ofRows
private theorem box30327_6_gram33_right_eq : splitChild? row30327Orientation.signs box30327_6_gram33_run0 0 0 0 5 (183085206186909) true = box30327_6_gram33_right := by decide +kernel

private def box30327_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram33_left.bind (run row30327Orientation.signs 32 0x5041542042a664a2405254104210a4b842a6b485a48540515410b4a5405240515410421042a64052541064a2405240515410421042a640a6a08564a2605221506520))).map Grid.toRows)
private def box30327_6_gram34_run0 : Option (Grid 12) := box30327_6_gram34_run0Rows.map Grid.ofRows
private theorem box30327_6_gram34_run0_eq : (box30327_6_gram33_left.bind (run row30327Orientation.signs 32 0x5041542042a664a2405254104210a4b842a6b485a48540515410b4a5405240515410421042a64052541064a2405240515410421042a640a6a08564a2605221506520)) = box30327_6_gram34_run0 := by decide +kernel

private def box30327_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram34_run0.bind (run row30327Orientation.signs 1 0x5041))).map Grid.toRows)
private def box30327_6_gram34_run32 : Option (Grid 12) := box30327_6_gram34_run32Rows.map Grid.ofRows
private theorem box30327_6_gram34_run32_eq : (box30327_6_gram34_run0.bind (run row30327Orientation.signs 1 0x5041)) = box30327_6_gram34_run32 := by decide +kernel

private theorem box30327_6_gram34_run : box30327_6_gram33_left.bind (run row30327Orientation.signs 33 0x5041542042a664a2405254104210a4b842a6b485a48540515410b4a5405240515410421042a64052541064a2405240515410421042a640a6a08564a2605221506520) = box30327_6_gram34_run32 :=
  run_from_eq row30327Orientation.signs 32 1 0x5041542042a664a2405254104210a4b842a6b485a48540515410b4a5405240515410421042a64052541064a2405240515410421042a640a6a08564a2605221506520 box30327_6_gram34_run0_eq (box30327_6_gram34_run32_eq)

def box30327_6_gram34 : Tree 12 := .close 33 0x5041542042a664a2405254104210a4b842a6b485a48540515410b4a5405240515410421042a64052541064a2405240515410421042a640a6a08564a2605221506520
private theorem box30327_6_gram34_checked : box30327_6_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram34_run (by decide +kernel)

private def box30327_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram33_right.bind (run row30327Orientation.signs 18 0x5041542042a664a2405240514250541040a240515410421042a640a6a08564a260a2a052))).map Grid.toRows)
private def box30327_6_gram35_run0 : Option (Grid 12) := box30327_6_gram35_run0Rows.map Grid.ofRows
private theorem box30327_6_gram35_run0_eq : (box30327_6_gram33_right.bind (run row30327Orientation.signs 18 0x5041542042a664a2405240514250541040a240515410421042a640a6a08564a260a2a052)) = box30327_6_gram35_run0 := by decide +kernel

private theorem box30327_6_gram35_run : box30327_6_gram33_right.bind (run row30327Orientation.signs 18 0x5041542042a664a2405240514250541040a240515410421042a640a6a08564a260a2a052) = box30327_6_gram35_run0 :=
  box30327_6_gram35_run0_eq

def box30327_6_gram35 : Tree 12 := .close 18 0x5041542042a664a2405240514250541040a240515410421042a640a6a08564a260a2a052
private theorem box30327_6_gram35_checked : box30327_6_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box30327_6_gram35_run (by decide +kernel)

def box30327_6_gram33 : Tree 12 := .split 1 0x4210 0 5 (183085206186909) box30327_6_gram34 box30327_6_gram35
private theorem box30327_6_gram33_checked : box30327_6_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box30327_6_gram33_run box30327_6_gram33_left_eq box30327_6_gram33_right_eq box30327_6_gram34_checked box30327_6_gram35_checked

private def box30327_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram32_right.bind (run row30327Orientation.signs 21 0x31b0b04342a0438053405320b4854385b085a08532a470b3405150414380314054104210b08540854380))).map Grid.toRows)
private def box30327_6_gram36_run0 : Option (Grid 12) := box30327_6_gram36_run0Rows.map Grid.ofRows
private theorem box30327_6_gram36_run0_eq : (box30327_6_gram32_right.bind (run row30327Orientation.signs 21 0x31b0b04342a0438053405320b4854385b085a08532a470b3405150414380314054104210b08540854380)) = box30327_6_gram36_run0 := by decide +kernel

private theorem box30327_6_gram36_run : box30327_6_gram32_right.bind (run row30327Orientation.signs 21 0x31b0b04342a0438053405320b4854385b085a08532a470b3405150414380314054104210b08540854380) = box30327_6_gram36_run0 :=
  box30327_6_gram36_run0_eq

private def box30327_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram36_run0 0 0 0 8 (183085206186909) false).map Grid.toRows)
private def box30327_6_gram36_left : Option (Grid 12) := box30327_6_gram36_leftRows.map Grid.ofRows
private theorem box30327_6_gram36_left_eq : splitChild? row30327Orientation.signs box30327_6_gram36_run0 0 0 0 8 (183085206186909) false = box30327_6_gram36_left := by decide +kernel

private def box30327_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_6_gram36_run0 0 0 0 8 (183085206186909) true).map Grid.toRows)
private def box30327_6_gram36_right : Option (Grid 12) := box30327_6_gram36_rightRows.map Grid.ofRows
private theorem box30327_6_gram36_right_eq : splitChild? row30327Orientation.signs box30327_6_gram36_run0 0 0 0 8 (183085206186909) true = box30327_6_gram36_right := by decide +kernel

private def box30327_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram36_left.bind (run row30327Orientation.signs 32 0x769464a276a074a042a0a4b842a67496a2b5b485b285a08560a47694825470b364a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a6a2b5b485b285b085a085a384a084a96464a260a24052a94240515041543131b042a043805320a4b8b2a842a640a6b48532a460a4a2548254b04364a260a24051543131b042a043805320a4b8b4854385a08532a4a084b043a3424051b43154314380))).map Grid.toRows)
private def box30327_6_gram37_run0 : Option (Grid 12) := box30327_6_gram37_run0Rows.map Grid.ofRows
private theorem box30327_6_gram37_run0_eq : (box30327_6_gram36_left.bind (run row30327Orientation.signs 32 0x769464a276a074a042a0a4b842a67496a2b5b485b285a08560a47694825470b364a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a6a2b5b485b285b085a085a384a084a96464a260a24052a94240515041543131b042a043805320a4b8b2a842a640a6b48532a460a4a2548254b04364a260a24051543131b042a043805320a4b8b4854385a08532a4a084b043a3424051b43154314380)) = box30327_6_gram37_run0 := by decide +kernel

private def box30327_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram37_run0.bind (run row30327Orientation.signs 32 0x769464a276a074a042a0a4b842a67496a2b5b485b285a08560a47694825470b364a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a6a2b5b485b285b085a085a384a084a96464a260a24052a94240515041543131b042a0))).map Grid.toRows)
private def box30327_6_gram37_run32 : Option (Grid 12) := box30327_6_gram37_run32Rows.map Grid.ofRows
private theorem box30327_6_gram37_run32_eq : (box30327_6_gram37_run0.bind (run row30327Orientation.signs 32 0x769464a276a074a042a0a4b842a67496a2b5b485b285a08560a47694825470b364a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a6a2b5b485b285b085a085a384a084a96464a260a24052a94240515041543131b042a0)) = box30327_6_gram37_run32 := by decide +kernel

private def box30327_6_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram37_run32.bind (run row30327Orientation.signs 18 0x769464a276a074a042a0a4b842a67496a2b5b485b285a08560a47694825470b364a260a2))).map Grid.toRows)
private def box30327_6_gram37_run64 : Option (Grid 12) := box30327_6_gram37_run64Rows.map Grid.ofRows
private theorem box30327_6_gram37_run64_eq : (box30327_6_gram37_run32.bind (run row30327Orientation.signs 18 0x769464a276a074a042a0a4b842a67496a2b5b485b285a08560a47694825470b364a260a2)) = box30327_6_gram37_run64 := by decide +kernel

private theorem box30327_6_gram37_run : box30327_6_gram36_left.bind (run row30327Orientation.signs 82 0x769464a276a074a042a0a4b842a67496a2b5b485b285a08560a47694825470b364a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a6a2b5b485b285b085a085a384a084a96464a260a24052a94240515041543131b042a043805320a4b8b2a842a640a6b48532a460a4a2548254b04364a260a24051543131b042a043805320a4b8b4854385a08532a4a084b043a3424051b43154314380) = box30327_6_gram37_run64 :=
  run_from_eq row30327Orientation.signs 32 50 0x769464a276a074a042a0a4b842a67496a2b5b485b285a08560a47694825470b364a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a6a2b5b485b285b085a085a384a084a96464a260a24052a94240515041543131b042a043805320a4b8b2a842a640a6b48532a460a4a2548254b04364a260a24051543131b042a043805320a4b8b4854385a08532a4a084b043a3424051b43154314380 box30327_6_gram37_run0_eq (run_from_eq row30327Orientation.signs 32 18 0x769464a276a074a042a0a4b842a67496a2b5b485b285a08560a47694825470b364a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a6a2b5b485b285b085a085a384a084a96464a260a24052a94240515041543131b042a0 box30327_6_gram37_run32_eq (box30327_6_gram37_run64_eq))

def box30327_6_gram37 : Tree 12 := .close 82 0x769464a276a074a042a0a4b842a67496a2b5b485b285a08560a47694825470b364a260a24052a04240515041543131b076a074a042a04380532074a9a4b853a842a6a2b5b485b285b085a085a384a084a96464a260a24052a94240515041543131b042a043805320a4b8b2a842a640a6b48532a460a4a2548254b04364a260a24051543131b042a043805320a4b8b4854385a08532a4a084b043a3424051b43154314380
private theorem box30327_6_gram37_checked : box30327_6_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box30327_6_gram37_run (by decide +kernel)

private def box30327_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_6_gram36_right.bind (run row30327Orientation.signs 1 0x4085))).map Grid.toRows)
private def box30327_6_gram38_run0 : Option (Grid 12) := box30327_6_gram38_run0Rows.map Grid.ofRows
private theorem box30327_6_gram38_run0_eq : (box30327_6_gram36_right.bind (run row30327Orientation.signs 1 0x4085)) = box30327_6_gram38_run0 := by decide +kernel

private theorem box30327_6_gram38_run : box30327_6_gram36_right.bind (run row30327Orientation.signs 1 0x4085) = box30327_6_gram38_run0 :=
  box30327_6_gram38_run0_eq

def box30327_6_gram38 : Tree 12 := .close 1 0x4085
private theorem box30327_6_gram38_checked : box30327_6_gram38.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box30327_6_gram38_run (by decide +kernel)

def box30327_6_gram36 : Tree 12 := .split 21 0x31b0b04342a0438053405320b4854385b085a08532a470b3405150414380314054104210b08540854380 0 8 (183085206186909) box30327_6_gram37 box30327_6_gram38
private theorem box30327_6_gram36_checked : box30327_6_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram36_run box30327_6_gram36_left_eq box30327_6_gram36_right_eq box30327_6_gram37_checked box30327_6_gram38_checked

def box30327_6_gram32 : Tree 12 := .split 7 0x42a640a660a2a084a05240512150 0 8 (159796477886776) box30327_6_gram33 box30327_6_gram36
private theorem box30327_6_gram32_checked : box30327_6_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram32_run box30327_6_gram32_left_eq box30327_6_gram32_right_eq box30327_6_gram33_checked box30327_6_gram36_checked

def box30327_6_gram18 : Tree 12 := .split 0 0x0 0 5 (159796477886776) box30327_6_gram19 box30327_6_gram32
private theorem box30327_6_gram18_checked : box30327_6_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram18_run box30327_6_gram18_left_eq box30327_6_gram18_right_eq box30327_6_gram19_checked box30327_6_gram32_checked

def box30327_6_gram10 : Tree 12 := .split 0 0x0 0 8 (113219021286510) box30327_6_gram11 box30327_6_gram18
private theorem box30327_6_gram10_checked : box30327_6_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_6_gram10_run box30327_6_gram10_left_eq box30327_6_gram10_right_eq box30327_6_gram11_checked box30327_6_gram18_checked

def box30327_6_gram0 : Tree 12 := .split 7 0x218553b881b582a542a565a254a1 0 5 (113219021286510) box30327_6_gram1 box30327_6_gram10
private theorem box30327_6_gram0_checked : box30327_6_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_6_start = true :=
  Tree.checkToFrom_split_eq box30327_6_gram0_run box30327_6_gram0_left_eq box30327_6_gram0_right_eq box30327_6_gram1_checked box30327_6_gram10_checked

def box30327_6 : CoherenceTree 12 := .box box30327_6_gram0

theorem box30327_6_checked : box30327_6.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30327_6_gram0)
    box30327_6_start_eq box30327_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
