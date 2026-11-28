module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30327_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box30327_5_start : Option (Grid 12) := box30327_5_startRows.map Grid.ofRows
private theorem box30327_5_start_eq : (some (angleStart row30327Pattern row30327Cuts (205635062673177, 206004498580110))) = box30327_5_start := by decide +kernel

private def box30327_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_start.bind (run row30327Orientation.signs 6 0x218553b881b582a542a565a2))).map Grid.toRows)
private def box30327_5_gram0_run0 : Option (Grid 12) := box30327_5_gram0_run0Rows.map Grid.ofRows
private theorem box30327_5_gram0_run0_eq : (box30327_5_start.bind (run row30327Orientation.signs 6 0x218553b881b582a542a565a2)) = box30327_5_gram0_run0 := by decide +kernel

private theorem box30327_5_gram0_run : box30327_5_start.bind (run row30327Orientation.signs 6 0x218553b881b582a542a565a2) = box30327_5_gram0_run0 :=
  box30327_5_gram0_run0_eq

private def box30327_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram0_run0 0 0 0 5 (112494026408898) false).map Grid.toRows)
private def box30327_5_gram0_left : Option (Grid 12) := box30327_5_gram0_leftRows.map Grid.ofRows
private theorem box30327_5_gram0_left_eq : splitChild? row30327Orientation.signs box30327_5_gram0_run0 0 0 0 5 (112494026408898) false = box30327_5_gram0_left := by decide +kernel

private def box30327_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram0_run0 0 0 0 5 (112494026408898) true).map Grid.toRows)
private def box30327_5_gram0_right : Option (Grid 12) := box30327_5_gram0_rightRows.map Grid.ofRows
private theorem box30327_5_gram0_right_eq : splitChild? row30327Orientation.signs box30327_5_gram0_run0 0 0 0 5 (112494026408898) true = box30327_5_gram0_right := by decide +kernel

private def box30327_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram0_left.bind (run row30327Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30327_5_gram1_run0 : Option (Grid 12) := box30327_5_gram1_run0Rows.map Grid.ofRows
private theorem box30327_5_gram1_run0_eq : (box30327_5_gram0_left.bind (run row30327Orientation.signs 2 0x31202150)) = box30327_5_gram1_run0 := by decide +kernel

private theorem box30327_5_gram1_run : box30327_5_gram0_left.bind (run row30327Orientation.signs 2 0x31202150) = box30327_5_gram1_run0 :=
  box30327_5_gram1_run0_eq

private def box30327_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram1_run0 0 0 0 8 (112494026408898) false).map Grid.toRows)
private def box30327_5_gram1_left : Option (Grid 12) := box30327_5_gram1_leftRows.map Grid.ofRows
private theorem box30327_5_gram1_left_eq : splitChild? row30327Orientation.signs box30327_5_gram1_run0 0 0 0 8 (112494026408898) false = box30327_5_gram1_left := by decide +kernel

private def box30327_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram1_run0 0 0 0 8 (112494026408898) true).map Grid.toRows)
private def box30327_5_gram1_right : Option (Grid 12) := box30327_5_gram1_rightRows.map Grid.ofRows
private theorem box30327_5_gram1_right_eq : splitChild? row30327Orientation.signs box30327_5_gram1_run0 0 0 0 8 (112494026408898) true = box30327_5_gram1_right := by decide +kernel

private def box30327_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram1_left.bind (run row30327Orientation.signs 11 0x8130312032a8a3b58053823053203210318081208210))).map Grid.toRows)
private def box30327_5_gram2_run0 : Option (Grid 12) := box30327_5_gram2_run0Rows.map Grid.ofRows
private theorem box30327_5_gram2_run0_eq : (box30327_5_gram1_left.bind (run row30327Orientation.signs 11 0x8130312032a8a3b58053823053203210318081208210)) = box30327_5_gram2_run0 := by decide +kernel

private theorem box30327_5_gram2_run : box30327_5_gram1_left.bind (run row30327Orientation.signs 11 0x8130312032a8a3b58053823053203210318081208210) = box30327_5_gram2_run0 :=
  box30327_5_gram2_run0_eq

def box30327_5_gram2 : Tree 12 := .close 11 0x8130312032a8a3b58053823053203210318081208210
private theorem box30327_5_gram2_checked : box30327_5_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram2_run (by decide +kernel)

private theorem box30327_5_gram3_run : box30327_5_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_5_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_5_gram1_right

private def box30327_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram1_right 0 0 0 5 (65738790323292) false).map Grid.toRows)
private def box30327_5_gram3_left : Option (Grid 12) := box30327_5_gram3_leftRows.map Grid.ofRows
private theorem box30327_5_gram3_left_eq : splitChild? row30327Orientation.signs box30327_5_gram1_right 0 0 0 5 (65738790323292) false = box30327_5_gram3_left := by decide +kernel

private def box30327_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram1_right 0 0 0 5 (65738790323292) true).map Grid.toRows)
private def box30327_5_gram3_right : Option (Grid 12) := box30327_5_gram3_rightRows.map Grid.ofRows
private theorem box30327_5_gram3_right_eq : splitChild? row30327Orientation.signs box30327_5_gram1_right 0 0 0 5 (65738790323292) true = box30327_5_gram3_right := by decide +kernel

private def box30327_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram3_left.bind (run row30327Orientation.signs 5 0x30858053502121505310))).map Grid.toRows)
private def box30327_5_gram4_run0 : Option (Grid 12) := box30327_5_gram4_run0Rows.map Grid.ofRows
private theorem box30327_5_gram4_run0_eq : (box30327_5_gram3_left.bind (run row30327Orientation.signs 5 0x30858053502121505310)) = box30327_5_gram4_run0 := by decide +kernel

private theorem box30327_5_gram4_run : box30327_5_gram3_left.bind (run row30327Orientation.signs 5 0x30858053502121505310) = box30327_5_gram4_run0 :=
  box30327_5_gram4_run0_eq

def box30327_5_gram4 : Tree 12 := .close 5 0x30858053502121505310
private theorem box30327_5_gram4_checked : box30327_5_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram4_run (by decide +kernel)

private def box30327_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram3_right.bind (run row30327Orientation.signs 3 0x312032102150))).map Grid.toRows)
private def box30327_5_gram5_run0 : Option (Grid 12) := box30327_5_gram5_run0Rows.map Grid.ofRows
private theorem box30327_5_gram5_run0_eq : (box30327_5_gram3_right.bind (run row30327Orientation.signs 3 0x312032102150)) = box30327_5_gram5_run0 := by decide +kernel

private theorem box30327_5_gram5_run : box30327_5_gram3_right.bind (run row30327Orientation.signs 3 0x312032102150) = box30327_5_gram5_run0 :=
  box30327_5_gram5_run0_eq

private def box30327_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram5_run0 0 0 0 8 (159249262494504) false).map Grid.toRows)
private def box30327_5_gram5_left : Option (Grid 12) := box30327_5_gram5_leftRows.map Grid.ofRows
private theorem box30327_5_gram5_left_eq : splitChild? row30327Orientation.signs box30327_5_gram5_run0 0 0 0 8 (159249262494504) false = box30327_5_gram5_left := by decide +kernel

private def box30327_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram5_run0 0 0 0 8 (159249262494504) true).map Grid.toRows)
private def box30327_5_gram5_right : Option (Grid 12) := box30327_5_gram5_rightRows.map Grid.ofRows
private theorem box30327_5_gram5_right_eq : splitChild? row30327Orientation.signs box30327_5_gram5_run0 0 0 0 8 (159249262494504) true = box30327_5_gram5_right := by decide +kernel

private def box30327_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram5_left.bind (run row30327Orientation.signs 10 0x8530532032b5b285508380535310b2a831808210))).map Grid.toRows)
private def box30327_5_gram6_run0 : Option (Grid 12) := box30327_5_gram6_run0Rows.map Grid.ofRows
private theorem box30327_5_gram6_run0_eq : (box30327_5_gram5_left.bind (run row30327Orientation.signs 10 0x8530532032b5b285508380535310b2a831808210)) = box30327_5_gram6_run0 := by decide +kernel

private theorem box30327_5_gram6_run : box30327_5_gram5_left.bind (run row30327Orientation.signs 10 0x8530532032b5b285508380535310b2a831808210) = box30327_5_gram6_run0 :=
  box30327_5_gram6_run0_eq

def box30327_5_gram6 : Tree 12 := .close 10 0x8530532032b5b285508380535310b2a831808210
private theorem box30327_5_gram6_checked : box30327_5_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram6_run (by decide +kernel)

private def box30327_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram5_right.bind (run row30327Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30327_5_gram7_run0 : Option (Grid 12) := box30327_5_gram7_run0Rows.map Grid.ofRows
private theorem box30327_5_gram7_run0_eq : (box30327_5_gram5_right.bind (run row30327Orientation.signs 1 0x8130)) = box30327_5_gram7_run0 := by decide +kernel

private theorem box30327_5_gram7_run : box30327_5_gram5_right.bind (run row30327Orientation.signs 1 0x8130) = box30327_5_gram7_run0 :=
  box30327_5_gram7_run0_eq

private def box30327_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram7_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box30327_5_gram7_left : Option (Grid 12) := box30327_5_gram7_leftRows.map Grid.ofRows
private theorem box30327_5_gram7_left_eq : splitChild? row30327Orientation.signs box30327_5_gram7_run0 0 0 0 5 (89116408366095) false = box30327_5_gram7_left := by decide +kernel

private def box30327_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram7_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box30327_5_gram7_right : Option (Grid 12) := box30327_5_gram7_rightRows.map Grid.ofRows
private theorem box30327_5_gram7_right_eq : splitChild? row30327Orientation.signs box30327_5_gram7_run0 0 0 0 5 (89116408366095) true = box30327_5_gram7_right := by decide +kernel

private def box30327_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram7_left.bind (run row30327Orientation.signs 7 0x8053538053203210805321505310))).map Grid.toRows)
private def box30327_5_gram8_run0 : Option (Grid 12) := box30327_5_gram8_run0Rows.map Grid.ofRows
private theorem box30327_5_gram8_run0_eq : (box30327_5_gram7_left.bind (run row30327Orientation.signs 7 0x8053538053203210805321505310)) = box30327_5_gram8_run0 := by decide +kernel

private theorem box30327_5_gram8_run : box30327_5_gram7_left.bind (run row30327Orientation.signs 7 0x8053538053203210805321505310) = box30327_5_gram8_run0 :=
  box30327_5_gram8_run0_eq

def box30327_5_gram8 : Tree 12 := .close 7 0x8053538053203210805321505310
private theorem box30327_5_gram8_checked : box30327_5_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram8_run (by decide +kernel)

private def box30327_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150))).map Grid.toRows)
private def box30327_5_gram9_run0 : Option (Grid 12) := box30327_5_gram9_run0Rows.map Grid.ofRows
private theorem box30327_5_gram9_run0_eq : (box30327_5_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150)) = box30327_5_gram9_run0 := by decide +kernel

private theorem box30327_5_gram9_run : box30327_5_gram7_right.bind (run row30327Orientation.signs 3 0x532032102150) = box30327_5_gram9_run0 :=
  box30327_5_gram9_run0_eq

private def box30327_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram9_run0 0 0 0 8 (182626880537307) false).map Grid.toRows)
private def box30327_5_gram9_left : Option (Grid 12) := box30327_5_gram9_leftRows.map Grid.ofRows
private theorem box30327_5_gram9_left_eq : splitChild? row30327Orientation.signs box30327_5_gram9_run0 0 0 0 8 (182626880537307) false = box30327_5_gram9_left := by decide +kernel

private def box30327_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram9_run0 0 0 0 8 (182626880537307) true).map Grid.toRows)
private def box30327_5_gram9_right : Option (Grid 12) := box30327_5_gram9_rightRows.map Grid.ofRows
private theorem box30327_5_gram9_right_eq : splitChild? row30327Orientation.signs box30327_5_gram9_run0 0 0 0 8 (182626880537307) true = box30327_5_gram9_right := by decide +kernel

private def box30327_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150))).map Grid.toRows)
private def box30327_5_gram10_run0 : Option (Grid 12) := box30327_5_gram10_run0Rows.map Grid.ofRows
private theorem box30327_5_gram10_run0_eq : (box30327_5_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150)) = box30327_5_gram10_run0 := by decide +kernel

private theorem box30327_5_gram10_run : box30327_5_gram9_left.bind (run row30327Orientation.signs 4 0x3251538031808150) = box30327_5_gram10_run0 :=
  box30327_5_gram10_run0_eq

def box30327_5_gram10 : Tree 12 := .close 4 0x3251538031808150
private theorem box30327_5_gram10_checked : box30327_5_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram10_run (by decide +kernel)

private def box30327_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram9_right.bind (run row30327Orientation.signs 6 0x853053203251318081508130))).map Grid.toRows)
private def box30327_5_gram11_run0 : Option (Grid 12) := box30327_5_gram11_run0Rows.map Grid.ofRows
private theorem box30327_5_gram11_run0_eq : (box30327_5_gram9_right.bind (run row30327Orientation.signs 6 0x853053203251318081508130)) = box30327_5_gram11_run0 := by decide +kernel

private theorem box30327_5_gram11_run : box30327_5_gram9_right.bind (run row30327Orientation.signs 6 0x853053203251318081508130) = box30327_5_gram11_run0 :=
  box30327_5_gram11_run0_eq

def box30327_5_gram11 : Tree 12 := .close 6 0x853053203251318081508130
private theorem box30327_5_gram11_checked : box30327_5_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box30327_5_gram11_run (by decide +kernel)

def box30327_5_gram9 : Tree 12 := .split 3 0x532032102150 0 8 (182626880537307) box30327_5_gram10 box30327_5_gram11
private theorem box30327_5_gram9_checked : box30327_5_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram9_run box30327_5_gram9_left_eq box30327_5_gram9_right_eq box30327_5_gram10_checked box30327_5_gram11_checked

def box30327_5_gram7 : Tree 12 := .split 1 0x8130 0 5 (89116408366095) box30327_5_gram8 box30327_5_gram9
private theorem box30327_5_gram7_checked : box30327_5_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram7_run box30327_5_gram7_left_eq box30327_5_gram7_right_eq box30327_5_gram8_checked box30327_5_gram9_checked

def box30327_5_gram5 : Tree 12 := .split 3 0x312032102150 0 8 (159249262494504) box30327_5_gram6 box30327_5_gram7
private theorem box30327_5_gram5_checked : box30327_5_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram5_run box30327_5_gram5_left_eq box30327_5_gram5_right_eq box30327_5_gram6_checked box30327_5_gram7_checked

def box30327_5_gram3 : Tree 12 := .split 0 0x0 0 5 (65738790323292) box30327_5_gram4 box30327_5_gram5
private theorem box30327_5_gram3_checked : box30327_5_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram3_run box30327_5_gram3_left_eq box30327_5_gram3_right_eq box30327_5_gram4_checked box30327_5_gram5_checked

def box30327_5_gram1 : Tree 12 := .split 2 0x31202150 0 8 (112494026408898) box30327_5_gram2 box30327_5_gram3
private theorem box30327_5_gram1_checked : box30327_5_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_5_gram1_run box30327_5_gram1_left_eq box30327_5_gram1_right_eq box30327_5_gram2_checked box30327_5_gram3_checked

private theorem box30327_5_gram12_run : box30327_5_gram0_right.bind (run row30327Orientation.signs 0 0x0) = box30327_5_gram0_right :=
  run_from_zero row30327Orientation.signs 0 box30327_5_gram0_right

private def box30327_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram0_right 0 0 0 8 (112494026408898) false).map Grid.toRows)
private def box30327_5_gram12_left : Option (Grid 12) := box30327_5_gram12_leftRows.map Grid.ofRows
private theorem box30327_5_gram12_left_eq : splitChild? row30327Orientation.signs box30327_5_gram0_right 0 0 0 8 (112494026408898) false = box30327_5_gram12_left := by decide +kernel

private def box30327_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram0_right 0 0 0 8 (112494026408898) true).map Grid.toRows)
private def box30327_5_gram12_right : Option (Grid 12) := box30327_5_gram12_rightRows.map Grid.ofRows
private theorem box30327_5_gram12_right_eq : splitChild? row30327Orientation.signs box30327_5_gram0_right 0 0 0 8 (112494026408898) true = box30327_5_gram12_right := by decide +kernel

private theorem box30327_5_gram13_run : box30327_5_gram12_left.bind (run row30327Orientation.signs 0 0x0) = box30327_5_gram12_left :=
  run_from_zero row30327Orientation.signs 0 box30327_5_gram12_left

private def box30327_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram12_left 0 0 0 5 (159249262494504) false).map Grid.toRows)
private def box30327_5_gram13_left : Option (Grid 12) := box30327_5_gram13_leftRows.map Grid.ofRows
private theorem box30327_5_gram13_left_eq : splitChild? row30327Orientation.signs box30327_5_gram12_left 0 0 0 5 (159249262494504) false = box30327_5_gram13_left := by decide +kernel

private def box30327_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram12_left 0 0 0 5 (159249262494504) true).map Grid.toRows)
private def box30327_5_gram13_right : Option (Grid 12) := box30327_5_gram13_rightRows.map Grid.ofRows
private theorem box30327_5_gram13_right_eq : splitChild? row30327Orientation.signs box30327_5_gram12_left 0 0 0 5 (159249262494504) true = box30327_5_gram13_right := by decide +kernel

private def box30327_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram13_left.bind (run row30327Orientation.signs 3 0x805282102150))).map Grid.toRows)
private def box30327_5_gram14_run0 : Option (Grid 12) := box30327_5_gram14_run0Rows.map Grid.ofRows
private theorem box30327_5_gram14_run0_eq : (box30327_5_gram13_left.bind (run row30327Orientation.signs 3 0x805282102150)) = box30327_5_gram14_run0 := by decide +kernel

private theorem box30327_5_gram14_run : box30327_5_gram13_left.bind (run row30327Orientation.signs 3 0x805282102150) = box30327_5_gram14_run0 :=
  box30327_5_gram14_run0_eq

def box30327_5_gram14 : Tree 12 := .close 3 0x805282102150
private theorem box30327_5_gram14_checked : box30327_5_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram14_run (by decide +kernel)

private def box30327_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram13_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_5_gram15_run0 : Option (Grid 12) := box30327_5_gram15_run0Rows.map Grid.ofRows
private theorem box30327_5_gram15_run0_eq : (box30327_5_gram13_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_5_gram15_run0 := by decide +kernel

private theorem box30327_5_gram15_run : box30327_5_gram13_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_5_gram15_run0 :=
  box30327_5_gram15_run0_eq

private def box30327_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram15_run0 0 0 0 8 (65738790323292) false).map Grid.toRows)
private def box30327_5_gram15_left : Option (Grid 12) := box30327_5_gram15_leftRows.map Grid.ofRows
private theorem box30327_5_gram15_left_eq : splitChild? row30327Orientation.signs box30327_5_gram15_run0 0 0 0 8 (65738790323292) false = box30327_5_gram15_left := by decide +kernel

private def box30327_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram15_run0 0 0 0 8 (65738790323292) true).map Grid.toRows)
private def box30327_5_gram15_right : Option (Grid 12) := box30327_5_gram15_rightRows.map Grid.ofRows
private theorem box30327_5_gram15_right_eq : splitChild? row30327Orientation.signs box30327_5_gram15_run0 0 0 0 8 (65738790323292) true = box30327_5_gram15_right := by decide +kernel

private def box30327_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram15_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_5_gram16_run0 : Option (Grid 12) := box30327_5_gram16_run0Rows.map Grid.ofRows
private theorem box30327_5_gram16_run0_eq : (box30327_5_gram15_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_5_gram16_run0 := by decide +kernel

private theorem box30327_5_gram16_run : box30327_5_gram15_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_5_gram16_run0 :=
  box30327_5_gram16_run0_eq

def box30327_5_gram16 : Tree 12 := .close 2 0x85208210
private theorem box30327_5_gram16_checked : box30327_5_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram16_run (by decide +kernel)

private def box30327_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram15_right.bind (run row30327Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30327_5_gram17_run0 : Option (Grid 12) := box30327_5_gram17_run0Rows.map Grid.ofRows
private theorem box30327_5_gram17_run0_eq : (box30327_5_gram15_right.bind (run row30327Orientation.signs 1 0x8210)) = box30327_5_gram17_run0 := by decide +kernel

private theorem box30327_5_gram17_run : box30327_5_gram15_right.bind (run row30327Orientation.signs 1 0x8210) = box30327_5_gram17_run0 :=
  box30327_5_gram17_run0_eq

private def box30327_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram17_run0 0 0 0 5 (182626880537307) false).map Grid.toRows)
private def box30327_5_gram17_left : Option (Grid 12) := box30327_5_gram17_leftRows.map Grid.ofRows
private theorem box30327_5_gram17_left_eq : splitChild? row30327Orientation.signs box30327_5_gram17_run0 0 0 0 5 (182626880537307) false = box30327_5_gram17_left := by decide +kernel

private def box30327_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram17_run0 0 0 0 5 (182626880537307) true).map Grid.toRows)
private def box30327_5_gram17_right : Option (Grid 12) := box30327_5_gram17_rightRows.map Grid.ofRows
private theorem box30327_5_gram17_right_eq : splitChild? row30327Orientation.signs box30327_5_gram17_run0 0 0 0 5 (182626880537307) true = box30327_5_gram17_right := by decide +kernel

private def box30327_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram17_left.bind (run row30327Orientation.signs 2 0x80528250))).map Grid.toRows)
private def box30327_5_gram18_run0 : Option (Grid 12) := box30327_5_gram18_run0Rows.map Grid.ofRows
private theorem box30327_5_gram18_run0_eq : (box30327_5_gram17_left.bind (run row30327Orientation.signs 2 0x80528250)) = box30327_5_gram18_run0 := by decide +kernel

private theorem box30327_5_gram18_run : box30327_5_gram17_left.bind (run row30327Orientation.signs 2 0x80528250) = box30327_5_gram18_run0 :=
  box30327_5_gram18_run0_eq

def box30327_5_gram18 : Tree 12 := .close 2 0x80528250
private theorem box30327_5_gram18_checked : box30327_5_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram18_run (by decide +kernel)

private def box30327_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram17_right.bind (run row30327Orientation.signs 8 0x52808250821081a52185a15281502150))).map Grid.toRows)
private def box30327_5_gram19_run0 : Option (Grid 12) := box30327_5_gram19_run0Rows.map Grid.ofRows
private theorem box30327_5_gram19_run0_eq : (box30327_5_gram17_right.bind (run row30327Orientation.signs 8 0x52808250821081a52185a15281502150)) = box30327_5_gram19_run0 := by decide +kernel

private theorem box30327_5_gram19_run : box30327_5_gram17_right.bind (run row30327Orientation.signs 8 0x52808250821081a52185a15281502150) = box30327_5_gram19_run0 :=
  box30327_5_gram19_run0_eq

def box30327_5_gram19 : Tree 12 := .close 8 0x52808250821081a52185a15281502150
private theorem box30327_5_gram19_checked : box30327_5_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box30327_5_gram19_run (by decide +kernel)

def box30327_5_gram17 : Tree 12 := .split 1 0x8210 0 5 (182626880537307) box30327_5_gram18 box30327_5_gram19
private theorem box30327_5_gram17_checked : box30327_5_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram17_run box30327_5_gram17_left_eq box30327_5_gram17_right_eq box30327_5_gram18_checked box30327_5_gram19_checked

def box30327_5_gram15 : Tree 12 := .split 1 0x2150 0 8 (65738790323292) box30327_5_gram16 box30327_5_gram17
private theorem box30327_5_gram15_checked : box30327_5_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram15_run box30327_5_gram15_left_eq box30327_5_gram15_right_eq box30327_5_gram16_checked box30327_5_gram17_checked

def box30327_5_gram13 : Tree 12 := .split 0 0x0 0 5 (159249262494504) box30327_5_gram14 box30327_5_gram15
private theorem box30327_5_gram13_checked : box30327_5_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box30327_5_gram13_run box30327_5_gram13_left_eq box30327_5_gram13_right_eq box30327_5_gram14_checked box30327_5_gram15_checked

private theorem box30327_5_gram20_run : box30327_5_gram12_right.bind (run row30327Orientation.signs 0 0x0) = box30327_5_gram12_right :=
  run_from_zero row30327Orientation.signs 0 box30327_5_gram12_right

private def box30327_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram12_right 0 0 0 5 (159249262494504) false).map Grid.toRows)
private def box30327_5_gram20_left : Option (Grid 12) := box30327_5_gram20_leftRows.map Grid.ofRows
private theorem box30327_5_gram20_left_eq : splitChild? row30327Orientation.signs box30327_5_gram12_right 0 0 0 5 (159249262494504) false = box30327_5_gram20_left := by decide +kernel

private def box30327_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram12_right 0 0 0 5 (159249262494504) true).map Grid.toRows)
private def box30327_5_gram20_right : Option (Grid 12) := box30327_5_gram20_rightRows.map Grid.ofRows
private theorem box30327_5_gram20_right_eq : splitChild? row30327Orientation.signs box30327_5_gram12_right 0 0 0 5 (159249262494504) true = box30327_5_gram20_right := by decide +kernel

private theorem box30327_5_gram21_run : box30327_5_gram20_left.bind (run row30327Orientation.signs 0 0x0) = box30327_5_gram20_left :=
  run_from_zero row30327Orientation.signs 0 box30327_5_gram20_left

private def box30327_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram20_left 0 0 0 8 (159249262494504) false).map Grid.toRows)
private def box30327_5_gram21_left : Option (Grid 12) := box30327_5_gram21_leftRows.map Grid.ofRows
private theorem box30327_5_gram21_left_eq : splitChild? row30327Orientation.signs box30327_5_gram20_left 0 0 0 8 (159249262494504) false = box30327_5_gram21_left := by decide +kernel

private def box30327_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram20_left 0 0 0 8 (159249262494504) true).map Grid.toRows)
private def box30327_5_gram21_right : Option (Grid 12) := box30327_5_gram21_rightRows.map Grid.ofRows
private theorem box30327_5_gram21_right_eq : splitChild? row30327Orientation.signs box30327_5_gram20_left 0 0 0 8 (159249262494504) true = box30327_5_gram21_right := by decide +kernel

private theorem box30327_5_gram22_run : box30327_5_gram21_left.bind (run row30327Orientation.signs 0 0x0) = box30327_5_gram21_left :=
  run_from_zero row30327Orientation.signs 0 box30327_5_gram21_left

private def box30327_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram21_left 0 0 0 5 (135871644451701) false).map Grid.toRows)
private def box30327_5_gram22_left : Option (Grid 12) := box30327_5_gram22_leftRows.map Grid.ofRows
private theorem box30327_5_gram22_left_eq : splitChild? row30327Orientation.signs box30327_5_gram21_left 0 0 0 5 (135871644451701) false = box30327_5_gram22_left := by decide +kernel

private def box30327_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram21_left 0 0 0 5 (135871644451701) true).map Grid.toRows)
private def box30327_5_gram22_right : Option (Grid 12) := box30327_5_gram22_rightRows.map Grid.ofRows
private theorem box30327_5_gram22_right_eq : splitChild? row30327Orientation.signs box30327_5_gram21_left 0 0 0 5 (135871644451701) true = box30327_5_gram22_right := by decide +kernel

private def box30327_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram22_left.bind (run row30327Orientation.signs 4 0x5082825082102150))).map Grid.toRows)
private def box30327_5_gram23_run0 : Option (Grid 12) := box30327_5_gram23_run0Rows.map Grid.ofRows
private theorem box30327_5_gram23_run0_eq : (box30327_5_gram22_left.bind (run row30327Orientation.signs 4 0x5082825082102150)) = box30327_5_gram23_run0 := by decide +kernel

private theorem box30327_5_gram23_run : box30327_5_gram22_left.bind (run row30327Orientation.signs 4 0x5082825082102150) = box30327_5_gram23_run0 :=
  box30327_5_gram23_run0_eq

def box30327_5_gram23 : Tree 12 := .close 4 0x5082825082102150
private theorem box30327_5_gram23_checked : box30327_5_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram23_run (by decide +kernel)

private def box30327_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram22_right.bind (run row30327Orientation.signs 7 0x5280825080528250821081502150))).map Grid.toRows)
private def box30327_5_gram24_run0 : Option (Grid 12) := box30327_5_gram24_run0Rows.map Grid.ofRows
private theorem box30327_5_gram24_run0_eq : (box30327_5_gram22_right.bind (run row30327Orientation.signs 7 0x5280825080528250821081502150)) = box30327_5_gram24_run0 := by decide +kernel

private theorem box30327_5_gram24_run : box30327_5_gram22_right.bind (run row30327Orientation.signs 7 0x5280825080528250821081502150) = box30327_5_gram24_run0 :=
  box30327_5_gram24_run0_eq

def box30327_5_gram24 : Tree 12 := .close 7 0x5280825080528250821081502150
private theorem box30327_5_gram24_checked : box30327_5_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box30327_5_gram24_run (by decide +kernel)

def box30327_5_gram22 : Tree 12 := .split 0 0x0 0 5 (135871644451701) box30327_5_gram23 box30327_5_gram24
private theorem box30327_5_gram22_checked : box30327_5_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box30327_5_gram22_run box30327_5_gram22_left_eq box30327_5_gram22_right_eq box30327_5_gram23_checked box30327_5_gram24_checked

private def box30327_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram21_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_5_gram25_run0 : Option (Grid 12) := box30327_5_gram25_run0Rows.map Grid.ofRows
private theorem box30327_5_gram25_run0_eq : (box30327_5_gram21_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_5_gram25_run0 := by decide +kernel

private theorem box30327_5_gram25_run : box30327_5_gram21_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_5_gram25_run0 :=
  box30327_5_gram25_run0_eq

private def box30327_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram25_run0 0 0 0 5 (135871644451701) false).map Grid.toRows)
private def box30327_5_gram25_left : Option (Grid 12) := box30327_5_gram25_leftRows.map Grid.ofRows
private theorem box30327_5_gram25_left_eq : splitChild? row30327Orientation.signs box30327_5_gram25_run0 0 0 0 5 (135871644451701) false = box30327_5_gram25_left := by decide +kernel

private def box30327_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram25_run0 0 0 0 5 (135871644451701) true).map Grid.toRows)
private def box30327_5_gram25_right : Option (Grid 12) := box30327_5_gram25_rightRows.map Grid.ofRows
private theorem box30327_5_gram25_right_eq : splitChild? row30327Orientation.signs box30327_5_gram25_run0 0 0 0 5 (135871644451701) true = box30327_5_gram25_right := by decide +kernel

private def box30327_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram25_left.bind (run row30327Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30327_5_gram26_run0 : Option (Grid 12) := box30327_5_gram26_run0Rows.map Grid.ofRows
private theorem box30327_5_gram26_run0_eq : (box30327_5_gram25_left.bind (run row30327Orientation.signs 2 0x32102150)) = box30327_5_gram26_run0 := by decide +kernel

private theorem box30327_5_gram26_run : box30327_5_gram25_left.bind (run row30327Orientation.signs 2 0x32102150) = box30327_5_gram26_run0 :=
  box30327_5_gram26_run0_eq

private def box30327_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram26_run0 0 0 0 8 (182626880537307) false).map Grid.toRows)
private def box30327_5_gram26_left : Option (Grid 12) := box30327_5_gram26_leftRows.map Grid.ofRows
private theorem box30327_5_gram26_left_eq : splitChild? row30327Orientation.signs box30327_5_gram26_run0 0 0 0 8 (182626880537307) false = box30327_5_gram26_left := by decide +kernel

private def box30327_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram26_run0 0 0 0 8 (182626880537307) true).map Grid.toRows)
private def box30327_5_gram26_right : Option (Grid 12) := box30327_5_gram26_rightRows.map Grid.ofRows
private theorem box30327_5_gram26_right_eq : splitChild? row30327Orientation.signs box30327_5_gram26_run0 0 0 0 8 (182626880537307) true = box30327_5_gram26_right := by decide +kernel

private def box30327_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram26_left.bind (run row30327Orientation.signs 5 0x80535380531031808150))).map Grid.toRows)
private def box30327_5_gram27_run0 : Option (Grid 12) := box30327_5_gram27_run0Rows.map Grid.ofRows
private theorem box30327_5_gram27_run0_eq : (box30327_5_gram26_left.bind (run row30327Orientation.signs 5 0x80535380531031808150)) = box30327_5_gram27_run0 := by decide +kernel

private theorem box30327_5_gram27_run : box30327_5_gram26_left.bind (run row30327Orientation.signs 5 0x80535380531031808150) = box30327_5_gram27_run0 :=
  box30327_5_gram27_run0_eq

def box30327_5_gram27 : Tree 12 := .close 5 0x80535380531031808150
private theorem box30327_5_gram27_checked : box30327_5_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram27_run (by decide +kernel)

private def box30327_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram26_right.bind (run row30327Orientation.signs 32 0x6497749674a5a485769475b374b364a2543176a0531074a9b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9425431b231823053203120a3854385a08332505320b3a853a842a6a385a3b13251b431543143803150532032513150541053104210a1854085b083318081508130))).map Grid.toRows)
private def box30327_5_gram28_run0 : Option (Grid 12) := box30327_5_gram28_run0Rows.map Grid.ofRows
private theorem box30327_5_gram28_run0_eq : (box30327_5_gram26_right.bind (run row30327Orientation.signs 32 0x6497749674a5a485769475b374b364a2543176a0531074a9b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9425431b231823053203120a3854385a08332505320b3a853a842a6a385a3b13251b431543143803150532032513150541053104210a1854085b083318081508130)) = box30327_5_gram28_run0 := by decide +kernel

private def box30327_5_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram28_run0.bind (run row30327Orientation.signs 27 0x6497749674a5a485769475b374b364a2543176a0531074a9b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a942))).map Grid.toRows)
private def box30327_5_gram28_run32 : Option (Grid 12) := box30327_5_gram28_run32Rows.map Grid.ofRows
private theorem box30327_5_gram28_run32_eq : (box30327_5_gram28_run0.bind (run row30327Orientation.signs 27 0x6497749674a5a485769475b374b364a2543176a0531074a9b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a942)) = box30327_5_gram28_run32 := by decide +kernel

private theorem box30327_5_gram28_run : box30327_5_gram26_right.bind (run row30327Orientation.signs 59 0x6497749674a5a485769475b374b364a2543176a0531074a9b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9425431b231823053203120a3854385a08332505320b3a853a842a6a385a3b13251b431543143803150532032513150541053104210a1854085b083318081508130) = box30327_5_gram28_run32 :=
  run_from_eq row30327Orientation.signs 32 27 0x6497749674a5a485769475b374b364a2543176a0531074a9b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9425431b231823053203120a3854385a08332505320b3a853a842a6a385a3b13251b431543143803150532032513150541053104210a1854085b083318081508130 box30327_5_gram28_run0_eq (box30327_5_gram28_run32_eq)

def box30327_5_gram28 : Tree 12 := .close 59 0x6497749674a5a485769475b374b364a2543176a0531074a9b3a842a6a2b5b485a485a3854385b285428570b3b083a083b05360a2a9425431b231823053203120a3854385a08332505320b3a853a842a6a385a3b13251b431543143803150532032513150541053104210a1854085b083318081508130
private theorem box30327_5_gram28_checked : box30327_5_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box30327_5_gram28_run (by decide +kernel)

def box30327_5_gram26 : Tree 12 := .split 2 0x32102150 0 8 (182626880537307) box30327_5_gram27 box30327_5_gram28
private theorem box30327_5_gram26_checked : box30327_5_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram25_left = true :=
  Tree.checkToFrom_split_eq box30327_5_gram26_run box30327_5_gram26_left_eq box30327_5_gram26_right_eq box30327_5_gram27_checked box30327_5_gram28_checked

private def box30327_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram25_right.bind (run row30327Orientation.signs 14 0xa3b55340541042a640a664a24380421040a6a0856052405121505310))).map Grid.toRows)
private def box30327_5_gram29_run0 : Option (Grid 12) := box30327_5_gram29_run0Rows.map Grid.ofRows
private theorem box30327_5_gram29_run0_eq : (box30327_5_gram25_right.bind (run row30327Orientation.signs 14 0xa3b55340541042a640a664a24380421040a6a0856052405121505310)) = box30327_5_gram29_run0 := by decide +kernel

private theorem box30327_5_gram29_run : box30327_5_gram25_right.bind (run row30327Orientation.signs 14 0xa3b55340541042a640a664a24380421040a6a0856052405121505310) = box30327_5_gram29_run0 :=
  box30327_5_gram29_run0_eq

private def box30327_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram29_run0 0 0 0 8 (182626880537307) false).map Grid.toRows)
private def box30327_5_gram29_left : Option (Grid 12) := box30327_5_gram29_leftRows.map Grid.ofRows
private theorem box30327_5_gram29_left_eq : splitChild? row30327Orientation.signs box30327_5_gram29_run0 0 0 0 8 (182626880537307) false = box30327_5_gram29_left := by decide +kernel

private def box30327_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram29_run0 0 0 0 8 (182626880537307) true).map Grid.toRows)
private def box30327_5_gram29_right : Option (Grid 12) := box30327_5_gram29_rightRows.map Grid.ofRows
private theorem box30327_5_gram29_right_eq : splitChild? row30327Orientation.signs box30327_5_gram29_run0 0 0 0 8 (182626880537307) true = box30327_5_gram29_right := by decide +kernel

private def box30327_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram29_left.bind (run row30327Orientation.signs 32 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a3853285b08470b3a083b04364a260a2b0524052a942543143808230532031204210a4b8b3a8b2a842a6b485a38543853285a08364a24052b43154314380823053203120421053a8a3b54385328582305320328532a440525431438031508230532042a6438532a464a2405254314380315053203120421040a6438532a4a0834380))).map Grid.toRows)
private def box30327_5_gram30_run0 : Option (Grid 12) := box30327_5_gram30_run0Rows.map Grid.ofRows
private theorem box30327_5_gram30_run0_eq : (box30327_5_gram29_left.bind (run row30327Orientation.signs 32 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a3853285b08470b3a083b04364a260a2b0524052a942543143808230532031204210a4b8b3a8b2a842a6b485a38543853285a08364a24052b43154314380823053203120421053a8a3b54385328582305320328532a440525431438031508230532042a6438532a464a2405254314380315053203120421040a6438532a4a0834380)) = box30327_5_gram30_run0 := by decide +kernel

private def box30327_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram30_run0.bind (run row30327Orientation.signs 32 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a3853285b08470b3a083b04364a260a2b0524052a942543143808230532031204210a4b8b3a8b2a842a6b485a38543853285a08364a24052b4315431438082305320))).map Grid.toRows)
private def box30327_5_gram30_run32 : Option (Grid 12) := box30327_5_gram30_run32Rows.map Grid.ofRows
private theorem box30327_5_gram30_run32_eq : (box30327_5_gram30_run0.bind (run row30327Orientation.signs 32 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a3853285b08470b3a083b04364a260a2b0524052a942543143808230532031204210a4b8b3a8b2a842a6b485a38543853285a08364a24052b4315431438082305320)) = box30327_5_gram30_run32 := by decide +kernel

private def box30327_5_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram30_run32.bind (run row30327Orientation.signs 32 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a385))).map Grid.toRows)
private def box30327_5_gram30_run64 : Option (Grid 12) := box30327_5_gram30_run64Rows.map Grid.ofRows
private theorem box30327_5_gram30_run64_eq : (box30327_5_gram30_run32.bind (run row30327Orientation.signs 32 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a385)) = box30327_5_gram30_run64 := by decide +kernel

private def box30327_5_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram30_run64.bind (run row30327Orientation.signs 31 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210))).map Grid.toRows)
private def box30327_5_gram30_run96 : Option (Grid 12) := box30327_5_gram30_run96Rows.map Grid.ofRows
private theorem box30327_5_gram30_run96_eq : (box30327_5_gram30_run64.bind (run row30327Orientation.signs 31 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210)) = box30327_5_gram30_run96 := by decide +kernel

private theorem box30327_5_gram30_run : box30327_5_gram29_left.bind (run row30327Orientation.signs 127 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a3853285b08470b3a083b04364a260a2b0524052a942543143808230532031204210a4b8b3a8b2a842a6b485a38543853285a08364a24052b43154314380823053203120421053a8a3b54385328582305320328532a440525431438031508230532042a6438532a464a2405254314380315053203120421040a6438532a4a0834380) = box30327_5_gram30_run96 :=
  run_from_eq row30327Orientation.signs 32 95 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a3853285b08470b3a083b04364a260a2b0524052a942543143808230532031204210a4b8b3a8b2a842a6b485a38543853285a08364a24052b43154314380823053203120421053a8a3b54385328582305320328532a440525431438031508230532042a6438532a464a2405254314380315053203120421040a6438532a4a0834380 box30327_5_gram30_run0_eq (run_from_eq row30327Orientation.signs 32 63 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a3853285b08470b3a083b04364a260a2b0524052a942543143808230532031204210a4b8b3a8b2a842a6b485a38543853285a08364a24052b4315431438082305320 box30327_5_gram30_run32_eq (run_from_eq row30327Orientation.signs 32 31 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a385 box30327_5_gram30_run64_eq (box30327_5_gram30_run96_eq)))

def box30327_5_gram30 : Tree 12 := .close 127 0xa064a054a08364a260a2a4624052a642543131b04210a4b8649742a67496a2b5b485a385b285769464a2b0524052543131b076a074a04380823053204210a4b8b3a842a67496a2b5b485a385b28532a47694b08470b3a08364a260a2b0524052543176a074a04380823053203120421074a9a4b8b3a8b2a842a6b485a3853285b08470b3a083b04364a260a2b0524052a942543143808230532031204210a4b8b3a8b2a842a6b485a38543853285a08364a24052b43154314380823053203120421053a8a3b54385328582305320328532a440525431438031508230532042a6438532a464a2405254314380315053203120421040a6438532a4a0834380
private theorem box30327_5_gram30_checked : box30327_5_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram30_run (by decide +kernel)

private def box30327_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram29_right.bind (run row30327Orientation.signs 32 0xa07660a47694a07470b3b04364a276a074a04210a4b8b3a864977496b485a3857694a084a25470b3b04364a24052543176a074a05320312074a9a4b8b3a853a842a6b485a385438532a4a08470b3b04364a2a942543153203120a4b842a6a3b5b485438532a4a35464a243805340b430541042104385b085a0854085))).map Grid.toRows)
private def box30327_5_gram31_run0 : Option (Grid 12) := box30327_5_gram31_run0Rows.map Grid.ofRows
private theorem box30327_5_gram31_run0_eq : (box30327_5_gram29_right.bind (run row30327Orientation.signs 32 0xa07660a47694a07470b3b04364a276a074a04210a4b8b3a864977496b485a3857694a084a25470b3b04364a24052543176a074a05320312074a9a4b8b3a853a842a6b485a385438532a4a08470b3b04364a2a942543153203120a4b842a6a3b5b485438532a4a35464a243805340b430541042104385b085a0854085)) = box30327_5_gram31_run0 := by decide +kernel

private def box30327_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram31_run0.bind (run row30327Orientation.signs 30 0xa07660a47694a07470b3b04364a276a074a04210a4b8b3a864977496b485a3857694a084a25470b3b04364a24052543176a074a05320312074a9a4b8))).map Grid.toRows)
private def box30327_5_gram31_run32 : Option (Grid 12) := box30327_5_gram31_run32Rows.map Grid.ofRows
private theorem box30327_5_gram31_run32_eq : (box30327_5_gram31_run0.bind (run row30327Orientation.signs 30 0xa07660a47694a07470b3b04364a276a074a04210a4b8b3a864977496b485a3857694a084a25470b3b04364a24052543176a074a05320312074a9a4b8)) = box30327_5_gram31_run32 := by decide +kernel

private theorem box30327_5_gram31_run : box30327_5_gram29_right.bind (run row30327Orientation.signs 62 0xa07660a47694a07470b3b04364a276a074a04210a4b8b3a864977496b485a3857694a084a25470b3b04364a24052543176a074a05320312074a9a4b8b3a853a842a6b485a385438532a4a08470b3b04364a2a942543153203120a4b842a6a3b5b485438532a4a35464a243805340b430541042104385b085a0854085) = box30327_5_gram31_run32 :=
  run_from_eq row30327Orientation.signs 32 30 0xa07660a47694a07470b3b04364a276a074a04210a4b8b3a864977496b485a3857694a084a25470b3b04364a24052543176a074a05320312074a9a4b8b3a853a842a6b485a385438532a4a08470b3b04364a2a942543153203120a4b842a6a3b5b485438532a4a35464a243805340b430541042104385b085a0854085 box30327_5_gram31_run0_eq (box30327_5_gram31_run32_eq)

def box30327_5_gram31 : Tree 12 := .close 62 0xa07660a47694a07470b3b04364a276a074a04210a4b8b3a864977496b485a3857694a084a25470b3b04364a24052543176a074a05320312074a9a4b8b3a853a842a6b485a385438532a4a08470b3b04364a2a942543153203120a4b842a6a3b5b485438532a4a35464a243805340b430541042104385b085a0854085
private theorem box30327_5_gram31_checked : box30327_5_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box30327_5_gram31_run (by decide +kernel)

def box30327_5_gram29 : Tree 12 := .split 14 0xa3b55340541042a640a664a24380421040a6a0856052405121505310 0 8 (182626880537307) box30327_5_gram30 box30327_5_gram31
private theorem box30327_5_gram29_checked : box30327_5_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram29_run box30327_5_gram29_left_eq box30327_5_gram29_right_eq box30327_5_gram30_checked box30327_5_gram31_checked

def box30327_5_gram25 : Tree 12 := .split 2 0x31808130 0 5 (135871644451701) box30327_5_gram26 box30327_5_gram29
private theorem box30327_5_gram25_checked : box30327_5_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram25_run box30327_5_gram25_left_eq box30327_5_gram25_right_eq box30327_5_gram26_checked box30327_5_gram29_checked

def box30327_5_gram21 : Tree 12 := .split 0 0x0 0 8 (159249262494504) box30327_5_gram22 box30327_5_gram25
private theorem box30327_5_gram21_checked : box30327_5_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box30327_5_gram21_run box30327_5_gram21_left_eq box30327_5_gram21_right_eq box30327_5_gram22_checked box30327_5_gram25_checked

private def box30327_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram20_right.bind (run row30327Orientation.signs 5 0x40a660a2a085a0522150))).map Grid.toRows)
private def box30327_5_gram32_run0 : Option (Grid 12) := box30327_5_gram32_run0Rows.map Grid.ofRows
private theorem box30327_5_gram32_run0_eq : (box30327_5_gram20_right.bind (run row30327Orientation.signs 5 0x40a660a2a085a0522150)) = box30327_5_gram32_run0 := by decide +kernel

private theorem box30327_5_gram32_run : box30327_5_gram20_right.bind (run row30327Orientation.signs 5 0x40a660a2a085a0522150) = box30327_5_gram32_run0 :=
  box30327_5_gram32_run0_eq

private def box30327_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram32_run0 0 0 0 8 (159249262494504) false).map Grid.toRows)
private def box30327_5_gram32_left : Option (Grid 12) := box30327_5_gram32_leftRows.map Grid.ofRows
private theorem box30327_5_gram32_left_eq : splitChild? row30327Orientation.signs box30327_5_gram32_run0 0 0 0 8 (159249262494504) false = box30327_5_gram32_left := by decide +kernel

private def box30327_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram32_run0 0 0 0 8 (159249262494504) true).map Grid.toRows)
private def box30327_5_gram32_right : Option (Grid 12) := box30327_5_gram32_rightRows.map Grid.ofRows
private theorem box30327_5_gram32_right_eq : splitChild? row30327Orientation.signs box30327_5_gram32_run0 0 0 0 8 (159249262494504) true = box30327_5_gram32_right := by decide +kernel

private def box30327_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram32_left.bind (run row30327Orientation.signs 13 0x40a240515410421042a664a24051541042104051541060a2a085))).map Grid.toRows)
private def box30327_5_gram33_run0 : Option (Grid 12) := box30327_5_gram33_run0Rows.map Grid.ofRows
private theorem box30327_5_gram33_run0_eq : (box30327_5_gram32_left.bind (run row30327Orientation.signs 13 0x40a240515410421042a664a24051541042104051541060a2a085)) = box30327_5_gram33_run0 := by decide +kernel

private theorem box30327_5_gram33_run : box30327_5_gram32_left.bind (run row30327Orientation.signs 13 0x40a240515410421042a664a24051541042104051541060a2a085) = box30327_5_gram33_run0 :=
  box30327_5_gram33_run0_eq

private def box30327_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram33_run0 0 0 0 5 (182626880537307) false).map Grid.toRows)
private def box30327_5_gram33_left : Option (Grid 12) := box30327_5_gram33_leftRows.map Grid.ofRows
private theorem box30327_5_gram33_left_eq : splitChild? row30327Orientation.signs box30327_5_gram33_run0 0 0 0 5 (182626880537307) false = box30327_5_gram33_left := by decide +kernel

private def box30327_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram33_run0 0 0 0 5 (182626880537307) true).map Grid.toRows)
private def box30327_5_gram33_right : Option (Grid 12) := box30327_5_gram33_rightRows.map Grid.ofRows
private theorem box30327_5_gram33_right_eq : splitChild? row30327Orientation.signs box30327_5_gram33_run0 0 0 0 5 (182626880537307) true = box30327_5_gram33_right := by decide +kernel

private def box30327_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram33_left.bind (run row30327Orientation.signs 31 0x5041542042a6a48564a2405240515410421042a664a2405240515410421042a664a2405240515410421042a640a6a08564a2605240514250215065205410))).map Grid.toRows)
private def box30327_5_gram34_run0 : Option (Grid 12) := box30327_5_gram34_run0Rows.map Grid.ofRows
private theorem box30327_5_gram34_run0_eq : (box30327_5_gram33_left.bind (run row30327Orientation.signs 31 0x5041542042a6a48564a2405240515410421042a664a2405240515410421042a664a2405240515410421042a640a6a08564a2605240514250215065205410)) = box30327_5_gram34_run0 := by decide +kernel

private theorem box30327_5_gram34_run : box30327_5_gram33_left.bind (run row30327Orientation.signs 31 0x5041542042a6a48564a2405240515410421042a664a2405240515410421042a664a2405240515410421042a640a6a08564a2605240514250215065205410) = box30327_5_gram34_run0 :=
  box30327_5_gram34_run0_eq

def box30327_5_gram34 : Tree 12 := .close 31 0x5041542042a6a48564a2405240515410421042a664a2405240515410421042a664a2405240515410421042a640a6a08564a2605240514250215065205410
private theorem box30327_5_gram34_checked : box30327_5_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram34_run (by decide +kernel)

private def box30327_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram33_right.bind (run row30327Orientation.signs 17 0x50415420421040a240515410421042a640a6a08564a260a2a0524251405121505410))).map Grid.toRows)
private def box30327_5_gram35_run0 : Option (Grid 12) := box30327_5_gram35_run0Rows.map Grid.ofRows
private theorem box30327_5_gram35_run0_eq : (box30327_5_gram33_right.bind (run row30327Orientation.signs 17 0x50415420421040a240515410421042a640a6a08564a260a2a0524251405121505410)) = box30327_5_gram35_run0 := by decide +kernel

private theorem box30327_5_gram35_run : box30327_5_gram33_right.bind (run row30327Orientation.signs 17 0x50415420421040a240515410421042a640a6a08564a260a2a0524251405121505410) = box30327_5_gram35_run0 :=
  box30327_5_gram35_run0_eq

def box30327_5_gram35 : Tree 12 := .close 17 0x50415420421040a240515410421042a640a6a08564a260a2a0524251405121505410
private theorem box30327_5_gram35_checked : box30327_5_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box30327_5_gram35_run (by decide +kernel)

def box30327_5_gram33 : Tree 12 := .split 13 0x40a240515410421042a664a24051541042104051541060a2a085 0 5 (182626880537307) box30327_5_gram34 box30327_5_gram35
private theorem box30327_5_gram33_checked : box30327_5_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box30327_5_gram33_run box30327_5_gram33_left_eq box30327_5_gram33_right_eq box30327_5_gram34_checked box30327_5_gram35_checked

private def box30327_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram32_right.bind (run row30327Orientation.signs 9 0x42a042a6a08464a240515410421040854051))).map Grid.toRows)
private def box30327_5_gram36_run0 : Option (Grid 12) := box30327_5_gram36_run0Rows.map Grid.ofRows
private theorem box30327_5_gram36_run0_eq : (box30327_5_gram32_right.bind (run row30327Orientation.signs 9 0x42a042a6a08464a240515410421040854051)) = box30327_5_gram36_run0 := by decide +kernel

private theorem box30327_5_gram36_run : box30327_5_gram32_right.bind (run row30327Orientation.signs 9 0x42a042a6a08464a240515410421040854051) = box30327_5_gram36_run0 :=
  box30327_5_gram36_run0_eq

private def box30327_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram36_run0 0 0 0 5 (182626880537307) false).map Grid.toRows)
private def box30327_5_gram36_left : Option (Grid 12) := box30327_5_gram36_leftRows.map Grid.ofRows
private theorem box30327_5_gram36_left_eq : splitChild? row30327Orientation.signs box30327_5_gram36_run0 0 0 0 5 (182626880537307) false = box30327_5_gram36_left := by decide +kernel

private def box30327_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_5_gram36_run0 0 0 0 5 (182626880537307) true).map Grid.toRows)
private def box30327_5_gram36_right : Option (Grid 12) := box30327_5_gram36_rightRows.map Grid.ofRows
private theorem box30327_5_gram36_right_eq : splitChild? row30327Orientation.signs box30327_5_gram36_run0 0 0 0 5 (182626880537307) true = box30327_5_gram36_right := by decide +kernel

private def box30327_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram36_left.bind (run row30327Orientation.signs 11 0x5041542042a6a48564a2405240515410405240515410))).map Grid.toRows)
private def box30327_5_gram37_run0 : Option (Grid 12) := box30327_5_gram37_run0Rows.map Grid.ofRows
private theorem box30327_5_gram37_run0_eq : (box30327_5_gram36_left.bind (run row30327Orientation.signs 11 0x5041542042a6a48564a2405240515410405240515410)) = box30327_5_gram37_run0 := by decide +kernel

private theorem box30327_5_gram37_run : box30327_5_gram36_left.bind (run row30327Orientation.signs 11 0x5041542042a6a48564a2405240515410405240515410) = box30327_5_gram37_run0 :=
  box30327_5_gram37_run0_eq

def box30327_5_gram37 : Tree 12 := .close 11 0x5041542042a6a48564a2405240515410405240515410
private theorem box30327_5_gram37_checked : box30327_5_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box30327_5_gram37_run (by decide +kernel)

private def box30327_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_5_gram36_right.bind (run row30327Orientation.signs 5 0x50424251405154802150))).map Grid.toRows)
private def box30327_5_gram38_run0 : Option (Grid 12) := box30327_5_gram38_run0Rows.map Grid.ofRows
private theorem box30327_5_gram38_run0_eq : (box30327_5_gram36_right.bind (run row30327Orientation.signs 5 0x50424251405154802150)) = box30327_5_gram38_run0 := by decide +kernel

private theorem box30327_5_gram38_run : box30327_5_gram36_right.bind (run row30327Orientation.signs 5 0x50424251405154802150) = box30327_5_gram38_run0 :=
  box30327_5_gram38_run0_eq

def box30327_5_gram38 : Tree 12 := .close 5 0x50424251405154802150
private theorem box30327_5_gram38_checked : box30327_5_gram38.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box30327_5_gram38_run (by decide +kernel)

def box30327_5_gram36 : Tree 12 := .split 9 0x42a042a6a08464a240515410421040854051 0 5 (182626880537307) box30327_5_gram37 box30327_5_gram38
private theorem box30327_5_gram36_checked : box30327_5_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram32_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram36_run box30327_5_gram36_left_eq box30327_5_gram36_right_eq box30327_5_gram37_checked box30327_5_gram38_checked

def box30327_5_gram32 : Tree 12 := .split 5 0x40a660a2a085a0522150 0 8 (159249262494504) box30327_5_gram33 box30327_5_gram36
private theorem box30327_5_gram32_checked : box30327_5_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram32_run box30327_5_gram32_left_eq box30327_5_gram32_right_eq box30327_5_gram33_checked box30327_5_gram36_checked

def box30327_5_gram20 : Tree 12 := .split 0 0x0 0 5 (159249262494504) box30327_5_gram21 box30327_5_gram32
private theorem box30327_5_gram20_checked : box30327_5_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram20_run box30327_5_gram20_left_eq box30327_5_gram20_right_eq box30327_5_gram21_checked box30327_5_gram32_checked

def box30327_5_gram12 : Tree 12 := .split 0 0x0 0 8 (112494026408898) box30327_5_gram13 box30327_5_gram20
private theorem box30327_5_gram12_checked : box30327_5_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_5_gram12_run box30327_5_gram12_left_eq box30327_5_gram12_right_eq box30327_5_gram13_checked box30327_5_gram20_checked

def box30327_5_gram0 : Tree 12 := .split 6 0x218553b881b582a542a565a2 0 5 (112494026408898) box30327_5_gram1 box30327_5_gram12
private theorem box30327_5_gram0_checked : box30327_5_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_5_start = true :=
  Tree.checkToFrom_split_eq box30327_5_gram0_run box30327_5_gram0_left_eq box30327_5_gram0_right_eq box30327_5_gram1_checked box30327_5_gram12_checked

def box30327_5 : CoherenceTree 12 := .box box30327_5_gram0

theorem box30327_5_checked : box30327_5.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box30327_5_gram0)
    box30327_5_start_eq box30327_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
