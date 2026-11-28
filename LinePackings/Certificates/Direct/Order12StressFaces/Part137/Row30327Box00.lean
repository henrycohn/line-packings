module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30327_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30327_0_start : Option (Grid 12) := box30327_0_startRows.map Grid.ofRows
private theorem box30327_0_start_eq : (some (angleStart row30327Pattern row30327Cuts (203787883138514, 204157319045446))) = box30327_0_start := by decide +kernel

private def box30327_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_start.bind (run row30327Orientation.signs 7 0x218553b881b582a542a565a254a1))).map Grid.toRows)
private def box30327_0_gram0_run0 : Option (Grid 12) := box30327_0_gram0_run0Rows.map Grid.ofRows
private theorem box30327_0_gram0_run0_eq : (box30327_0_start.bind (run row30327Orientation.signs 7 0x218553b881b582a542a565a254a1)) = box30327_0_gram0_run0 := by decide +kernel

private theorem box30327_0_gram0_run : box30327_0_start.bind (run row30327Orientation.signs 7 0x218553b881b582a542a565a254a1) = box30327_0_gram0_run0 :=
  box30327_0_gram0_run0_eq

private def box30327_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram0_run0 0 0 0 5 (108883598559678) false).map Grid.toRows)
private def box30327_0_gram0_left : Option (Grid 12) := box30327_0_gram0_leftRows.map Grid.ofRows
private theorem box30327_0_gram0_left_eq : splitChild? row30327Orientation.signs box30327_0_gram0_run0 0 0 0 5 (108883598559678) false = box30327_0_gram0_left := by decide +kernel

private def box30327_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram0_run0 0 0 0 5 (108883598559678) true).map Grid.toRows)
private def box30327_0_gram0_right : Option (Grid 12) := box30327_0_gram0_rightRows.map Grid.ofRows
private theorem box30327_0_gram0_right_eq : splitChild? row30327Orientation.signs box30327_0_gram0_run0 0 0 0 5 (108883598559678) true = box30327_0_gram0_right := by decide +kernel

private def box30327_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram0_left.bind (run row30327Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30327_0_gram1_run0 : Option (Grid 12) := box30327_0_gram1_run0Rows.map Grid.ofRows
private theorem box30327_0_gram1_run0_eq : (box30327_0_gram0_left.bind (run row30327Orientation.signs 2 0x31202150)) = box30327_0_gram1_run0 := by decide +kernel

private theorem box30327_0_gram1_run : box30327_0_gram0_left.bind (run row30327Orientation.signs 2 0x31202150) = box30327_0_gram1_run0 :=
  box30327_0_gram1_run0_eq

private def box30327_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram1_run0 0 0 0 8 (108883598559678) false).map Grid.toRows)
private def box30327_0_gram1_left : Option (Grid 12) := box30327_0_gram1_leftRows.map Grid.ofRows
private theorem box30327_0_gram1_left_eq : splitChild? row30327Orientation.signs box30327_0_gram1_run0 0 0 0 8 (108883598559678) false = box30327_0_gram1_left := by decide +kernel

private def box30327_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram1_run0 0 0 0 8 (108883598559678) true).map Grid.toRows)
private def box30327_0_gram1_right : Option (Grid 12) := box30327_0_gram1_rightRows.map Grid.ofRows
private theorem box30327_0_gram1_right_eq : splitChild? row30327Orientation.signs box30327_0_gram1_run0 0 0 0 8 (108883598559678) true = box30327_0_gram1_right := by decide +kernel

private def box30327_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram1_left.bind (run row30327Orientation.signs 8 0x82535382823053203210318081208210))).map Grid.toRows)
private def box30327_0_gram2_run0 : Option (Grid 12) := box30327_0_gram2_run0Rows.map Grid.ofRows
private theorem box30327_0_gram2_run0_eq : (box30327_0_gram1_left.bind (run row30327Orientation.signs 8 0x82535382823053203210318081208210)) = box30327_0_gram2_run0 := by decide +kernel

private theorem box30327_0_gram2_run : box30327_0_gram1_left.bind (run row30327Orientation.signs 8 0x82535382823053203210318081208210) = box30327_0_gram2_run0 :=
  box30327_0_gram2_run0_eq

def box30327_0_gram2 : Tree 12 := .close 8 0x82535382823053203210318081208210
private theorem box30327_0_gram2_checked : box30327_0_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_0_gram2_run (by decide +kernel)

private theorem box30327_0_gram3_run : box30327_0_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_0_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_0_gram1_right

private def box30327_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram1_right 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box30327_0_gram3_left : Option (Grid 12) := box30327_0_gram3_leftRows.map Grid.ofRows
private theorem box30327_0_gram3_left_eq : splitChild? row30327Orientation.signs box30327_0_gram1_right 0 0 0 5 (61246738316794) false = box30327_0_gram3_left := by decide +kernel

private def box30327_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram1_right 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box30327_0_gram3_right : Option (Grid 12) := box30327_0_gram3_rightRows.map Grid.ofRows
private theorem box30327_0_gram3_right_eq : splitChild? row30327Orientation.signs box30327_0_gram1_right 0 0 0 5 (61246738316794) true = box30327_0_gram3_right := by decide +kernel

private def box30327_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram3_left.bind (run row30327Orientation.signs 3 0x308580535310))).map Grid.toRows)
private def box30327_0_gram4_run0 : Option (Grid 12) := box30327_0_gram4_run0Rows.map Grid.ofRows
private theorem box30327_0_gram4_run0_eq : (box30327_0_gram3_left.bind (run row30327Orientation.signs 3 0x308580535310)) = box30327_0_gram4_run0 := by decide +kernel

private theorem box30327_0_gram4_run : box30327_0_gram3_left.bind (run row30327Orientation.signs 3 0x308580535310) = box30327_0_gram4_run0 :=
  box30327_0_gram4_run0_eq

def box30327_0_gram4 : Tree 12 := .close 3 0x308580535310
private theorem box30327_0_gram4_checked : box30327_0_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_0_gram4_run (by decide +kernel)

private def box30327_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram3_right.bind (run row30327Orientation.signs 4 0x8053532032102150))).map Grid.toRows)
private def box30327_0_gram5_run0 : Option (Grid 12) := box30327_0_gram5_run0Rows.map Grid.ofRows
private theorem box30327_0_gram5_run0_eq : (box30327_0_gram3_right.bind (run row30327Orientation.signs 4 0x8053532032102150)) = box30327_0_gram5_run0 := by decide +kernel

private theorem box30327_0_gram5_run : box30327_0_gram3_right.bind (run row30327Orientation.signs 4 0x8053532032102150) = box30327_0_gram5_run0 :=
  box30327_0_gram5_run0_eq

private def box30327_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram5_run0 0 0 0 8 (171458020958371) false).map Grid.toRows)
private def box30327_0_gram5_left : Option (Grid 12) := box30327_0_gram5_leftRows.map Grid.ofRows
private theorem box30327_0_gram5_left_eq : splitChild? row30327Orientation.signs box30327_0_gram5_run0 0 0 0 8 (171458020958371) false = box30327_0_gram5_left := by decide +kernel

private def box30327_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram5_run0 0 0 0 8 (171458020958371) true).map Grid.toRows)
private def box30327_0_gram5_right : Option (Grid 12) := box30327_0_gram5_rightRows.map Grid.ofRows
private theorem box30327_0_gram5_right_eq : splitChild? row30327Orientation.signs box30327_0_gram5_run0 0 0 0 8 (171458020958371) true = box30327_0_gram5_right := by decide +kernel

private def box30327_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram5_left.bind (run row30327Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box30327_0_gram6_run0 : Option (Grid 12) := box30327_0_gram6_run0Rows.map Grid.ofRows
private theorem box30327_0_gram6_run0_eq : (box30327_0_gram5_left.bind (run row30327Orientation.signs 2 0x80535380)) = box30327_0_gram6_run0 := by decide +kernel

private theorem box30327_0_gram6_run : box30327_0_gram5_left.bind (run row30327Orientation.signs 2 0x80535380) = box30327_0_gram6_run0 :=
  box30327_0_gram6_run0_eq

def box30327_0_gram6 : Tree 12 := .close 2 0x80535380
private theorem box30327_0_gram6_checked : box30327_0_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_0_gram6_run (by decide +kernel)

private def box30327_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram5_right.bind (run row30327Orientation.signs 6 0x538050838053531031808130))).map Grid.toRows)
private def box30327_0_gram7_run0 : Option (Grid 12) := box30327_0_gram7_run0Rows.map Grid.ofRows
private theorem box30327_0_gram7_run0_eq : (box30327_0_gram5_right.bind (run row30327Orientation.signs 6 0x538050838053531031808130)) = box30327_0_gram7_run0 := by decide +kernel

private theorem box30327_0_gram7_run : box30327_0_gram5_right.bind (run row30327Orientation.signs 6 0x538050838053531031808130) = box30327_0_gram7_run0 :=
  box30327_0_gram7_run0_eq

def box30327_0_gram7 : Tree 12 := .close 6 0x538050838053531031808130
private theorem box30327_0_gram7_checked : box30327_0_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box30327_0_gram7_run (by decide +kernel)

def box30327_0_gram5 : Tree 12 := .split 4 0x8053532032102150 0 8 (171458020958371) box30327_0_gram6 box30327_0_gram7
private theorem box30327_0_gram5_checked : box30327_0_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_0_gram5_run box30327_0_gram5_left_eq box30327_0_gram5_right_eq box30327_0_gram6_checked box30327_0_gram7_checked

def box30327_0_gram3 : Tree 12 := .split 0 0x0 0 5 (61246738316794) box30327_0_gram4 box30327_0_gram5
private theorem box30327_0_gram3_checked : box30327_0_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_0_gram3_run box30327_0_gram3_left_eq box30327_0_gram3_right_eq box30327_0_gram4_checked box30327_0_gram5_checked

def box30327_0_gram1 : Tree 12 := .split 2 0x31202150 0 8 (108883598559678) box30327_0_gram2 box30327_0_gram3
private theorem box30327_0_gram1_checked : box30327_0_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_0_gram1_run box30327_0_gram1_left_eq box30327_0_gram1_right_eq box30327_0_gram2_checked box30327_0_gram3_checked

private theorem box30327_0_gram8_run : box30327_0_gram0_right.bind (run row30327Orientation.signs 0 0x0) = box30327_0_gram0_right :=
  run_from_zero row30327Orientation.signs 0 box30327_0_gram0_right

private def box30327_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram0_right 0 0 0 8 (108883598559678) false).map Grid.toRows)
private def box30327_0_gram8_left : Option (Grid 12) := box30327_0_gram8_leftRows.map Grid.ofRows
private theorem box30327_0_gram8_left_eq : splitChild? row30327Orientation.signs box30327_0_gram0_right 0 0 0 8 (108883598559678) false = box30327_0_gram8_left := by decide +kernel

private def box30327_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram0_right 0 0 0 8 (108883598559678) true).map Grid.toRows)
private def box30327_0_gram8_right : Option (Grid 12) := box30327_0_gram8_rightRows.map Grid.ofRows
private theorem box30327_0_gram8_right_eq : splitChild? row30327Orientation.signs box30327_0_gram0_right 0 0 0 8 (108883598559678) true = box30327_0_gram8_right := by decide +kernel

private theorem box30327_0_gram9_run : box30327_0_gram8_left.bind (run row30327Orientation.signs 0 0x0) = box30327_0_gram8_left :=
  run_from_zero row30327Orientation.signs 0 box30327_0_gram8_left

private def box30327_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram8_left 0 0 0 5 (156520458802562) false).map Grid.toRows)
private def box30327_0_gram9_left : Option (Grid 12) := box30327_0_gram9_leftRows.map Grid.ofRows
private theorem box30327_0_gram9_left_eq : splitChild? row30327Orientation.signs box30327_0_gram8_left 0 0 0 5 (156520458802562) false = box30327_0_gram9_left := by decide +kernel

private def box30327_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram8_left 0 0 0 5 (156520458802562) true).map Grid.toRows)
private def box30327_0_gram9_right : Option (Grid 12) := box30327_0_gram9_rightRows.map Grid.ofRows
private theorem box30327_0_gram9_right_eq : splitChild? row30327Orientation.signs box30327_0_gram8_left 0 0 0 5 (156520458802562) true = box30327_0_gram9_right := by decide +kernel

private def box30327_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram9_left.bind (run row30327Orientation.signs 3 0x805282102150))).map Grid.toRows)
private def box30327_0_gram10_run0 : Option (Grid 12) := box30327_0_gram10_run0Rows.map Grid.ofRows
private theorem box30327_0_gram10_run0_eq : (box30327_0_gram9_left.bind (run row30327Orientation.signs 3 0x805282102150)) = box30327_0_gram10_run0 := by decide +kernel

private theorem box30327_0_gram10_run : box30327_0_gram9_left.bind (run row30327Orientation.signs 3 0x805282102150) = box30327_0_gram10_run0 :=
  box30327_0_gram10_run0_eq

def box30327_0_gram10 : Tree 12 := .close 3 0x805282102150
private theorem box30327_0_gram10_checked : box30327_0_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box30327_0_gram10_run (by decide +kernel)

private def box30327_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram9_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_0_gram11_run0 : Option (Grid 12) := box30327_0_gram11_run0Rows.map Grid.ofRows
private theorem box30327_0_gram11_run0_eq : (box30327_0_gram9_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_0_gram11_run0 := by decide +kernel

private theorem box30327_0_gram11_run : box30327_0_gram9_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_0_gram11_run0 :=
  box30327_0_gram11_run0_eq

private def box30327_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram11_run0 0 0 0 8 (61246738316794) false).map Grid.toRows)
private def box30327_0_gram11_left : Option (Grid 12) := box30327_0_gram11_leftRows.map Grid.ofRows
private theorem box30327_0_gram11_left_eq : splitChild? row30327Orientation.signs box30327_0_gram11_run0 0 0 0 8 (61246738316794) false = box30327_0_gram11_left := by decide +kernel

private def box30327_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram11_run0 0 0 0 8 (61246738316794) true).map Grid.toRows)
private def box30327_0_gram11_right : Option (Grid 12) := box30327_0_gram11_rightRows.map Grid.ofRows
private theorem box30327_0_gram11_right_eq : splitChild? row30327Orientation.signs box30327_0_gram11_run0 0 0 0 8 (61246738316794) true = box30327_0_gram11_right := by decide +kernel

private def box30327_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram11_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_0_gram12_run0 : Option (Grid 12) := box30327_0_gram12_run0Rows.map Grid.ofRows
private theorem box30327_0_gram12_run0_eq : (box30327_0_gram11_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_0_gram12_run0 := by decide +kernel

private theorem box30327_0_gram12_run : box30327_0_gram11_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_0_gram12_run0 :=
  box30327_0_gram12_run0_eq

def box30327_0_gram12 : Tree 12 := .close 2 0x85208210
private theorem box30327_0_gram12_checked : box30327_0_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box30327_0_gram12_run (by decide +kernel)

private def box30327_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram11_right.bind (run row30327Orientation.signs 10 0x8520821021858150508281528052821021858150))).map Grid.toRows)
private def box30327_0_gram13_run0 : Option (Grid 12) := box30327_0_gram13_run0Rows.map Grid.ofRows
private theorem box30327_0_gram13_run0_eq : (box30327_0_gram11_right.bind (run row30327Orientation.signs 10 0x8520821021858150508281528052821021858150)) = box30327_0_gram13_run0 := by decide +kernel

private theorem box30327_0_gram13_run : box30327_0_gram11_right.bind (run row30327Orientation.signs 10 0x8520821021858150508281528052821021858150) = box30327_0_gram13_run0 :=
  box30327_0_gram13_run0_eq

def box30327_0_gram13 : Tree 12 := .close 10 0x8520821021858150508281528052821021858150
private theorem box30327_0_gram13_checked : box30327_0_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box30327_0_gram13_run (by decide +kernel)

def box30327_0_gram11 : Tree 12 := .split 1 0x2150 0 8 (61246738316794) box30327_0_gram12 box30327_0_gram13
private theorem box30327_0_gram11_checked : box30327_0_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box30327_0_gram11_run box30327_0_gram11_left_eq box30327_0_gram11_right_eq box30327_0_gram12_checked box30327_0_gram13_checked

def box30327_0_gram9 : Tree 12 := .split 0 0x0 0 5 (156520458802562) box30327_0_gram10 box30327_0_gram11
private theorem box30327_0_gram9_checked : box30327_0_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box30327_0_gram9_run box30327_0_gram9_left_eq box30327_0_gram9_right_eq box30327_0_gram10_checked box30327_0_gram11_checked

private theorem box30327_0_gram14_run : box30327_0_gram8_right.bind (run row30327Orientation.signs 0 0x0) = box30327_0_gram8_right :=
  run_from_zero row30327Orientation.signs 0 box30327_0_gram8_right

private def box30327_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram8_right 0 0 0 5 (156520458802562) false).map Grid.toRows)
private def box30327_0_gram14_left : Option (Grid 12) := box30327_0_gram14_leftRows.map Grid.ofRows
private theorem box30327_0_gram14_left_eq : splitChild? row30327Orientation.signs box30327_0_gram8_right 0 0 0 5 (156520458802562) false = box30327_0_gram14_left := by decide +kernel

private def box30327_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram8_right 0 0 0 5 (156520458802562) true).map Grid.toRows)
private def box30327_0_gram14_right : Option (Grid 12) := box30327_0_gram14_rightRows.map Grid.ofRows
private theorem box30327_0_gram14_right_eq : splitChild? row30327Orientation.signs box30327_0_gram8_right 0 0 0 5 (156520458802562) true = box30327_0_gram14_right := by decide +kernel

private def box30327_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram14_left.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_0_gram15_run0 : Option (Grid 12) := box30327_0_gram15_run0Rows.map Grid.ofRows
private theorem box30327_0_gram15_run0_eq : (box30327_0_gram14_left.bind (run row30327Orientation.signs 1 0x2150)) = box30327_0_gram15_run0 := by decide +kernel

private theorem box30327_0_gram15_run : box30327_0_gram14_left.bind (run row30327Orientation.signs 1 0x2150) = box30327_0_gram15_run0 :=
  box30327_0_gram15_run0_eq

private def box30327_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram15_run0 0 0 0 8 (156520458802562) false).map Grid.toRows)
private def box30327_0_gram15_left : Option (Grid 12) := box30327_0_gram15_leftRows.map Grid.ofRows
private theorem box30327_0_gram15_left_eq : splitChild? row30327Orientation.signs box30327_0_gram15_run0 0 0 0 8 (156520458802562) false = box30327_0_gram15_left := by decide +kernel

private def box30327_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram15_run0 0 0 0 8 (156520458802562) true).map Grid.toRows)
private def box30327_0_gram15_right : Option (Grid 12) := box30327_0_gram15_rightRows.map Grid.ofRows
private theorem box30327_0_gram15_right_eq : splitChild? row30327Orientation.signs box30327_0_gram15_run0 0 0 0 8 (156520458802562) true = box30327_0_gram15_right := by decide +kernel

private def box30327_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram15_left.bind (run row30327Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30327_0_gram16_run0 : Option (Grid 12) := box30327_0_gram16_run0Rows.map Grid.ofRows
private theorem box30327_0_gram16_run0_eq : (box30327_0_gram15_left.bind (run row30327Orientation.signs 1 0x8210)) = box30327_0_gram16_run0 := by decide +kernel

private theorem box30327_0_gram16_run : box30327_0_gram15_left.bind (run row30327Orientation.signs 1 0x8210) = box30327_0_gram16_run0 :=
  box30327_0_gram16_run0_eq

private def box30327_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram16_run0 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box30327_0_gram16_left : Option (Grid 12) := box30327_0_gram16_leftRows.map Grid.ofRows
private theorem box30327_0_gram16_left_eq : splitChild? row30327Orientation.signs box30327_0_gram16_run0 0 0 0 5 (132702028681120) false = box30327_0_gram16_left := by decide +kernel

private def box30327_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram16_run0 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box30327_0_gram16_right : Option (Grid 12) := box30327_0_gram16_rightRows.map Grid.ofRows
private theorem box30327_0_gram16_right_eq : splitChild? row30327Orientation.signs box30327_0_gram16_run0 0 0 0 5 (132702028681120) true = box30327_0_gram16_right := by decide +kernel

private def box30327_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram16_left.bind (run row30327Orientation.signs 5 0x85208210805281502150))).map Grid.toRows)
private def box30327_0_gram17_run0 : Option (Grid 12) := box30327_0_gram17_run0Rows.map Grid.ofRows
private theorem box30327_0_gram17_run0_eq : (box30327_0_gram16_left.bind (run row30327Orientation.signs 5 0x85208210805281502150)) = box30327_0_gram17_run0 := by decide +kernel

private theorem box30327_0_gram17_run : box30327_0_gram16_left.bind (run row30327Orientation.signs 5 0x85208210805281502150) = box30327_0_gram17_run0 :=
  box30327_0_gram17_run0_eq

def box30327_0_gram17 : Tree 12 := .close 5 0x85208210805281502150
private theorem box30327_0_gram17_checked : box30327_0_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box30327_0_gram17_run (by decide +kernel)

private def box30327_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram16_right.bind (run row30327Orientation.signs 4 0x8052825082108150))).map Grid.toRows)
private def box30327_0_gram18_run0 : Option (Grid 12) := box30327_0_gram18_run0Rows.map Grid.ofRows
private theorem box30327_0_gram18_run0_eq : (box30327_0_gram16_right.bind (run row30327Orientation.signs 4 0x8052825082108150)) = box30327_0_gram18_run0 := by decide +kernel

private theorem box30327_0_gram18_run : box30327_0_gram16_right.bind (run row30327Orientation.signs 4 0x8052825082108150) = box30327_0_gram18_run0 :=
  box30327_0_gram18_run0_eq

def box30327_0_gram18 : Tree 12 := .close 4 0x8052825082108150
private theorem box30327_0_gram18_checked : box30327_0_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box30327_0_gram18_run (by decide +kernel)

def box30327_0_gram16 : Tree 12 := .split 1 0x8210 0 5 (132702028681120) box30327_0_gram17 box30327_0_gram18
private theorem box30327_0_gram16_checked : box30327_0_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box30327_0_gram16_run box30327_0_gram16_left_eq box30327_0_gram16_right_eq box30327_0_gram17_checked box30327_0_gram18_checked

private def box30327_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram15_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_0_gram19_run0 : Option (Grid 12) := box30327_0_gram19_run0Rows.map Grid.ofRows
private theorem box30327_0_gram19_run0_eq : (box30327_0_gram15_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_0_gram19_run0 := by decide +kernel

private theorem box30327_0_gram19_run : box30327_0_gram15_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_0_gram19_run0 :=
  box30327_0_gram19_run0_eq

private def box30327_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram19_run0 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box30327_0_gram19_left : Option (Grid 12) := box30327_0_gram19_leftRows.map Grid.ofRows
private theorem box30327_0_gram19_left_eq : splitChild? row30327Orientation.signs box30327_0_gram19_run0 0 0 0 5 (132702028681120) false = box30327_0_gram19_left := by decide +kernel

private def box30327_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram19_run0 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box30327_0_gram19_right : Option (Grid 12) := box30327_0_gram19_rightRows.map Grid.ofRows
private theorem box30327_0_gram19_right_eq : splitChild? row30327Orientation.signs box30327_0_gram19_run0 0 0 0 5 (132702028681120) true = box30327_0_gram19_right := by decide +kernel

private def box30327_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram19_left.bind (run row30327Orientation.signs 2 0x21505310))).map Grid.toRows)
private def box30327_0_gram20_run0 : Option (Grid 12) := box30327_0_gram20_run0Rows.map Grid.ofRows
private theorem box30327_0_gram20_run0_eq : (box30327_0_gram19_left.bind (run row30327Orientation.signs 2 0x21505310)) = box30327_0_gram20_run0 := by decide +kernel

private theorem box30327_0_gram20_run : box30327_0_gram19_left.bind (run row30327Orientation.signs 2 0x21505310) = box30327_0_gram20_run0 :=
  box30327_0_gram20_run0_eq

private def box30327_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram20_run0 0 0 0 8 (180338888924004) false).map Grid.toRows)
private def box30327_0_gram20_left : Option (Grid 12) := box30327_0_gram20_leftRows.map Grid.ofRows
private theorem box30327_0_gram20_left_eq : splitChild? row30327Orientation.signs box30327_0_gram20_run0 0 0 0 8 (180338888924004) false = box30327_0_gram20_left := by decide +kernel

private def box30327_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram20_run0 0 0 0 8 (180338888924004) true).map Grid.toRows)
private def box30327_0_gram20_right : Option (Grid 12) := box30327_0_gram20_rightRows.map Grid.ofRows
private theorem box30327_0_gram20_right_eq : splitChild? row30327Orientation.signs box30327_0_gram20_run0 0 0 0 8 (180338888924004) true = box30327_0_gram20_right := by decide +kernel

private def box30327_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram20_left.bind (run row30327Orientation.signs 5 0x50323251538031808150))).map Grid.toRows)
private def box30327_0_gram21_run0 : Option (Grid 12) := box30327_0_gram21_run0Rows.map Grid.ofRows
private theorem box30327_0_gram21_run0_eq : (box30327_0_gram20_left.bind (run row30327Orientation.signs 5 0x50323251538031808150)) = box30327_0_gram21_run0 := by decide +kernel

private theorem box30327_0_gram21_run : box30327_0_gram20_left.bind (run row30327Orientation.signs 5 0x50323251538031808150) = box30327_0_gram21_run0 :=
  box30327_0_gram21_run0_eq

def box30327_0_gram21 : Tree 12 := .close 5 0x50323251538031808150
private theorem box30327_0_gram21_checked : box30327_0_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box30327_0_gram21_run (by decide +kernel)

private def box30327_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram20_right.bind (run row30327Orientation.signs 9 0x835050835380532032513150531031808130))).map Grid.toRows)
private def box30327_0_gram22_run0 : Option (Grid 12) := box30327_0_gram22_run0Rows.map Grid.ofRows
private theorem box30327_0_gram22_run0_eq : (box30327_0_gram20_right.bind (run row30327Orientation.signs 9 0x835050835380532032513150531031808130)) = box30327_0_gram22_run0 := by decide +kernel

private theorem box30327_0_gram22_run : box30327_0_gram20_right.bind (run row30327Orientation.signs 9 0x835050835380532032513150531031808130) = box30327_0_gram22_run0 :=
  box30327_0_gram22_run0_eq

def box30327_0_gram22 : Tree 12 := .close 9 0x835050835380532032513150531031808130
private theorem box30327_0_gram22_checked : box30327_0_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box30327_0_gram22_run (by decide +kernel)

def box30327_0_gram20 : Tree 12 := .split 2 0x21505310 0 8 (180338888924004) box30327_0_gram21 box30327_0_gram22
private theorem box30327_0_gram20_checked : box30327_0_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box30327_0_gram20_run box30327_0_gram20_left_eq box30327_0_gram20_right_eq box30327_0_gram21_checked box30327_0_gram22_checked

private def box30327_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram19_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a0421074a9a4b842a6b485a964a254a05470b3a083b453b05364a2b0524052a942b23132503150532031205410421053a8a3b532858254325440524380534053205410421040524380541042a640a6a08564a2605232b1425140512150))).map Grid.toRows)
private def box30327_0_gram23_run0 : Option (Grid 12) := box30327_0_gram23_run0Rows.map Grid.ofRows
private theorem box30327_0_gram23_run0_eq : (box30327_0_gram19_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a0421074a9a4b842a6b485a964a254a05470b3a083b453b05364a2b0524052a942b23132503150532031205410421053a8a3b532858254325440524380534053205410421040524380541042a640a6a08564a2605232b1425140512150)) = box30327_0_gram23_run0 := by decide +kernel

private def box30327_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram23_run0.bind (run row30327Orientation.signs 20 0x64977496769464a276a074a0421074a9a4b842a6b485a964a254a05470b3a083b453b05364a2b052))).map Grid.toRows)
private def box30327_0_gram23_run32 : Option (Grid 12) := box30327_0_gram23_run32Rows.map Grid.ofRows
private theorem box30327_0_gram23_run32_eq : (box30327_0_gram23_run0.bind (run row30327Orientation.signs 20 0x64977496769464a276a074a0421074a9a4b842a6b485a964a254a05470b3a083b453b05364a2b052)) = box30327_0_gram23_run32 := by decide +kernel

private theorem box30327_0_gram23_run : box30327_0_gram19_right.bind (run row30327Orientation.signs 52 0x64977496769464a276a074a0421074a9a4b842a6b485a964a254a05470b3a083b453b05364a2b0524052a942b23132503150532031205410421053a8a3b532858254325440524380534053205410421040524380541042a640a6a08564a2605232b1425140512150) = box30327_0_gram23_run32 :=
  run_from_eq row30327Orientation.signs 32 20 0x64977496769464a276a074a0421074a9a4b842a6b485a964a254a05470b3a083b453b05364a2b0524052a942b23132503150532031205410421053a8a3b532858254325440524380534053205410421040524380541042a640a6a08564a2605232b1425140512150 box30327_0_gram23_run0_eq (box30327_0_gram23_run32_eq)

def box30327_0_gram23 : Tree 12 := .close 52 0x64977496769464a276a074a0421074a9a4b842a6b485a964a254a05470b3a083b453b05364a2b0524052a942b23132503150532031205410421053a8a3b532858254325440524380534053205410421040524380541042a640a6a08564a2605232b1425140512150
private theorem box30327_0_gram23_checked : box30327_0_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box30327_0_gram23_run (by decide +kernel)

def box30327_0_gram19 : Tree 12 := .split 2 0x31808130 0 5 (132702028681120) box30327_0_gram20 box30327_0_gram23
private theorem box30327_0_gram19_checked : box30327_0_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box30327_0_gram19_run box30327_0_gram19_left_eq box30327_0_gram19_right_eq box30327_0_gram20_checked box30327_0_gram23_checked

def box30327_0_gram15 : Tree 12 := .split 1 0x2150 0 8 (156520458802562) box30327_0_gram16 box30327_0_gram19
private theorem box30327_0_gram15_checked : box30327_0_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box30327_0_gram15_run box30327_0_gram15_left_eq box30327_0_gram15_right_eq box30327_0_gram16_checked box30327_0_gram19_checked

private def box30327_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram14_right.bind (run row30327Orientation.signs 32 0x42a664a24052405154104210405240515410405240515410421042a664a24052405154104210405240515410405254104210405240515410421040525410421040a240515410421042a6a08464a240a240515410421042a664a240a2421042a640a6a08564a2a0526052425140512150))).map Grid.toRows)
private def box30327_0_gram24_run0 : Option (Grid 12) := box30327_0_gram24_run0Rows.map Grid.ofRows
private theorem box30327_0_gram24_run0_eq : (box30327_0_gram14_right.bind (run row30327Orientation.signs 32 0x42a664a24052405154104210405240515410405240515410421042a664a24052405154104210405240515410405254104210405240515410421040525410421040a240515410421042a6a08464a240a240515410421042a664a240a2421042a640a6a08564a2a0526052425140512150)) = box30327_0_gram24_run0 := by decide +kernel

private def box30327_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram24_run0.bind (run row30327Orientation.signs 24 0x42a664a24052405154104210405240515410405240515410421042a664a2405240515410421040524051541040525410))).map Grid.toRows)
private def box30327_0_gram24_run32 : Option (Grid 12) := box30327_0_gram24_run32Rows.map Grid.ofRows
private theorem box30327_0_gram24_run32_eq : (box30327_0_gram24_run0.bind (run row30327Orientation.signs 24 0x42a664a24052405154104210405240515410405240515410421042a664a2405240515410421040524051541040525410)) = box30327_0_gram24_run32 := by decide +kernel

private theorem box30327_0_gram24_run : box30327_0_gram14_right.bind (run row30327Orientation.signs 56 0x42a664a24052405154104210405240515410405240515410421042a664a24052405154104210405240515410405254104210405240515410421040525410421040a240515410421042a6a08464a240a240515410421042a664a240a2421042a640a6a08564a2a0526052425140512150) = box30327_0_gram24_run32 :=
  run_from_eq row30327Orientation.signs 32 24 0x42a664a24052405154104210405240515410405240515410421042a664a24052405154104210405240515410405254104210405240515410421040525410421040a240515410421042a6a08464a240a240515410421042a664a240a2421042a640a6a08564a2a0526052425140512150 box30327_0_gram24_run0_eq (box30327_0_gram24_run32_eq)

private def box30327_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram24_run32 0 0 0 8 (156520458802562) false).map Grid.toRows)
private def box30327_0_gram24_left : Option (Grid 12) := box30327_0_gram24_leftRows.map Grid.ofRows
private theorem box30327_0_gram24_left_eq : splitChild? row30327Orientation.signs box30327_0_gram24_run32 0 0 0 8 (156520458802562) false = box30327_0_gram24_left := by decide +kernel

private def box30327_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_0_gram24_run32 0 0 0 8 (156520458802562) true).map Grid.toRows)
private def box30327_0_gram24_right : Option (Grid 12) := box30327_0_gram24_rightRows.map Grid.ofRows
private theorem box30327_0_gram24_right_eq : splitChild? row30327Orientation.signs box30327_0_gram24_run32 0 0 0 8 (156520458802562) true = box30327_0_gram24_right := by decide +kernel

private def box30327_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram24_left.bind (run row30327Orientation.signs 32 0x50415420421042a621a5a15464a24052405150415410421042a621a5a15464a2405240515410421042a621a5a15464a2405240515410421042a621a5a15464a24052405154104210405240515410421042a664a2405240515410421042a664a24052405154104210))).map Grid.toRows)
private def box30327_0_gram25_run0 : Option (Grid 12) := box30327_0_gram25_run0Rows.map Grid.ofRows
private theorem box30327_0_gram25_run0_eq : (box30327_0_gram24_left.bind (run row30327Orientation.signs 32 0x50415420421042a621a5a15464a24052405150415410421042a621a5a15464a2405240515410421042a621a5a15464a2405240515410421042a621a5a15464a24052405154104210405240515410421042a664a2405240515410421042a664a24052405154104210)) = box30327_0_gram25_run0 := by decide +kernel

private def box30327_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram25_run0.bind (run row30327Orientation.signs 20 0x50415420421042a621a5a15464a24052405150415410421042a621a5a15464a24052405154104210))).map Grid.toRows)
private def box30327_0_gram25_run32 : Option (Grid 12) := box30327_0_gram25_run32Rows.map Grid.ofRows
private theorem box30327_0_gram25_run32_eq : (box30327_0_gram25_run0.bind (run row30327Orientation.signs 20 0x50415420421042a621a5a15464a24052405150415410421042a621a5a15464a24052405154104210)) = box30327_0_gram25_run32 := by decide +kernel

private theorem box30327_0_gram25_run : box30327_0_gram24_left.bind (run row30327Orientation.signs 52 0x50415420421042a621a5a15464a24052405150415410421042a621a5a15464a2405240515410421042a621a5a15464a2405240515410421042a621a5a15464a24052405154104210405240515410421042a664a2405240515410421042a664a24052405154104210) = box30327_0_gram25_run32 :=
  run_from_eq row30327Orientation.signs 32 20 0x50415420421042a621a5a15464a24052405150415410421042a621a5a15464a2405240515410421042a621a5a15464a2405240515410421042a621a5a15464a24052405154104210405240515410421042a664a2405240515410421042a664a24052405154104210 box30327_0_gram25_run0_eq (box30327_0_gram25_run32_eq)

def box30327_0_gram25 : Tree 12 := .close 52 0x50415420421042a621a5a15464a24052405150415410421042a621a5a15464a2405240515410421042a621a5a15464a2405240515410421042a621a5a15464a24052405154104210405240515410421042a664a2405240515410421042a664a24052405154104210
private theorem box30327_0_gram25_checked : box30327_0_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box30327_0_gram25_run (by decide +kernel)

private def box30327_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_0_gram24_right.bind (run row30327Orientation.signs 8 0x50415420405242a0541040a6a08460a2))).map Grid.toRows)
private def box30327_0_gram26_run0 : Option (Grid 12) := box30327_0_gram26_run0Rows.map Grid.ofRows
private theorem box30327_0_gram26_run0_eq : (box30327_0_gram24_right.bind (run row30327Orientation.signs 8 0x50415420405242a0541040a6a08460a2)) = box30327_0_gram26_run0 := by decide +kernel

private theorem box30327_0_gram26_run : box30327_0_gram24_right.bind (run row30327Orientation.signs 8 0x50415420405242a0541040a6a08460a2) = box30327_0_gram26_run0 :=
  box30327_0_gram26_run0_eq

def box30327_0_gram26 : Tree 12 := .close 8 0x50415420405242a0541040a6a08460a2
private theorem box30327_0_gram26_checked : box30327_0_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box30327_0_gram26_run (by decide +kernel)

def box30327_0_gram24 : Tree 12 := .split 56 0x42a664a24052405154104210405240515410405240515410421042a664a24052405154104210405240515410405254104210405240515410421040525410421040a240515410421042a6a08464a240a240515410421042a664a240a2421042a640a6a08564a2a0526052425140512150 0 8 (156520458802562) box30327_0_gram25 box30327_0_gram26
private theorem box30327_0_gram24_checked : box30327_0_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box30327_0_gram24_run box30327_0_gram24_left_eq box30327_0_gram24_right_eq box30327_0_gram25_checked box30327_0_gram26_checked

def box30327_0_gram14 : Tree 12 := .split 0 0x0 0 5 (156520458802562) box30327_0_gram15 box30327_0_gram24
private theorem box30327_0_gram14_checked : box30327_0_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box30327_0_gram14_run box30327_0_gram14_left_eq box30327_0_gram14_right_eq box30327_0_gram15_checked box30327_0_gram24_checked

def box30327_0_gram8 : Tree 12 := .split 0 0x0 0 8 (108883598559678) box30327_0_gram9 box30327_0_gram14
private theorem box30327_0_gram8_checked : box30327_0_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_0_gram8_run box30327_0_gram8_left_eq box30327_0_gram8_right_eq box30327_0_gram9_checked box30327_0_gram14_checked

def box30327_0_gram0 : Tree 12 := .split 7 0x218553b881b582a542a565a254a1 0 5 (108883598559678) box30327_0_gram1 box30327_0_gram8
private theorem box30327_0_gram0_checked : box30327_0_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_0_start = true :=
  Tree.checkToFrom_split_eq box30327_0_gram0_run box30327_0_gram0_left_eq box30327_0_gram0_right_eq box30327_0_gram1_checked box30327_0_gram8_checked

def box30327_0 : CoherenceTree 12 := .box box30327_0_gram0

theorem box30327_0_checked : box30327_0.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30327_0_gram0)
    box30327_0_start_eq box30327_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
