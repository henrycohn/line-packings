module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30327_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30327_2_start : Option (Grid 12) := box30327_2_startRows.map Grid.ofRows
private theorem box30327_2_start_eq : (some (angleStart row30327Pattern row30327Cuts (204526754952379, 204896190859312))) = box30327_2_start := by decide +kernel

private def box30327_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_start.bind (run row30327Orientation.signs 6 0x4285218553b881b582a565a2))).map Grid.toRows)
private def box30327_2_gram0_run0 : Option (Grid 12) := box30327_2_gram0_run0Rows.map Grid.ofRows
private theorem box30327_2_gram0_run0_eq : (box30327_2_start.bind (run row30327Orientation.signs 6 0x4285218553b881b582a565a2)) = box30327_2_gram0_run0 := by decide +kernel

private theorem box30327_2_gram0_run : box30327_2_start.bind (run row30327Orientation.signs 6 0x4285218553b881b582a565a2) = box30327_2_gram0_run0 :=
  box30327_2_gram0_run0_eq

private def box30327_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram0_run0 0 0 0 5 (110324860391599) false).map Grid.toRows)
private def box30327_2_gram0_left : Option (Grid 12) := box30327_2_gram0_leftRows.map Grid.ofRows
private theorem box30327_2_gram0_left_eq : splitChild? row30327Orientation.signs box30327_2_gram0_run0 0 0 0 5 (110324860391599) false = box30327_2_gram0_left := by decide +kernel

private def box30327_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram0_run0 0 0 0 5 (110324860391599) true).map Grid.toRows)
private def box30327_2_gram0_right : Option (Grid 12) := box30327_2_gram0_rightRows.map Grid.ofRows
private theorem box30327_2_gram0_right_eq : splitChild? row30327Orientation.signs box30327_2_gram0_run0 0 0 0 5 (110324860391599) true = box30327_2_gram0_right := by decide +kernel

private def box30327_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram0_left.bind (run row30327Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30327_2_gram1_run0 : Option (Grid 12) := box30327_2_gram1_run0Rows.map Grid.ofRows
private theorem box30327_2_gram1_run0_eq : (box30327_2_gram0_left.bind (run row30327Orientation.signs 2 0x31202150)) = box30327_2_gram1_run0 := by decide +kernel

private theorem box30327_2_gram1_run : box30327_2_gram0_left.bind (run row30327Orientation.signs 2 0x31202150) = box30327_2_gram1_run0 :=
  box30327_2_gram1_run0_eq

private def box30327_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram1_run0 0 0 0 8 (110324860391599) false).map Grid.toRows)
private def box30327_2_gram1_left : Option (Grid 12) := box30327_2_gram1_leftRows.map Grid.ofRows
private theorem box30327_2_gram1_left_eq : splitChild? row30327Orientation.signs box30327_2_gram1_run0 0 0 0 8 (110324860391599) false = box30327_2_gram1_left := by decide +kernel

private def box30327_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram1_run0 0 0 0 8 (110324860391599) true).map Grid.toRows)
private def box30327_2_gram1_right : Option (Grid 12) := box30327_2_gram1_rightRows.map Grid.ofRows
private theorem box30327_2_gram1_right_eq : splitChild? row30327Orientation.signs box30327_2_gram1_run0 0 0 0 8 (110324860391599) true = box30327_2_gram1_right := by decide +kernel

private def box30327_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram1_left.bind (run row30327Orientation.signs 8 0x32858253823053203210318081208210))).map Grid.toRows)
private def box30327_2_gram2_run0 : Option (Grid 12) := box30327_2_gram2_run0Rows.map Grid.ofRows
private theorem box30327_2_gram2_run0_eq : (box30327_2_gram1_left.bind (run row30327Orientation.signs 8 0x32858253823053203210318081208210)) = box30327_2_gram2_run0 := by decide +kernel

private theorem box30327_2_gram2_run : box30327_2_gram1_left.bind (run row30327Orientation.signs 8 0x32858253823053203210318081208210) = box30327_2_gram2_run0 :=
  box30327_2_gram2_run0_eq

def box30327_2_gram2 : Tree 12 := .close 8 0x32858253823053203210318081208210
private theorem box30327_2_gram2_checked : box30327_2_gram2.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram2_run (by decide +kernel)

private theorem box30327_2_gram3_run : box30327_2_gram1_right.bind (run row30327Orientation.signs 0 0x0) = box30327_2_gram1_right :=
  run_from_zero row30327Orientation.signs 0 box30327_2_gram1_right

private def box30327_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram1_right 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box30327_2_gram3_left : Option (Grid 12) := box30327_2_gram3_leftRows.map Grid.ofRows
private theorem box30327_2_gram3_left_eq : splitChild? row30327Orientation.signs box30327_2_gram1_right 0 0 0 5 (63039195157742) false = box30327_2_gram3_left := by decide +kernel

private def box30327_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram1_right 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box30327_2_gram3_right : Option (Grid 12) := box30327_2_gram3_rightRows.map Grid.ofRows
private theorem box30327_2_gram3_right_eq : splitChild? row30327Orientation.signs box30327_2_gram1_right 0 0 0 5 (63039195157742) true = box30327_2_gram3_right := by decide +kernel

private def box30327_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram3_left.bind (run row30327Orientation.signs 3 0x308580535310))).map Grid.toRows)
private def box30327_2_gram4_run0 : Option (Grid 12) := box30327_2_gram4_run0Rows.map Grid.ofRows
private theorem box30327_2_gram4_run0_eq : (box30327_2_gram3_left.bind (run row30327Orientation.signs 3 0x308580535310)) = box30327_2_gram4_run0 := by decide +kernel

private theorem box30327_2_gram4_run : box30327_2_gram3_left.bind (run row30327Orientation.signs 3 0x308580535310) = box30327_2_gram4_run0 :=
  box30327_2_gram4_run0_eq

def box30327_2_gram4 : Tree 12 := .close 3 0x308580535310
private theorem box30327_2_gram4_checked : box30327_2_gram4.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram4_run (by decide +kernel)

private def box30327_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram3_right.bind (run row30327Orientation.signs 4 0x8053532032102150))).map Grid.toRows)
private def box30327_2_gram5_run0 : Option (Grid 12) := box30327_2_gram5_run0Rows.map Grid.ofRows
private theorem box30327_2_gram5_run0_eq : (box30327_2_gram3_right.bind (run row30327Orientation.signs 4 0x8053532032102150)) = box30327_2_gram5_run0 := by decide +kernel

private theorem box30327_2_gram5_run : box30327_2_gram3_right.bind (run row30327Orientation.signs 4 0x8053532032102150) = box30327_2_gram5_run0 :=
  box30327_2_gram5_run0_eq

private def box30327_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram5_run0 0 0 0 8 (168293606200603) false).map Grid.toRows)
private def box30327_2_gram5_left : Option (Grid 12) := box30327_2_gram5_leftRows.map Grid.ofRows
private theorem box30327_2_gram5_left_eq : splitChild? row30327Orientation.signs box30327_2_gram5_run0 0 0 0 8 (168293606200603) false = box30327_2_gram5_left := by decide +kernel

private def box30327_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram5_run0 0 0 0 8 (168293606200603) true).map Grid.toRows)
private def box30327_2_gram5_right : Option (Grid 12) := box30327_2_gram5_rightRows.map Grid.ofRows
private theorem box30327_2_gram5_right_eq : splitChild? row30327Orientation.signs box30327_2_gram5_run0 0 0 0 8 (168293606200603) true = box30327_2_gram5_right := by decide +kernel

private def box30327_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram5_left.bind (run row30327Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box30327_2_gram6_run0 : Option (Grid 12) := box30327_2_gram6_run0Rows.map Grid.ofRows
private theorem box30327_2_gram6_run0_eq : (box30327_2_gram5_left.bind (run row30327Orientation.signs 2 0x80535380)) = box30327_2_gram6_run0 := by decide +kernel

private theorem box30327_2_gram6_run : box30327_2_gram5_left.bind (run row30327Orientation.signs 2 0x80535380) = box30327_2_gram6_run0 :=
  box30327_2_gram6_run0_eq

def box30327_2_gram6 : Tree 12 := .close 2 0x80535380
private theorem box30327_2_gram6_checked : box30327_2_gram6.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram6_run (by decide +kernel)

private def box30327_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram5_right.bind (run row30327Orientation.signs 2 0x31808130))).map Grid.toRows)
private def box30327_2_gram7_run0 : Option (Grid 12) := box30327_2_gram7_run0Rows.map Grid.ofRows
private theorem box30327_2_gram7_run0_eq : (box30327_2_gram5_right.bind (run row30327Orientation.signs 2 0x31808130)) = box30327_2_gram7_run0 := by decide +kernel

private theorem box30327_2_gram7_run : box30327_2_gram5_right.bind (run row30327Orientation.signs 2 0x31808130) = box30327_2_gram7_run0 :=
  box30327_2_gram7_run0_eq

private def box30327_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram7_run0 0 0 0 5 (87395265935822) false).map Grid.toRows)
private def box30327_2_gram7_left : Option (Grid 12) := box30327_2_gram7_leftRows.map Grid.ofRows
private theorem box30327_2_gram7_left_eq : splitChild? row30327Orientation.signs box30327_2_gram7_run0 0 0 0 5 (87395265935822) false = box30327_2_gram7_left := by decide +kernel

private def box30327_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram7_run0 0 0 0 5 (87395265935822) true).map Grid.toRows)
private def box30327_2_gram7_right : Option (Grid 12) := box30327_2_gram7_rightRows.map Grid.ofRows
private theorem box30327_2_gram7_right_eq : splitChild? row30327Orientation.signs box30327_2_gram7_run0 0 0 0 5 (87395265935822) true = box30327_2_gram7_right := by decide +kernel

private def box30327_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram7_left.bind (run row30327Orientation.signs 2 0x85305310))).map Grid.toRows)
private def box30327_2_gram8_run0 : Option (Grid 12) := box30327_2_gram8_run0Rows.map Grid.ofRows
private theorem box30327_2_gram8_run0_eq : (box30327_2_gram7_left.bind (run row30327Orientation.signs 2 0x85305310)) = box30327_2_gram8_run0 := by decide +kernel

private theorem box30327_2_gram8_run : box30327_2_gram7_left.bind (run row30327Orientation.signs 2 0x85305310) = box30327_2_gram8_run0 :=
  box30327_2_gram8_run0_eq

def box30327_2_gram8 : Tree 12 := .close 2 0x85305310
private theorem box30327_2_gram8_checked : box30327_2_gram8.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram8_run (by decide +kernel)

private def box30327_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram7_right.bind (run row30327Orientation.signs 5 0x85305320325131502150))).map Grid.toRows)
private def box30327_2_gram9_run0 : Option (Grid 12) := box30327_2_gram9_run0Rows.map Grid.ofRows
private theorem box30327_2_gram9_run0_eq : (box30327_2_gram7_right.bind (run row30327Orientation.signs 5 0x85305320325131502150)) = box30327_2_gram9_run0 := by decide +kernel

private theorem box30327_2_gram9_run : box30327_2_gram7_right.bind (run row30327Orientation.signs 5 0x85305320325131502150) = box30327_2_gram9_run0 :=
  box30327_2_gram9_run0_eq

def box30327_2_gram9 : Tree 12 := .close 5 0x85305320325131502150
private theorem box30327_2_gram9_checked : box30327_2_gram9.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box30327_2_gram9_run (by decide +kernel)

def box30327_2_gram7 : Tree 12 := .split 2 0x31808130 0 5 (87395265935822) box30327_2_gram8 box30327_2_gram9
private theorem box30327_2_gram7_checked : box30327_2_gram7.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box30327_2_gram7_run box30327_2_gram7_left_eq box30327_2_gram7_right_eq box30327_2_gram8_checked box30327_2_gram9_checked

def box30327_2_gram5 : Tree 12 := .split 4 0x8053532032102150 0 8 (168293606200603) box30327_2_gram6 box30327_2_gram7
private theorem box30327_2_gram5_checked : box30327_2_gram5.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box30327_2_gram5_run box30327_2_gram5_left_eq box30327_2_gram5_right_eq box30327_2_gram6_checked box30327_2_gram7_checked

def box30327_2_gram3 : Tree 12 := .split 0 0x0 0 5 (63039195157742) box30327_2_gram4 box30327_2_gram5
private theorem box30327_2_gram3_checked : box30327_2_gram3.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30327_2_gram3_run box30327_2_gram3_left_eq box30327_2_gram3_right_eq box30327_2_gram4_checked box30327_2_gram5_checked

def box30327_2_gram1 : Tree 12 := .split 2 0x31202150 0 8 (110324860391599) box30327_2_gram2 box30327_2_gram3
private theorem box30327_2_gram1_checked : box30327_2_gram1.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30327_2_gram1_run box30327_2_gram1_left_eq box30327_2_gram1_right_eq box30327_2_gram2_checked box30327_2_gram3_checked

private def box30327_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram0_right.bind (run row30327Orientation.signs 1 0x4051))).map Grid.toRows)
private def box30327_2_gram10_run0 : Option (Grid 12) := box30327_2_gram10_run0Rows.map Grid.ofRows
private theorem box30327_2_gram10_run0_eq : (box30327_2_gram0_right.bind (run row30327Orientation.signs 1 0x4051)) = box30327_2_gram10_run0 := by decide +kernel

private theorem box30327_2_gram10_run : box30327_2_gram0_right.bind (run row30327Orientation.signs 1 0x4051) = box30327_2_gram10_run0 :=
  box30327_2_gram10_run0_eq

private def box30327_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram10_run0 0 0 0 8 (110324860391599) false).map Grid.toRows)
private def box30327_2_gram10_left : Option (Grid 12) := box30327_2_gram10_leftRows.map Grid.ofRows
private theorem box30327_2_gram10_left_eq : splitChild? row30327Orientation.signs box30327_2_gram10_run0 0 0 0 8 (110324860391599) false = box30327_2_gram10_left := by decide +kernel

private def box30327_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram10_run0 0 0 0 8 (110324860391599) true).map Grid.toRows)
private def box30327_2_gram10_right : Option (Grid 12) := box30327_2_gram10_rightRows.map Grid.ofRows
private theorem box30327_2_gram10_right_eq : splitChild? row30327Orientation.signs box30327_2_gram10_run0 0 0 0 8 (110324860391599) true = box30327_2_gram10_right := by decide +kernel

private theorem box30327_2_gram11_run : box30327_2_gram10_left.bind (run row30327Orientation.signs 0 0x0) = box30327_2_gram10_left :=
  run_from_zero row30327Orientation.signs 0 box30327_2_gram10_left

private def box30327_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram10_left 0 0 0 5 (157610525625455) false).map Grid.toRows)
private def box30327_2_gram11_left : Option (Grid 12) := box30327_2_gram11_leftRows.map Grid.ofRows
private theorem box30327_2_gram11_left_eq : splitChild? row30327Orientation.signs box30327_2_gram10_left 0 0 0 5 (157610525625455) false = box30327_2_gram11_left := by decide +kernel

private def box30327_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram10_left 0 0 0 5 (157610525625455) true).map Grid.toRows)
private def box30327_2_gram11_right : Option (Grid 12) := box30327_2_gram11_rightRows.map Grid.ofRows
private theorem box30327_2_gram11_right_eq : splitChild? row30327Orientation.signs box30327_2_gram10_left 0 0 0 5 (157610525625455) true = box30327_2_gram11_right := by decide +kernel

private def box30327_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram11_left.bind (run row30327Orientation.signs 3 0x805282102150))).map Grid.toRows)
private def box30327_2_gram12_run0 : Option (Grid 12) := box30327_2_gram12_run0Rows.map Grid.ofRows
private theorem box30327_2_gram12_run0_eq : (box30327_2_gram11_left.bind (run row30327Orientation.signs 3 0x805282102150)) = box30327_2_gram12_run0 := by decide +kernel

private theorem box30327_2_gram12_run : box30327_2_gram11_left.bind (run row30327Orientation.signs 3 0x805282102150) = box30327_2_gram12_run0 :=
  box30327_2_gram12_run0_eq

def box30327_2_gram12 : Tree 12 := .close 3 0x805282102150
private theorem box30327_2_gram12_checked : box30327_2_gram12.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram12_run (by decide +kernel)

private def box30327_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram11_right.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_2_gram13_run0 : Option (Grid 12) := box30327_2_gram13_run0Rows.map Grid.ofRows
private theorem box30327_2_gram13_run0_eq : (box30327_2_gram11_right.bind (run row30327Orientation.signs 1 0x2150)) = box30327_2_gram13_run0 := by decide +kernel

private theorem box30327_2_gram13_run : box30327_2_gram11_right.bind (run row30327Orientation.signs 1 0x2150) = box30327_2_gram13_run0 :=
  box30327_2_gram13_run0_eq

private def box30327_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram13_run0 0 0 0 8 (63039195157742) false).map Grid.toRows)
private def box30327_2_gram13_left : Option (Grid 12) := box30327_2_gram13_leftRows.map Grid.ofRows
private theorem box30327_2_gram13_left_eq : splitChild? row30327Orientation.signs box30327_2_gram13_run0 0 0 0 8 (63039195157742) false = box30327_2_gram13_left := by decide +kernel

private def box30327_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram13_run0 0 0 0 8 (63039195157742) true).map Grid.toRows)
private def box30327_2_gram13_right : Option (Grid 12) := box30327_2_gram13_rightRows.map Grid.ofRows
private theorem box30327_2_gram13_right_eq : splitChild? row30327Orientation.signs box30327_2_gram13_run0 0 0 0 8 (63039195157742) true = box30327_2_gram13_right := by decide +kernel

private def box30327_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram13_left.bind (run row30327Orientation.signs 2 0x85208210))).map Grid.toRows)
private def box30327_2_gram14_run0 : Option (Grid 12) := box30327_2_gram14_run0Rows.map Grid.ofRows
private theorem box30327_2_gram14_run0_eq : (box30327_2_gram13_left.bind (run row30327Orientation.signs 2 0x85208210)) = box30327_2_gram14_run0 := by decide +kernel

private theorem box30327_2_gram14_run : box30327_2_gram13_left.bind (run row30327Orientation.signs 2 0x85208210) = box30327_2_gram14_run0 :=
  box30327_2_gram14_run0_eq

def box30327_2_gram14 : Tree 12 := .close 2 0x85208210
private theorem box30327_2_gram14_checked : box30327_2_gram14.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram14_run (by decide +kernel)

private def box30327_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram13_right.bind (run row30327Orientation.signs 1 0x8210))).map Grid.toRows)
private def box30327_2_gram15_run0 : Option (Grid 12) := box30327_2_gram15_run0Rows.map Grid.ofRows
private theorem box30327_2_gram15_run0_eq : (box30327_2_gram13_right.bind (run row30327Orientation.signs 1 0x8210)) = box30327_2_gram15_run0 := by decide +kernel

private theorem box30327_2_gram15_run : box30327_2_gram13_right.bind (run row30327Orientation.signs 1 0x8210) = box30327_2_gram15_run0 :=
  box30327_2_gram15_run0_eq

private def box30327_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram15_run0 0 0 0 5 (181253358242383) false).map Grid.toRows)
private def box30327_2_gram15_left : Option (Grid 12) := box30327_2_gram15_leftRows.map Grid.ofRows
private theorem box30327_2_gram15_left_eq : splitChild? row30327Orientation.signs box30327_2_gram15_run0 0 0 0 5 (181253358242383) false = box30327_2_gram15_left := by decide +kernel

private def box30327_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram15_run0 0 0 0 5 (181253358242383) true).map Grid.toRows)
private def box30327_2_gram15_right : Option (Grid 12) := box30327_2_gram15_rightRows.map Grid.ofRows
private theorem box30327_2_gram15_right_eq : splitChild? row30327Orientation.signs box30327_2_gram15_run0 0 0 0 5 (181253358242383) true = box30327_2_gram15_right := by decide +kernel

private def box30327_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram15_left.bind (run row30327Orientation.signs 2 0x80528250))).map Grid.toRows)
private def box30327_2_gram16_run0 : Option (Grid 12) := box30327_2_gram16_run0Rows.map Grid.ofRows
private theorem box30327_2_gram16_run0_eq : (box30327_2_gram15_left.bind (run row30327Orientation.signs 2 0x80528250)) = box30327_2_gram16_run0 := by decide +kernel

private theorem box30327_2_gram16_run : box30327_2_gram15_left.bind (run row30327Orientation.signs 2 0x80528250) = box30327_2_gram16_run0 :=
  box30327_2_gram16_run0_eq

def box30327_2_gram16 : Tree 12 := .close 2 0x80528250
private theorem box30327_2_gram16_checked : box30327_2_gram16.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram16_run (by decide +kernel)

private def box30327_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram15_right.bind (run row30327Orientation.signs 5 0x52808250821021858150))).map Grid.toRows)
private def box30327_2_gram17_run0 : Option (Grid 12) := box30327_2_gram17_run0Rows.map Grid.ofRows
private theorem box30327_2_gram17_run0_eq : (box30327_2_gram15_right.bind (run row30327Orientation.signs 5 0x52808250821021858150)) = box30327_2_gram17_run0 := by decide +kernel

private theorem box30327_2_gram17_run : box30327_2_gram15_right.bind (run row30327Orientation.signs 5 0x52808250821021858150) = box30327_2_gram17_run0 :=
  box30327_2_gram17_run0_eq

def box30327_2_gram17 : Tree 12 := .close 5 0x52808250821021858150
private theorem box30327_2_gram17_checked : box30327_2_gram17.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box30327_2_gram17_run (by decide +kernel)

def box30327_2_gram15 : Tree 12 := .split 1 0x8210 0 5 (181253358242383) box30327_2_gram16 box30327_2_gram17
private theorem box30327_2_gram15_checked : box30327_2_gram15.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box30327_2_gram15_run box30327_2_gram15_left_eq box30327_2_gram15_right_eq box30327_2_gram16_checked box30327_2_gram17_checked

def box30327_2_gram13 : Tree 12 := .split 1 0x2150 0 8 (63039195157742) box30327_2_gram14 box30327_2_gram15
private theorem box30327_2_gram13_checked : box30327_2_gram13.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box30327_2_gram13_run box30327_2_gram13_left_eq box30327_2_gram13_right_eq box30327_2_gram14_checked box30327_2_gram15_checked

def box30327_2_gram11 : Tree 12 := .split 0 0x0 0 5 (157610525625455) box30327_2_gram12 box30327_2_gram13
private theorem box30327_2_gram11_checked : box30327_2_gram11.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box30327_2_gram11_run box30327_2_gram11_left_eq box30327_2_gram11_right_eq box30327_2_gram12_checked box30327_2_gram13_checked

private theorem box30327_2_gram18_run : box30327_2_gram10_right.bind (run row30327Orientation.signs 0 0x0) = box30327_2_gram10_right :=
  run_from_zero row30327Orientation.signs 0 box30327_2_gram10_right

private def box30327_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram10_right 0 0 0 5 (157610525625455) false).map Grid.toRows)
private def box30327_2_gram18_left : Option (Grid 12) := box30327_2_gram18_leftRows.map Grid.ofRows
private theorem box30327_2_gram18_left_eq : splitChild? row30327Orientation.signs box30327_2_gram10_right 0 0 0 5 (157610525625455) false = box30327_2_gram18_left := by decide +kernel

private def box30327_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram10_right 0 0 0 5 (157610525625455) true).map Grid.toRows)
private def box30327_2_gram18_right : Option (Grid 12) := box30327_2_gram18_rightRows.map Grid.ofRows
private theorem box30327_2_gram18_right_eq : splitChild? row30327Orientation.signs box30327_2_gram10_right 0 0 0 5 (157610525625455) true = box30327_2_gram18_right := by decide +kernel

private def box30327_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram18_left.bind (run row30327Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30327_2_gram19_run0 : Option (Grid 12) := box30327_2_gram19_run0Rows.map Grid.ofRows
private theorem box30327_2_gram19_run0_eq : (box30327_2_gram18_left.bind (run row30327Orientation.signs 1 0x6052)) = box30327_2_gram19_run0 := by decide +kernel

private theorem box30327_2_gram19_run : box30327_2_gram18_left.bind (run row30327Orientation.signs 1 0x6052) = box30327_2_gram19_run0 :=
  box30327_2_gram19_run0_eq

private def box30327_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram19_run0 0 0 0 8 (157610525625455) false).map Grid.toRows)
private def box30327_2_gram19_left : Option (Grid 12) := box30327_2_gram19_leftRows.map Grid.ofRows
private theorem box30327_2_gram19_left_eq : splitChild? row30327Orientation.signs box30327_2_gram19_run0 0 0 0 8 (157610525625455) false = box30327_2_gram19_left := by decide +kernel

private def box30327_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram19_run0 0 0 0 8 (157610525625455) true).map Grid.toRows)
private def box30327_2_gram19_right : Option (Grid 12) := box30327_2_gram19_rightRows.map Grid.ofRows
private theorem box30327_2_gram19_right_eq : splitChild? row30327Orientation.signs box30327_2_gram19_run0 0 0 0 8 (157610525625455) true = box30327_2_gram19_right := by decide +kernel

private theorem box30327_2_gram20_run : box30327_2_gram19_left.bind (run row30327Orientation.signs 0 0x0) = box30327_2_gram19_left :=
  run_from_zero row30327Orientation.signs 0 box30327_2_gram19_left

private def box30327_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram19_left 0 0 0 5 (133967693008527) false).map Grid.toRows)
private def box30327_2_gram20_left : Option (Grid 12) := box30327_2_gram20_leftRows.map Grid.ofRows
private theorem box30327_2_gram20_left_eq : splitChild? row30327Orientation.signs box30327_2_gram19_left 0 0 0 5 (133967693008527) false = box30327_2_gram20_left := by decide +kernel

private def box30327_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram19_left 0 0 0 5 (133967693008527) true).map Grid.toRows)
private def box30327_2_gram20_right : Option (Grid 12) := box30327_2_gram20_rightRows.map Grid.ofRows
private theorem box30327_2_gram20_right_eq : splitChild? row30327Orientation.signs box30327_2_gram19_left 0 0 0 5 (133967693008527) true = box30327_2_gram20_right := by decide +kernel

private def box30327_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram20_left.bind (run row30327Orientation.signs 4 0x8052825082102150))).map Grid.toRows)
private def box30327_2_gram21_run0 : Option (Grid 12) := box30327_2_gram21_run0Rows.map Grid.ofRows
private theorem box30327_2_gram21_run0_eq : (box30327_2_gram20_left.bind (run row30327Orientation.signs 4 0x8052825082102150)) = box30327_2_gram21_run0 := by decide +kernel

private theorem box30327_2_gram21_run : box30327_2_gram20_left.bind (run row30327Orientation.signs 4 0x8052825082102150) = box30327_2_gram21_run0 :=
  box30327_2_gram21_run0_eq

def box30327_2_gram21 : Tree 12 := .close 4 0x8052825082102150
private theorem box30327_2_gram21_checked : box30327_2_gram21.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram21_run (by decide +kernel)

private def box30327_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram20_right.bind (run row30327Orientation.signs 4 0x5082825082102150))).map Grid.toRows)
private def box30327_2_gram22_run0 : Option (Grid 12) := box30327_2_gram22_run0Rows.map Grid.ofRows
private theorem box30327_2_gram22_run0_eq : (box30327_2_gram20_right.bind (run row30327Orientation.signs 4 0x5082825082102150)) = box30327_2_gram22_run0 := by decide +kernel

private theorem box30327_2_gram22_run : box30327_2_gram20_right.bind (run row30327Orientation.signs 4 0x5082825082102150) = box30327_2_gram22_run0 :=
  box30327_2_gram22_run0_eq

def box30327_2_gram22 : Tree 12 := .close 4 0x5082825082102150
private theorem box30327_2_gram22_checked : box30327_2_gram22.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box30327_2_gram22_run (by decide +kernel)

def box30327_2_gram20 : Tree 12 := .split 0 0x0 0 5 (133967693008527) box30327_2_gram21 box30327_2_gram22
private theorem box30327_2_gram20_checked : box30327_2_gram20.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box30327_2_gram20_run box30327_2_gram20_left_eq box30327_2_gram20_right_eq box30327_2_gram21_checked box30327_2_gram22_checked

private def box30327_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram19_right.bind (run row30327Orientation.signs 2 0x54a18130))).map Grid.toRows)
private def box30327_2_gram23_run0 : Option (Grid 12) := box30327_2_gram23_run0Rows.map Grid.ofRows
private theorem box30327_2_gram23_run0_eq : (box30327_2_gram19_right.bind (run row30327Orientation.signs 2 0x54a18130)) = box30327_2_gram23_run0 := by decide +kernel

private theorem box30327_2_gram23_run : box30327_2_gram19_right.bind (run row30327Orientation.signs 2 0x54a18130) = box30327_2_gram23_run0 :=
  box30327_2_gram23_run0_eq

private def box30327_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram23_run0 0 0 0 8 (181253358242383) false).map Grid.toRows)
private def box30327_2_gram23_left : Option (Grid 12) := box30327_2_gram23_leftRows.map Grid.ofRows
private theorem box30327_2_gram23_left_eq : splitChild? row30327Orientation.signs box30327_2_gram23_run0 0 0 0 8 (181253358242383) false = box30327_2_gram23_left := by decide +kernel

private def box30327_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram23_run0 0 0 0 8 (181253358242383) true).map Grid.toRows)
private def box30327_2_gram23_right : Option (Grid 12) := box30327_2_gram23_rightRows.map Grid.ofRows
private theorem box30327_2_gram23_right_eq : splitChild? row30327Orientation.signs box30327_2_gram23_run0 0 0 0 8 (181253358242383) true = box30327_2_gram23_right := by decide +kernel

private def box30327_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram23_left.bind (run row30327Orientation.signs 3 0x438040833180))).map Grid.toRows)
private def box30327_2_gram24_run0 : Option (Grid 12) := box30327_2_gram24_run0Rows.map Grid.ofRows
private theorem box30327_2_gram24_run0_eq : (box30327_2_gram23_left.bind (run row30327Orientation.signs 3 0x438040833180)) = box30327_2_gram24_run0 := by decide +kernel

private theorem box30327_2_gram24_run : box30327_2_gram23_left.bind (run row30327Orientation.signs 3 0x438040833180) = box30327_2_gram24_run0 :=
  box30327_2_gram24_run0_eq

private def box30327_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram24_run0 0 0 0 5 (133967693008527) false).map Grid.toRows)
private def box30327_2_gram24_left : Option (Grid 12) := box30327_2_gram24_leftRows.map Grid.ofRows
private theorem box30327_2_gram24_left_eq : splitChild? row30327Orientation.signs box30327_2_gram24_run0 0 0 0 5 (133967693008527) false = box30327_2_gram24_left := by decide +kernel

private def box30327_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram24_run0 0 0 0 5 (133967693008527) true).map Grid.toRows)
private def box30327_2_gram24_right : Option (Grid 12) := box30327_2_gram24_rightRows.map Grid.ofRows
private theorem box30327_2_gram24_right_eq : splitChild? row30327Orientation.signs box30327_2_gram24_run0 0 0 0 5 (133967693008527) true = box30327_2_gram24_right := by decide +kernel

private def box30327_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram24_left.bind (run row30327Orientation.signs 3 0x805353805310))).map Grid.toRows)
private def box30327_2_gram25_run0 : Option (Grid 12) := box30327_2_gram25_run0Rows.map Grid.ofRows
private theorem box30327_2_gram25_run0_eq : (box30327_2_gram24_left.bind (run row30327Orientation.signs 3 0x805353805310)) = box30327_2_gram25_run0 := by decide +kernel

private theorem box30327_2_gram25_run : box30327_2_gram24_left.bind (run row30327Orientation.signs 3 0x805353805310) = box30327_2_gram25_run0 :=
  box30327_2_gram25_run0_eq

def box30327_2_gram25 : Tree 12 := .close 3 0x805353805310
private theorem box30327_2_gram25_checked : box30327_2_gram25.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram25_run (by decide +kernel)

private def box30327_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram24_right.bind (run row30327Orientation.signs 32 0x6497749674a5769475b374b364a2543176a03120421074a9a4b8b3a8b485a3854385a2853285a05470b3a083b453b0534052a94254315380825031508230532042a6a3b5438532a431b064a04380534054105310421042a640a6b085a08564a26052425140512150))).map Grid.toRows)
private def box30327_2_gram26_run0 : Option (Grid 12) := box30327_2_gram26_run0Rows.map Grid.ofRows
private theorem box30327_2_gram26_run0_eq : (box30327_2_gram24_right.bind (run row30327Orientation.signs 32 0x6497749674a5769475b374b364a2543176a03120421074a9a4b8b3a8b485a3854385a2853285a05470b3a083b453b0534052a94254315380825031508230532042a6a3b5438532a431b064a04380534054105310421042a640a6b085a08564a26052425140512150)) = box30327_2_gram26_run0 := by decide +kernel

private def box30327_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram26_run0.bind (run row30327Orientation.signs 20 0x6497749674a5769475b374b364a2543176a03120421074a9a4b8b3a8b485a3854385a2853285a054))).map Grid.toRows)
private def box30327_2_gram26_run32 : Option (Grid 12) := box30327_2_gram26_run32Rows.map Grid.ofRows
private theorem box30327_2_gram26_run32_eq : (box30327_2_gram26_run0.bind (run row30327Orientation.signs 20 0x6497749674a5769475b374b364a2543176a03120421074a9a4b8b3a8b485a3854385a2853285a054)) = box30327_2_gram26_run32 := by decide +kernel

private theorem box30327_2_gram26_run : box30327_2_gram24_right.bind (run row30327Orientation.signs 52 0x6497749674a5769475b374b364a2543176a03120421074a9a4b8b3a8b485a3854385a2853285a05470b3a083b453b0534052a94254315380825031508230532042a6a3b5438532a431b064a04380534054105310421042a640a6b085a08564a26052425140512150) = box30327_2_gram26_run32 :=
  run_from_eq row30327Orientation.signs 32 20 0x6497749674a5769475b374b364a2543176a03120421074a9a4b8b3a8b485a3854385a2853285a05470b3a083b453b0534052a94254315380825031508230532042a6a3b5438532a431b064a04380534054105310421042a640a6b085a08564a26052425140512150 box30327_2_gram26_run0_eq (box30327_2_gram26_run32_eq)

def box30327_2_gram26 : Tree 12 := .close 52 0x6497749674a5769475b374b364a2543176a03120421074a9a4b8b3a8b485a3854385a2853285a05470b3a083b453b0534052a94254315380825031508230532042a6a3b5438532a431b064a04380534054105310421042a640a6b085a08564a26052425140512150
private theorem box30327_2_gram26_checked : box30327_2_gram26.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box30327_2_gram26_run (by decide +kernel)

def box30327_2_gram24 : Tree 12 := .split 3 0x438040833180 0 5 (133967693008527) box30327_2_gram25 box30327_2_gram26
private theorem box30327_2_gram24_checked : box30327_2_gram24.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box30327_2_gram24_run box30327_2_gram24_left_eq box30327_2_gram24_right_eq box30327_2_gram25_checked box30327_2_gram26_checked

private def box30327_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram23_right.bind (run row30327Orientation.signs 5 0x43803180a18540858130))).map Grid.toRows)
private def box30327_2_gram27_run0 : Option (Grid 12) := box30327_2_gram27_run0Rows.map Grid.ofRows
private theorem box30327_2_gram27_run0_eq : (box30327_2_gram23_right.bind (run row30327Orientation.signs 5 0x43803180a18540858130)) = box30327_2_gram27_run0 := by decide +kernel

private theorem box30327_2_gram27_run : box30327_2_gram23_right.bind (run row30327Orientation.signs 5 0x43803180a18540858130) = box30327_2_gram27_run0 :=
  box30327_2_gram27_run0_eq

private def box30327_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram27_run0 0 0 0 5 (133967693008527) false).map Grid.toRows)
private def box30327_2_gram27_left : Option (Grid 12) := box30327_2_gram27_leftRows.map Grid.ofRows
private theorem box30327_2_gram27_left_eq : splitChild? row30327Orientation.signs box30327_2_gram27_run0 0 0 0 5 (133967693008527) false = box30327_2_gram27_left := by decide +kernel

private def box30327_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram27_run0 0 0 0 5 (133967693008527) true).map Grid.toRows)
private def box30327_2_gram27_right : Option (Grid 12) := box30327_2_gram27_rightRows.map Grid.ofRows
private theorem box30327_2_gram27_right_eq : splitChild? row30327Orientation.signs box30327_2_gram27_run0 0 0 0 5 (133967693008527) true = box30327_2_gram27_right := by decide +kernel

private def box30327_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram27_left.bind (run row30327Orientation.signs 32 0xa6424210a4b8649742a6a2b574a5b485a485b28540857694825475b374b3b453405364a25431b23176a0213053203120421074a9a4b8b3a853a842a6b485a3854385a05470b3a083b453b053405364a2a942a3b1543153803250532031204210321042a6b0853251315021505310))).map Grid.toRows)
private def box30327_2_gram28_run0 : Option (Grid 12) := box30327_2_gram28_run0Rows.map Grid.ofRows
private theorem box30327_2_gram28_run0_eq : (box30327_2_gram27_left.bind (run row30327Orientation.signs 32 0xa6424210a4b8649742a6a2b574a5b485a485b28540857694825475b374b3b453405364a25431b23176a0213053203120421074a9a4b8b3a853a842a6b485a3854385a05470b3a083b453b053405364a2a942a3b1543153803250532031204210321042a6b0853251315021505310)) = box30327_2_gram28_run0 := by decide +kernel

private def box30327_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram28_run0.bind (run row30327Orientation.signs 23 0xa6424210a4b8649742a6a2b574a5b485a485b28540857694825475b374b3b453405364a25431b23176a021305320))).map Grid.toRows)
private def box30327_2_gram28_run32 : Option (Grid 12) := box30327_2_gram28_run32Rows.map Grid.ofRows
private theorem box30327_2_gram28_run32_eq : (box30327_2_gram28_run0.bind (run row30327Orientation.signs 23 0xa6424210a4b8649742a6a2b574a5b485a485b28540857694825475b374b3b453405364a25431b23176a021305320)) = box30327_2_gram28_run32 := by decide +kernel

private theorem box30327_2_gram28_run : box30327_2_gram27_left.bind (run row30327Orientation.signs 55 0xa6424210a4b8649742a6a2b574a5b485a485b28540857694825475b374b3b453405364a25431b23176a0213053203120421074a9a4b8b3a853a842a6b485a3854385a05470b3a083b453b053405364a2a942a3b1543153803250532031204210321042a6b0853251315021505310) = box30327_2_gram28_run32 :=
  run_from_eq row30327Orientation.signs 32 23 0xa6424210a4b8649742a6a2b574a5b485a485b28540857694825475b374b3b453405364a25431b23176a0213053203120421074a9a4b8b3a853a842a6b485a3854385a05470b3a083b453b053405364a2a942a3b1543153803250532031204210321042a6b0853251315021505310 box30327_2_gram28_run0_eq (box30327_2_gram28_run32_eq)

def box30327_2_gram28 : Tree 12 := .close 55 0xa6424210a4b8649742a6a2b574a5b485a485b28540857694825475b374b3b453405364a25431b23176a0213053203120421074a9a4b8b3a853a842a6b485a3854385a05470b3a083b453b053405364a2a942a3b1543153803250532031204210321042a6b0853251315021505310
private theorem box30327_2_gram28_checked : box30327_2_gram28.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram28_run (by decide +kernel)

private def box30327_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram27_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a04210a4b87496b4857694a05470b3b04364a24052543176a074a0438053203120421074a9a4b8b485438532a470b34052b4315431438031505340421042a6b085a08540856052405121505310))).map Grid.toRows)
private def box30327_2_gram29_run0 : Option (Grid 12) := box30327_2_gram29_run0Rows.map Grid.ofRows
private theorem box30327_2_gram29_run0_eq : (box30327_2_gram27_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a04210a4b87496b4857694a05470b3b04364a24052543176a074a0438053203120421074a9a4b8b485438532a470b34052b4315431438031505340421042a6b085a08540856052405121505310)) = box30327_2_gram29_run0 := by decide +kernel

private def box30327_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram29_run0.bind (run row30327Orientation.signs 12 0x64977496769464a276a074a04210a4b87496b4857694a054))).map Grid.toRows)
private def box30327_2_gram29_run32 : Option (Grid 12) := box30327_2_gram29_run32Rows.map Grid.ofRows
private theorem box30327_2_gram29_run32_eq : (box30327_2_gram29_run0.bind (run row30327Orientation.signs 12 0x64977496769464a276a074a04210a4b87496b4857694a054)) = box30327_2_gram29_run32 := by decide +kernel

private theorem box30327_2_gram29_run : box30327_2_gram27_right.bind (run row30327Orientation.signs 44 0x64977496769464a276a074a04210a4b87496b4857694a05470b3b04364a24052543176a074a0438053203120421074a9a4b8b485438532a470b34052b4315431438031505340421042a6b085a08540856052405121505310) = box30327_2_gram29_run32 :=
  run_from_eq row30327Orientation.signs 32 12 0x64977496769464a276a074a04210a4b87496b4857694a05470b3b04364a24052543176a074a0438053203120421074a9a4b8b485438532a470b34052b4315431438031505340421042a6b085a08540856052405121505310 box30327_2_gram29_run0_eq (box30327_2_gram29_run32_eq)

def box30327_2_gram29 : Tree 12 := .close 44 0x64977496769464a276a074a04210a4b87496b4857694a05470b3b04364a24052543176a074a0438053203120421074a9a4b8b485438532a470b34052b4315431438031505340421042a6b085a08540856052405121505310
private theorem box30327_2_gram29_checked : box30327_2_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box30327_2_gram29_run (by decide +kernel)

def box30327_2_gram27 : Tree 12 := .split 5 0x43803180a18540858130 0 5 (133967693008527) box30327_2_gram28 box30327_2_gram29
private theorem box30327_2_gram27_checked : box30327_2_gram27.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box30327_2_gram27_run box30327_2_gram27_left_eq box30327_2_gram27_right_eq box30327_2_gram28_checked box30327_2_gram29_checked

def box30327_2_gram23 : Tree 12 := .split 2 0x54a18130 0 8 (181253358242383) box30327_2_gram24 box30327_2_gram27
private theorem box30327_2_gram23_checked : box30327_2_gram23.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box30327_2_gram23_run box30327_2_gram23_left_eq box30327_2_gram23_right_eq box30327_2_gram24_checked box30327_2_gram27_checked

def box30327_2_gram19 : Tree 12 := .split 1 0x6052 0 8 (157610525625455) box30327_2_gram20 box30327_2_gram23
private theorem box30327_2_gram19_checked : box30327_2_gram19.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box30327_2_gram19_run box30327_2_gram19_left_eq box30327_2_gram19_right_eq box30327_2_gram20_checked box30327_2_gram23_checked

private def box30327_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram18_right.bind (run row30327Orientation.signs 7 0x4051541040a6a085a05260522150))).map Grid.toRows)
private def box30327_2_gram30_run0 : Option (Grid 12) := box30327_2_gram30_run0Rows.map Grid.ofRows
private theorem box30327_2_gram30_run0_eq : (box30327_2_gram18_right.bind (run row30327Orientation.signs 7 0x4051541040a6a085a05260522150)) = box30327_2_gram30_run0 := by decide +kernel

private theorem box30327_2_gram30_run : box30327_2_gram18_right.bind (run row30327Orientation.signs 7 0x4051541040a6a085a05260522150) = box30327_2_gram30_run0 :=
  box30327_2_gram30_run0_eq

private def box30327_2_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram30_run0 0 0 0 8 (157610525625455) false).map Grid.toRows)
private def box30327_2_gram30_left : Option (Grid 12) := box30327_2_gram30_leftRows.map Grid.ofRows
private theorem box30327_2_gram30_left_eq : splitChild? row30327Orientation.signs box30327_2_gram30_run0 0 0 0 8 (157610525625455) false = box30327_2_gram30_left := by decide +kernel

private def box30327_2_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram30_run0 0 0 0 8 (157610525625455) true).map Grid.toRows)
private def box30327_2_gram30_right : Option (Grid 12) := box30327_2_gram30_rightRows.map Grid.ofRows
private theorem box30327_2_gram30_right_eq : splitChild? row30327Orientation.signs box30327_2_gram30_run0 0 0 0 8 (157610525625455) true = box30327_2_gram30_right := by decide +kernel

private def box30327_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram30_left.bind (run row30327Orientation.signs 21 0x40a24051541042104051541042a664a240a240515410421040a24051541042a664a2405154104210a085))).map Grid.toRows)
private def box30327_2_gram31_run0 : Option (Grid 12) := box30327_2_gram31_run0Rows.map Grid.ofRows
private theorem box30327_2_gram31_run0_eq : (box30327_2_gram30_left.bind (run row30327Orientation.signs 21 0x40a24051541042104051541042a664a240a240515410421040a24051541042a664a2405154104210a085)) = box30327_2_gram31_run0 := by decide +kernel

private theorem box30327_2_gram31_run : box30327_2_gram30_left.bind (run row30327Orientation.signs 21 0x40a24051541042104051541042a664a240a240515410421040a24051541042a664a2405154104210a085) = box30327_2_gram31_run0 :=
  box30327_2_gram31_run0_eq

private def box30327_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram31_run0 0 0 0 5 (181253358242383) false).map Grid.toRows)
private def box30327_2_gram31_left : Option (Grid 12) := box30327_2_gram31_leftRows.map Grid.ofRows
private theorem box30327_2_gram31_left_eq : splitChild? row30327Orientation.signs box30327_2_gram31_run0 0 0 0 5 (181253358242383) false = box30327_2_gram31_left := by decide +kernel

private def box30327_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_2_gram31_run0 0 0 0 5 (181253358242383) true).map Grid.toRows)
private def box30327_2_gram31_right : Option (Grid 12) := box30327_2_gram31_rightRows.map Grid.ofRows
private theorem box30327_2_gram31_right_eq : splitChild? row30327Orientation.signs box30327_2_gram31_run0 0 0 0 5 (181253358242383) true = box30327_2_gram31_right := by decide +kernel

private def box30327_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram31_left.bind (run row30327Orientation.signs 16 0x5420541042a664a24052504240515410421042a664a240524051425021505410))).map Grid.toRows)
private def box30327_2_gram32_run0 : Option (Grid 12) := box30327_2_gram32_run0Rows.map Grid.ofRows
private theorem box30327_2_gram32_run0_eq : (box30327_2_gram31_left.bind (run row30327Orientation.signs 16 0x5420541042a664a24052504240515410421042a664a240524051425021505410)) = box30327_2_gram32_run0 := by decide +kernel

private theorem box30327_2_gram32_run : box30327_2_gram31_left.bind (run row30327Orientation.signs 16 0x5420541042a664a24052504240515410421042a664a240524051425021505410) = box30327_2_gram32_run0 :=
  box30327_2_gram32_run0_eq

def box30327_2_gram32 : Tree 12 := .close 16 0x5420541042a664a24052504240515410421042a664a240524051425021505410
private theorem box30327_2_gram32_checked : box30327_2_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box30327_2_gram32_run (by decide +kernel)

private def box30327_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram31_right.bind (run row30327Orientation.signs 7 0x5041542040524251405121505410))).map Grid.toRows)
private def box30327_2_gram33_run0 : Option (Grid 12) := box30327_2_gram33_run0Rows.map Grid.ofRows
private theorem box30327_2_gram33_run0_eq : (box30327_2_gram31_right.bind (run row30327Orientation.signs 7 0x5041542040524251405121505410)) = box30327_2_gram33_run0 := by decide +kernel

private theorem box30327_2_gram33_run : box30327_2_gram31_right.bind (run row30327Orientation.signs 7 0x5041542040524251405121505410) = box30327_2_gram33_run0 :=
  box30327_2_gram33_run0_eq

def box30327_2_gram33 : Tree 12 := .close 7 0x5041542040524251405121505410
private theorem box30327_2_gram33_checked : box30327_2_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box30327_2_gram33_run (by decide +kernel)

def box30327_2_gram31 : Tree 12 := .split 21 0x40a24051541042104051541042a664a240a240515410421040a24051541042a664a2405154104210a085 0 5 (181253358242383) box30327_2_gram32 box30327_2_gram33
private theorem box30327_2_gram31_checked : box30327_2_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram30_left = true :=
  Tree.checkToFrom_split_eq box30327_2_gram31_run box30327_2_gram31_left_eq box30327_2_gram31_right_eq box30327_2_gram32_checked box30327_2_gram33_checked

private def box30327_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_2_gram30_right.bind (run row30327Orientation.signs 26 0x504240515420541042a664a240524051504142a054104052405142a0541042a640a6a08464a260a2405142a0541042104085a084))).map Grid.toRows)
private def box30327_2_gram34_run0 : Option (Grid 12) := box30327_2_gram34_run0Rows.map Grid.ofRows
private theorem box30327_2_gram34_run0_eq : (box30327_2_gram30_right.bind (run row30327Orientation.signs 26 0x504240515420541042a664a240524051504142a054104052405142a0541042a640a6a08464a260a2405142a0541042104085a084)) = box30327_2_gram34_run0 := by decide +kernel

private theorem box30327_2_gram34_run : box30327_2_gram30_right.bind (run row30327Orientation.signs 26 0x504240515420541042a664a240524051504142a054104052405142a0541042a640a6a08464a260a2405142a0541042104085a084) = box30327_2_gram34_run0 :=
  box30327_2_gram34_run0_eq

def box30327_2_gram34 : Tree 12 := .close 26 0x504240515420541042a664a240524051504142a054104052405142a0541042a640a6a08464a260a2405142a0541042104085a084
private theorem box30327_2_gram34_checked : box30327_2_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram30_right = true :=
  Tree.checkToFrom_close_eq box30327_2_gram34_run (by decide +kernel)

def box30327_2_gram30 : Tree 12 := .split 7 0x4051541040a6a085a05260522150 0 8 (157610525625455) box30327_2_gram31 box30327_2_gram34
private theorem box30327_2_gram30_checked : box30327_2_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box30327_2_gram30_run box30327_2_gram30_left_eq box30327_2_gram30_right_eq box30327_2_gram31_checked box30327_2_gram34_checked

def box30327_2_gram18 : Tree 12 := .split 0 0x0 0 5 (157610525625455) box30327_2_gram19 box30327_2_gram30
private theorem box30327_2_gram18_checked : box30327_2_gram18.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box30327_2_gram18_run box30327_2_gram18_left_eq box30327_2_gram18_right_eq box30327_2_gram19_checked box30327_2_gram30_checked

def box30327_2_gram10 : Tree 12 := .split 1 0x4051 0 8 (110324860391599) box30327_2_gram11 box30327_2_gram18
private theorem box30327_2_gram10_checked : box30327_2_gram10.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30327_2_gram10_run box30327_2_gram10_left_eq box30327_2_gram10_right_eq box30327_2_gram11_checked box30327_2_gram18_checked

def box30327_2_gram0 : Tree 12 := .split 6 0x4285218553b881b582a565a2 0 5 (110324860391599) box30327_2_gram1 box30327_2_gram10
private theorem box30327_2_gram0_checked : box30327_2_gram0.checkToFrom row30327Orientation.signs (fun _ => false) box30327_2_start = true :=
  Tree.checkToFrom_split_eq box30327_2_gram0_run box30327_2_gram0_left_eq box30327_2_gram0_right_eq box30327_2_gram1_checked box30327_2_gram10_checked

def box30327_2 : CoherenceTree 12 := .box box30327_2_gram0

theorem box30327_2_checked : box30327_2.withAngles row30327Pattern row30327Orientation.signs row30327Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30327Pattern) (s := row30327Orientation.signs) (cuts := row30327Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30327_2_gram0)
    box30327_2_start_eq box30327_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
