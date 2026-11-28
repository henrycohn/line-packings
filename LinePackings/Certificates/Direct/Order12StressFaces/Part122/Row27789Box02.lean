module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27789_2_start : Option (Grid 12) := box27789_2_startRows.map Grid.ofRows
private theorem box27789_2_start_eq : (some (angleStart row27789Pattern row27789Cuts (204526754952379, 204896190859312))) = box27789_2_start := by decide +kernel

private def box27789_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_start.bind (run row27789Orientation.signs 4 0x61b8a3956184a093))).map Grid.toRows)
private def box27789_2_gram0_run0 : Option (Grid 12) := box27789_2_gram0_run0Rows.map Grid.ofRows
private theorem box27789_2_gram0_run0_eq : (box27789_2_start.bind (run row27789Orientation.signs 4 0x61b8a3956184a093)) = box27789_2_gram0_run0 := by decide +kernel

private theorem box27789_2_gram0_run : box27789_2_start.bind (run row27789Orientation.signs 4 0x61b8a3956184a093) = box27789_2_gram0_run0 :=
  box27789_2_gram0_run0_eq

private def box27789_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram0_run0 0 0 1 10 (125560671960009) false).map Grid.toRows)
private def box27789_2_gram0_left : Option (Grid 12) := box27789_2_gram0_leftRows.map Grid.ofRows
private theorem box27789_2_gram0_left_eq : splitChild? row27789Orientation.signs box27789_2_gram0_run0 0 0 1 10 (125560671960009) false = box27789_2_gram0_left := by decide +kernel

private def box27789_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram0_run0 0 0 1 10 (125560671960009) true).map Grid.toRows)
private def box27789_2_gram0_right : Option (Grid 12) := box27789_2_gram0_rightRows.map Grid.ofRows
private theorem box27789_2_gram0_right_eq : splitChild? row27789Orientation.signs box27789_2_gram0_run0 0 0 1 10 (125560671960009) true = box27789_2_gram0_right := by decide +kernel

private def box27789_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram0_left.bind (run row27789Orientation.signs 1 0x91a5))).map Grid.toRows)
private def box27789_2_gram1_run0 : Option (Grid 12) := box27789_2_gram1_run0Rows.map Grid.ofRows
private theorem box27789_2_gram1_run0_eq : (box27789_2_gram0_left.bind (run row27789Orientation.signs 1 0x91a5)) = box27789_2_gram1_run0 := by decide +kernel

private theorem box27789_2_gram1_run : box27789_2_gram0_left.bind (run row27789Orientation.signs 1 0x91a5) = box27789_2_gram1_run0 :=
  box27789_2_gram1_run0_eq

private def box27789_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram1_run0 0 0 3 10 (-60113872190571) false).map Grid.toRows)
private def box27789_2_gram1_left : Option (Grid 12) := box27789_2_gram1_leftRows.map Grid.ofRows
private theorem box27789_2_gram1_left_eq : splitChild? row27789Orientation.signs box27789_2_gram1_run0 0 0 3 10 (-60113872190571) false = box27789_2_gram1_left := by decide +kernel

private def box27789_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram1_run0 0 0 3 10 (-60113872190571) true).map Grid.toRows)
private def box27789_2_gram1_right : Option (Grid 12) := box27789_2_gram1_rightRows.map Grid.ofRows
private theorem box27789_2_gram1_right_eq : splitChild? row27789Orientation.signs box27789_2_gram1_run0 0 0 3 10 (-60113872190571) true = box27789_2_gram1_right := by decide +kernel

private def box27789_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram1_left.bind (run row27789Orientation.signs 13 0x60726194765364a973a5739591a4709465a3a68397a1a693a093))).map Grid.toRows)
private def box27789_2_gram2_run0 : Option (Grid 12) := box27789_2_gram2_run0Rows.map Grid.ofRows
private theorem box27789_2_gram2_run0_eq : (box27789_2_gram1_left.bind (run row27789Orientation.signs 13 0x60726194765364a973a5739591a4709465a3a68397a1a693a093)) = box27789_2_gram2_run0 := by decide +kernel

private theorem box27789_2_gram2_run : box27789_2_gram1_left.bind (run row27789Orientation.signs 13 0x60726194765364a973a5739591a4709465a3a68397a1a693a093) = box27789_2_gram2_run0 :=
  box27789_2_gram2_run0_eq

private def box27789_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram2_run0 0 0 1 10 (85892912510358) false).map Grid.toRows)
private def box27789_2_gram2_left : Option (Grid 12) := box27789_2_gram2_leftRows.map Grid.ofRows
private theorem box27789_2_gram2_left_eq : splitChild? row27789Orientation.signs box27789_2_gram2_run0 0 0 1 10 (85892912510358) false = box27789_2_gram2_left := by decide +kernel

private def box27789_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram2_run0 0 0 1 10 (85892912510358) true).map Grid.toRows)
private def box27789_2_gram2_right : Option (Grid 12) := box27789_2_gram2_rightRows.map Grid.ofRows
private theorem box27789_2_gram2_right_eq : splitChild? row27789Orientation.signs box27789_2_gram2_run0 0 0 1 10 (85892912510358) true = box27789_2_gram2_right := by decide +kernel

private def box27789_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram2_left.bind (run row27789Orientation.signs 10 0x70627681603161a96187a17591a4709497a187a1))).map Grid.toRows)
private def box27789_2_gram3_run0 : Option (Grid 12) := box27789_2_gram3_run0Rows.map Grid.ofRows
private theorem box27789_2_gram3_run0_eq : (box27789_2_gram2_left.bind (run row27789Orientation.signs 10 0x70627681603161a96187a17591a4709497a187a1)) = box27789_2_gram3_run0 := by decide +kernel

private theorem box27789_2_gram3_run : box27789_2_gram2_left.bind (run row27789Orientation.signs 10 0x70627681603161a96187a17591a4709497a187a1) = box27789_2_gram3_run0 :=
  box27789_2_gram3_run0_eq

def box27789_2_gram3 : Tree 12 := .close 10 0x70627681603161a96187a17591a4709497a187a1
private theorem box27789_2_gram3_checked : box27789_2_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27789_2_gram3_run (by decide +kernel)

private def box27789_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram2_right.bind (run row27789Orientation.signs 14 0x70627681603161808063607271a46194709491a361a380a397a1a031))).map Grid.toRows)
private def box27789_2_gram4_run0 : Option (Grid 12) := box27789_2_gram4_run0Rows.map Grid.ofRows
private theorem box27789_2_gram4_run0_eq : (box27789_2_gram2_right.bind (run row27789Orientation.signs 14 0x70627681603161808063607271a46194709491a361a380a397a1a031)) = box27789_2_gram4_run0 := by decide +kernel

private theorem box27789_2_gram4_run : box27789_2_gram2_right.bind (run row27789Orientation.signs 14 0x70627681603161808063607271a46194709491a361a380a397a1a031) = box27789_2_gram4_run0 :=
  box27789_2_gram4_run0_eq

def box27789_2_gram4 : Tree 12 := .close 14 0x70627681603161808063607271a46194709491a361a380a397a1a031
private theorem box27789_2_gram4_checked : box27789_2_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27789_2_gram4_run (by decide +kernel)

def box27789_2_gram2 : Tree 12 := .split 13 0x60726194765364a973a5739591a4709465a3a68397a1a693a093 1 10 (85892912510358) box27789_2_gram3 box27789_2_gram4
private theorem box27789_2_gram2_checked : box27789_2_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27789_2_gram2_run box27789_2_gram2_left_eq box27789_2_gram2_right_eq box27789_2_gram3_checked box27789_2_gram4_checked

private def box27789_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram1_right.bind (run row27789Orientation.signs 4 0xa072709497a1a693))).map Grid.toRows)
private def box27789_2_gram5_run0 : Option (Grid 12) := box27789_2_gram5_run0Rows.map Grid.ofRows
private theorem box27789_2_gram5_run0_eq : (box27789_2_gram1_right.bind (run row27789Orientation.signs 4 0xa072709497a1a693)) = box27789_2_gram5_run0 := by decide +kernel

private theorem box27789_2_gram5_run : box27789_2_gram1_right.bind (run row27789Orientation.signs 4 0xa072709497a1a693) = box27789_2_gram5_run0 :=
  box27789_2_gram5_run0_eq

private def box27789_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram5_run0 0 0 1 10 (85892912510358) false).map Grid.toRows)
private def box27789_2_gram5_left : Option (Grid 12) := box27789_2_gram5_leftRows.map Grid.ofRows
private theorem box27789_2_gram5_left_eq : splitChild? row27789Orientation.signs box27789_2_gram5_run0 0 0 1 10 (85892912510358) false = box27789_2_gram5_left := by decide +kernel

private def box27789_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram5_run0 0 0 1 10 (85892912510358) true).map Grid.toRows)
private def box27789_2_gram5_right : Option (Grid 12) := box27789_2_gram5_rightRows.map Grid.ofRows
private theorem box27789_2_gram5_right_eq : splitChild? row27789Orientation.signs box27789_2_gram5_run0 0 0 1 10 (85892912510358) true = box27789_2_gram5_right := by decide +kernel

private def box27789_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram5_left.bind (run row27789Orientation.signs 21 0x60536072703273a1509176815371954190317031732061a973a891a471a4a194709491a397a187a154a1))).map Grid.toRows)
private def box27789_2_gram6_run0 : Option (Grid 12) := box27789_2_gram6_run0Rows.map Grid.ofRows
private theorem box27789_2_gram6_run0_eq : (box27789_2_gram5_left.bind (run row27789Orientation.signs 21 0x60536072703273a1509176815371954190317031732061a973a891a471a4a194709491a397a187a154a1)) = box27789_2_gram6_run0 := by decide +kernel

private theorem box27789_2_gram6_run : box27789_2_gram5_left.bind (run row27789Orientation.signs 21 0x60536072703273a1509176815371954190317031732061a973a891a471a4a194709491a397a187a154a1) = box27789_2_gram6_run0 :=
  box27789_2_gram6_run0_eq

def box27789_2_gram6 : Tree 12 := .close 21 0x60536072703273a1509176815371954190317031732061a973a891a471a4a194709491a397a187a154a1
private theorem box27789_2_gram6_checked : box27789_2_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box27789_2_gram6_run (by decide +kernel)

private def box27789_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram5_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091))).map Grid.toRows)
private def box27789_2_gram7_run0 : Option (Grid 12) := box27789_2_gram7_run0Rows.map Grid.ofRows
private theorem box27789_2_gram7_run0_eq : (box27789_2_gram5_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091)) = box27789_2_gram7_run0 := by decide +kernel

private theorem box27789_2_gram7_run : box27789_2_gram5_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091) = box27789_2_gram7_run0 :=
  box27789_2_gram7_run0_eq

private def box27789_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram7_run0 0 0 3 10 (-37933701057229) false).map Grid.toRows)
private def box27789_2_gram7_left : Option (Grid 12) := box27789_2_gram7_leftRows.map Grid.ofRows
private theorem box27789_2_gram7_left_eq : splitChild? row27789Orientation.signs box27789_2_gram7_run0 0 0 3 10 (-37933701057229) false = box27789_2_gram7_left := by decide +kernel

private def box27789_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram7_run0 0 0 3 10 (-37933701057229) true).map Grid.toRows)
private def box27789_2_gram7_right : Option (Grid 12) := box27789_2_gram7_rightRows.map Grid.ofRows
private theorem box27789_2_gram7_right_eq : splitChild? row27789Orientation.signs box27789_2_gram7_run0 0 0 3 10 (-37933701057229) true = box27789_2_gram7_right := by decide +kernel

private def box27789_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031))).map Grid.toRows)
private def box27789_2_gram8_run0 : Option (Grid 12) := box27789_2_gram8_run0Rows.map Grid.ofRows
private theorem box27789_2_gram8_run0_eq : (box27789_2_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031)) = box27789_2_gram8_run0 := by decide +kernel

private theorem box27789_2_gram8_run : box27789_2_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031) = box27789_2_gram8_run0 :=
  box27789_2_gram8_run0_eq

private def box27789_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram8_run0 0 0 1 10 (105726792235183) false).map Grid.toRows)
private def box27789_2_gram8_left : Option (Grid 12) := box27789_2_gram8_leftRows.map Grid.ofRows
private theorem box27789_2_gram8_left_eq : splitChild? row27789Orientation.signs box27789_2_gram8_run0 0 0 1 10 (105726792235183) false = box27789_2_gram8_left := by decide +kernel

private def box27789_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram8_run0 0 0 1 10 (105726792235183) true).map Grid.toRows)
private def box27789_2_gram8_right : Option (Grid 12) := box27789_2_gram8_rightRows.map Grid.ofRows
private theorem box27789_2_gram8_right_eq : splitChild? row27789Orientation.signs box27789_2_gram8_run0 0 0 1 10 (105726792235183) true = box27789_2_gram8_right := by decide +kernel

private def box27789_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram8_left.bind (run row27789Orientation.signs 5 0x70627681709497a187a1))).map Grid.toRows)
private def box27789_2_gram9_run0 : Option (Grid 12) := box27789_2_gram9_run0Rows.map Grid.ofRows
private theorem box27789_2_gram9_run0_eq : (box27789_2_gram8_left.bind (run row27789Orientation.signs 5 0x70627681709497a187a1)) = box27789_2_gram9_run0 := by decide +kernel

private theorem box27789_2_gram9_run : box27789_2_gram8_left.bind (run row27789Orientation.signs 5 0x70627681709497a187a1) = box27789_2_gram9_run0 :=
  box27789_2_gram9_run0_eq

def box27789_2_gram9 : Tree 12 := .close 5 0x70627681709497a187a1
private theorem box27789_2_gram9_checked : box27789_2_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box27789_2_gram9_run (by decide +kernel)

private def box27789_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram8_right.bind (run row27789Orientation.signs 13 0x8074806360727062768170515041403150a971a487a154a143a1))).map Grid.toRows)
private def box27789_2_gram10_run0 : Option (Grid 12) := box27789_2_gram10_run0Rows.map Grid.ofRows
private theorem box27789_2_gram10_run0_eq : (box27789_2_gram8_right.bind (run row27789Orientation.signs 13 0x8074806360727062768170515041403150a971a487a154a143a1)) = box27789_2_gram10_run0 := by decide +kernel

private theorem box27789_2_gram10_run : box27789_2_gram8_right.bind (run row27789Orientation.signs 13 0x8074806360727062768170515041403150a971a487a154a143a1) = box27789_2_gram10_run0 :=
  box27789_2_gram10_run0_eq

def box27789_2_gram10 : Tree 12 := .close 13 0x8074806360727062768170515041403150a971a487a154a143a1
private theorem box27789_2_gram10_checked : box27789_2_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box27789_2_gram10_run (by decide +kernel)

def box27789_2_gram8 : Tree 12 := .split 3 0x608380a3a031 1 10 (105726792235183) box27789_2_gram9 box27789_2_gram10
private theorem box27789_2_gram8_checked : box27789_2_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box27789_2_gram8_run box27789_2_gram8_left_eq box27789_2_gram8_right_eq box27789_2_gram9_checked box27789_2_gram10_checked

private def box27789_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram7_right.bind (run row27789Orientation.signs 12 0x7062765373a173947094608397a143a143a591a380a3a031))).map Grid.toRows)
private def box27789_2_gram11_run0 : Option (Grid 12) := box27789_2_gram11_run0Rows.map Grid.ofRows
private theorem box27789_2_gram11_run0_eq : (box27789_2_gram7_right.bind (run row27789Orientation.signs 12 0x7062765373a173947094608397a143a143a591a380a3a031)) = box27789_2_gram11_run0 := by decide +kernel

private theorem box27789_2_gram11_run : box27789_2_gram7_right.bind (run row27789Orientation.signs 12 0x7062765373a173947094608397a143a143a591a380a3a031) = box27789_2_gram11_run0 :=
  box27789_2_gram11_run0_eq

def box27789_2_gram11 : Tree 12 := .close 12 0x7062765373a173947094608397a143a143a591a380a3a031
private theorem box27789_2_gram11_checked : box27789_2_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box27789_2_gram11_run (by decide +kernel)

def box27789_2_gram7 : Tree 12 := .split 4 0x439571a454a1a091 3 10 (-37933701057229) box27789_2_gram8 box27789_2_gram11
private theorem box27789_2_gram7_checked : box27789_2_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27789_2_gram7_run box27789_2_gram7_left_eq box27789_2_gram7_right_eq box27789_2_gram8_checked box27789_2_gram11_checked

def box27789_2_gram5 : Tree 12 := .split 4 0xa072709497a1a693 1 10 (85892912510358) box27789_2_gram6 box27789_2_gram7
private theorem box27789_2_gram5_checked : box27789_2_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_2_gram5_run box27789_2_gram5_left_eq box27789_2_gram5_right_eq box27789_2_gram6_checked box27789_2_gram7_checked

def box27789_2_gram1 : Tree 12 := .split 1 0x91a5 3 10 (-60113872190571) box27789_2_gram2 box27789_2_gram5
private theorem box27789_2_gram1_checked : box27789_2_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_2_gram1_run box27789_2_gram1_left_eq box27789_2_gram1_right_eq box27789_2_gram2_checked box27789_2_gram5_checked

private def box27789_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81))).map Grid.toRows)
private def box27789_2_gram12_run0 : Option (Grid 12) := box27789_2_gram12_run0Rows.map Grid.ofRows
private theorem box27789_2_gram12_run0_eq : (box27789_2_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81)) = box27789_2_gram12_run0 := by decide +kernel

private theorem box27789_2_gram12_run : box27789_2_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81) = box27789_2_gram12_run0 :=
  box27789_2_gram12_run0_eq

private def box27789_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram12_run0 0 0 3 10 (-60113872190571) false).map Grid.toRows)
private def box27789_2_gram12_left : Option (Grid 12) := box27789_2_gram12_leftRows.map Grid.ofRows
private theorem box27789_2_gram12_left_eq : splitChild? row27789Orientation.signs box27789_2_gram12_run0 0 0 3 10 (-60113872190571) false = box27789_2_gram12_left := by decide +kernel

private def box27789_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram12_run0 0 0 3 10 (-60113872190571) true).map Grid.toRows)
private def box27789_2_gram12_right : Option (Grid 12) := box27789_2_gram12_rightRows.map Grid.ofRows
private theorem box27789_2_gram12_right_eq : splitChild? row27789Orientation.signs box27789_2_gram12_run0 0 0 3 10 (-60113872190571) true = box27789_2_gram12_right := by decide +kernel

private def box27789_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram12_left.bind (run row27789Orientation.signs 32 0xa07470627681a08161946094816380636072768164816130609461848163607276816481618070a461848163806360727681a03171a470a4618464b361a380a3a683a153a03163b9b3a953a943b8b3a891a3a693a193a093a953))).map Grid.toRows)
private def box27789_2_gram13_run0 : Option (Grid 12) := box27789_2_gram13_run0Rows.map Grid.ofRows
private theorem box27789_2_gram13_run0_eq : (box27789_2_gram12_left.bind (run row27789Orientation.signs 32 0xa07470627681a08161946094816380636072768164816130609461848163607276816481618070a461848163806360727681a03171a470a4618464b361a380a3a683a153a03163b9b3a953a943b8b3a891a3a693a193a093a953)) = box27789_2_gram13_run0 := by decide +kernel

private def box27789_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram13_run0.bind (run row27789Orientation.signs 13 0xa07470627681a081619460948163806360727681648161306094))).map Grid.toRows)
private def box27789_2_gram13_run32 : Option (Grid 12) := box27789_2_gram13_run32Rows.map Grid.ofRows
private theorem box27789_2_gram13_run32_eq : (box27789_2_gram13_run0.bind (run row27789Orientation.signs 13 0xa07470627681a081619460948163806360727681648161306094)) = box27789_2_gram13_run32 := by decide +kernel

private theorem box27789_2_gram13_run : box27789_2_gram12_left.bind (run row27789Orientation.signs 45 0xa07470627681a08161946094816380636072768164816130609461848163607276816481618070a461848163806360727681a03171a470a4618464b361a380a3a683a153a03163b9b3a953a943b8b3a891a3a693a193a093a953) = box27789_2_gram13_run32 :=
  run_from_eq row27789Orientation.signs 32 13 0xa07470627681a08161946094816380636072768164816130609461848163607276816481618070a461848163806360727681a03171a470a4618464b361a380a3a683a153a03163b9b3a953a943b8b3a891a3a693a193a093a953 box27789_2_gram13_run0_eq (box27789_2_gram13_run32_eq)

def box27789_2_gram13 : Tree 12 := .close 45 0xa07470627681a08161946094816380636072768164816130609461848163607276816481618070a461848163806360727681a03171a470a4618464b361a380a3a683a153a03163b9b3a953a943b8b3a891a3a693a193a093a953
private theorem box27789_2_gram13_checked : box27789_2_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27789_2_gram13_run (by decide +kernel)

private theorem box27789_2_gram14_run : box27789_2_gram12_right.bind (run row27789Orientation.signs 0 0x0) = box27789_2_gram12_right :=
  run_from_zero row27789Orientation.signs 0 box27789_2_gram12_right

private def box27789_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram12_right 0 0 1 10 (165228431409660) false).map Grid.toRows)
private def box27789_2_gram14_left : Option (Grid 12) := box27789_2_gram14_leftRows.map Grid.ofRows
private theorem box27789_2_gram14_left_eq : splitChild? row27789Orientation.signs box27789_2_gram12_right 0 0 1 10 (165228431409660) false = box27789_2_gram14_left := by decide +kernel

private def box27789_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram12_right 0 0 1 10 (165228431409660) true).map Grid.toRows)
private def box27789_2_gram14_right : Option (Grid 12) := box27789_2_gram14_rightRows.map Grid.ofRows
private theorem box27789_2_gram14_right_eq : splitChild? row27789Orientation.signs box27789_2_gram12_right 0 0 1 10 (165228431409660) true = box27789_2_gram14_right := by decide +kernel

private def box27789_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram14_left.bind (run row27789Orientation.signs 7 0x5471a0515041b1a591a571a454a1))).map Grid.toRows)
private def box27789_2_gram15_run0 : Option (Grid 12) := box27789_2_gram15_run0Rows.map Grid.ofRows
private theorem box27789_2_gram15_run0_eq : (box27789_2_gram14_left.bind (run row27789Orientation.signs 7 0x5471a0515041b1a591a571a454a1)) = box27789_2_gram15_run0 := by decide +kernel

private theorem box27789_2_gram15_run : box27789_2_gram14_left.bind (run row27789Orientation.signs 7 0x5471a0515041b1a591a571a454a1) = box27789_2_gram15_run0 :=
  box27789_2_gram15_run0_eq

private def box27789_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram15_run0 0 0 3 10 (-37933701057229) false).map Grid.toRows)
private def box27789_2_gram15_left : Option (Grid 12) := box27789_2_gram15_leftRows.map Grid.ofRows
private theorem box27789_2_gram15_left_eq : splitChild? row27789Orientation.signs box27789_2_gram15_run0 0 0 3 10 (-37933701057229) false = box27789_2_gram15_left := by decide +kernel

private def box27789_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram15_run0 0 0 3 10 (-37933701057229) true).map Grid.toRows)
private def box27789_2_gram15_right : Option (Grid 12) := box27789_2_gram15_rightRows.map Grid.ofRows
private theorem box27789_2_gram15_right_eq : splitChild? row27789Orientation.signs box27789_2_gram15_run0 0 0 3 10 (-37933701057229) true = box27789_2_gram15_right := by decide +kernel

private def box27789_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram15_left.bind (run row27789Orientation.signs 2 0xa693a093))).map Grid.toRows)
private def box27789_2_gram16_run0 : Option (Grid 12) := box27789_2_gram16_run0Rows.map Grid.ofRows
private theorem box27789_2_gram16_run0_eq : (box27789_2_gram15_left.bind (run row27789Orientation.signs 2 0xa693a093)) = box27789_2_gram16_run0 := by decide +kernel

private theorem box27789_2_gram16_run : box27789_2_gram15_left.bind (run row27789Orientation.signs 2 0xa693a093) = box27789_2_gram16_run0 :=
  box27789_2_gram16_run0_eq

private def box27789_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram16_run0 0 0 1 10 (145394551684834) false).map Grid.toRows)
private def box27789_2_gram16_left : Option (Grid 12) := box27789_2_gram16_leftRows.map Grid.ofRows
private theorem box27789_2_gram16_left_eq : splitChild? row27789Orientation.signs box27789_2_gram16_run0 0 0 1 10 (145394551684834) false = box27789_2_gram16_left := by decide +kernel

private def box27789_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram16_run0 0 0 1 10 (145394551684834) true).map Grid.toRows)
private def box27789_2_gram16_right : Option (Grid 12) := box27789_2_gram16_rightRows.map Grid.ofRows
private theorem box27789_2_gram16_right_eq : splitChild? row27789Orientation.signs box27789_2_gram16_run0 0 0 1 10 (145394551684834) true = box27789_2_gram16_right := by decide +kernel

private def box27789_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram16_left.bind (run row27789Orientation.signs 9 0x739575a45471a0519741504191a571a454a1))).map Grid.toRows)
private def box27789_2_gram17_run0 : Option (Grid 12) := box27789_2_gram17_run0Rows.map Grid.ofRows
private theorem box27789_2_gram17_run0_eq : (box27789_2_gram16_left.bind (run row27789Orientation.signs 9 0x739575a45471a0519741504191a571a454a1)) = box27789_2_gram17_run0 := by decide +kernel

private theorem box27789_2_gram17_run : box27789_2_gram16_left.bind (run row27789Orientation.signs 9 0x739575a45471a0519741504191a571a454a1) = box27789_2_gram17_run0 :=
  box27789_2_gram17_run0_eq

private def box27789_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram17_run0 0 0 3 10 (-49023786623900) false).map Grid.toRows)
private def box27789_2_gram17_left : Option (Grid 12) := box27789_2_gram17_leftRows.map Grid.ofRows
private theorem box27789_2_gram17_left_eq : splitChild? row27789Orientation.signs box27789_2_gram17_run0 0 0 3 10 (-49023786623900) false = box27789_2_gram17_left := by decide +kernel

private def box27789_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram17_run0 0 0 3 10 (-49023786623900) true).map Grid.toRows)
private def box27789_2_gram17_right : Option (Grid 12) := box27789_2_gram17_rightRows.map Grid.ofRows
private theorem box27789_2_gram17_right_eq : splitChild? row27789Orientation.signs box27789_2_gram17_run0 0 0 3 10 (-49023786623900) true = box27789_2_gram17_right := by decide +kernel

private def box27789_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram17_left.bind (run row27789Orientation.signs 20 0xa641a690649064806180a6308063a07260727681705161b987a391a380a350a3504373a143a1a031))).map Grid.toRows)
private def box27789_2_gram18_run0 : Option (Grid 12) := box27789_2_gram18_run0Rows.map Grid.ofRows
private theorem box27789_2_gram18_run0_eq : (box27789_2_gram17_left.bind (run row27789Orientation.signs 20 0xa641a690649064806180a6308063a07260727681705161b987a391a380a350a3504373a143a1a031)) = box27789_2_gram18_run0 := by decide +kernel

private theorem box27789_2_gram18_run : box27789_2_gram17_left.bind (run row27789Orientation.signs 20 0xa641a690649064806180a6308063a07260727681705161b987a391a380a350a3504373a143a1a031) = box27789_2_gram18_run0 :=
  box27789_2_gram18_run0_eq

def box27789_2_gram18 : Tree 12 := .close 20 0xa641a690649064806180a6308063a07260727681705161b987a391a380a350a3504373a143a1a031
private theorem box27789_2_gram18_checked : box27789_2_gram18.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box27789_2_gram18_run (by decide +kernel)

private def box27789_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram17_right.bind (run row27789Orientation.signs 22 0x63717341618076206120608380636072706243a17681705161b950a943a591a380a360a350a3a68353a1a031))).map Grid.toRows)
private def box27789_2_gram19_run0 : Option (Grid 12) := box27789_2_gram19_run0Rows.map Grid.ofRows
private theorem box27789_2_gram19_run0_eq : (box27789_2_gram17_right.bind (run row27789Orientation.signs 22 0x63717341618076206120608380636072706243a17681705161b950a943a591a380a360a350a3a68353a1a031)) = box27789_2_gram19_run0 := by decide +kernel

private theorem box27789_2_gram19_run : box27789_2_gram17_right.bind (run row27789Orientation.signs 22 0x63717341618076206120608380636072706243a17681705161b950a943a591a380a360a350a3a68353a1a031) = box27789_2_gram19_run0 :=
  box27789_2_gram19_run0_eq

def box27789_2_gram19 : Tree 12 := .close 22 0x63717341618076206120608380636072706243a17681705161b950a943a591a380a360a350a3a68353a1a031
private theorem box27789_2_gram19_checked : box27789_2_gram19.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box27789_2_gram19_run (by decide +kernel)

def box27789_2_gram17 : Tree 12 := .split 9 0x739575a45471a0519741504191a571a454a1 3 10 (-49023786623900) box27789_2_gram18 box27789_2_gram19
private theorem box27789_2_gram17_checked : box27789_2_gram17.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box27789_2_gram17_run box27789_2_gram17_left_eq box27789_2_gram17_right_eq box27789_2_gram18_checked box27789_2_gram19_checked

private def box27789_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram16_right.bind (run row27789Orientation.signs 23 0x431040964086608464b38063607243b176814351705161b9b3a950a9b3a8b1a575a471a491a354a1ba81ba51a031))).map Grid.toRows)
private def box27789_2_gram20_run0 : Option (Grid 12) := box27789_2_gram20_run0Rows.map Grid.ofRows
private theorem box27789_2_gram20_run0_eq : (box27789_2_gram16_right.bind (run row27789Orientation.signs 23 0x431040964086608464b38063607243b176814351705161b9b3a950a9b3a8b1a575a471a491a354a1ba81ba51a031)) = box27789_2_gram20_run0 := by decide +kernel

private theorem box27789_2_gram20_run : box27789_2_gram16_right.bind (run row27789Orientation.signs 23 0x431040964086608464b38063607243b176814351705161b9b3a950a9b3a8b1a575a471a491a354a1ba81ba51a031) = box27789_2_gram20_run0 :=
  box27789_2_gram20_run0_eq

def box27789_2_gram20 : Tree 12 := .close 23 0x431040964086608464b38063607243b176814351705161b9b3a950a9b3a8b1a575a471a491a354a1ba81ba51a031
private theorem box27789_2_gram20_checked : box27789_2_gram20.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27789_2_gram20_run (by decide +kernel)

def box27789_2_gram16 : Tree 12 := .split 2 0xa693a093 1 10 (145394551684834) box27789_2_gram17 box27789_2_gram20
private theorem box27789_2_gram16_checked : box27789_2_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box27789_2_gram16_run box27789_2_gram16_left_eq box27789_2_gram16_right_eq box27789_2_gram17_checked box27789_2_gram20_checked

private def box27789_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram15_right.bind (run row27789Orientation.signs 1 0x43a5))).map Grid.toRows)
private def box27789_2_gram21_run0 : Option (Grid 12) := box27789_2_gram21_run0Rows.map Grid.ofRows
private theorem box27789_2_gram21_run0_eq : (box27789_2_gram15_right.bind (run row27789Orientation.signs 1 0x43a5)) = box27789_2_gram21_run0 := by decide +kernel

private theorem box27789_2_gram21_run : box27789_2_gram15_right.bind (run row27789Orientation.signs 1 0x43a5) = box27789_2_gram21_run0 :=
  box27789_2_gram21_run0_eq

private def box27789_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram21_run0 0 0 1 10 (145394551684834) false).map Grid.toRows)
private def box27789_2_gram21_left : Option (Grid 12) := box27789_2_gram21_leftRows.map Grid.ofRows
private theorem box27789_2_gram21_left_eq : splitChild? row27789Orientation.signs box27789_2_gram21_run0 0 0 1 10 (145394551684834) false = box27789_2_gram21_left := by decide +kernel

private def box27789_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_2_gram21_run0 0 0 1 10 (145394551684834) true).map Grid.toRows)
private def box27789_2_gram21_right : Option (Grid 12) := box27789_2_gram21_rightRows.map Grid.ofRows
private theorem box27789_2_gram21_right_eq : splitChild? row27789Orientation.signs box27789_2_gram21_run0 0 0 1 10 (145394551684834) true = box27789_2_gram21_right := by decide +kernel

private def box27789_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram21_left.bind (run row27789Orientation.signs 9 0x706270316083765373a1734180a343a1a031))).map Grid.toRows)
private def box27789_2_gram22_run0 : Option (Grid 12) := box27789_2_gram22_run0Rows.map Grid.ofRows
private theorem box27789_2_gram22_run0_eq : (box27789_2_gram21_left.bind (run row27789Orientation.signs 9 0x706270316083765373a1734180a343a1a031)) = box27789_2_gram22_run0 := by decide +kernel

private theorem box27789_2_gram22_run : box27789_2_gram21_left.bind (run row27789Orientation.signs 9 0x706270316083765373a1734180a343a1a031) = box27789_2_gram22_run0 :=
  box27789_2_gram22_run0_eq

def box27789_2_gram22 : Tree 12 := .close 9 0x706270316083765373a1734180a343a1a031
private theorem box27789_2_gram22_checked : box27789_2_gram22.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box27789_2_gram22_run (by decide +kernel)

private def box27789_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram21_right.bind (run row27789Orientation.signs 32 0x60b880b6b096b08490a380a360a3a693b0838063a072607276b1b7a1ba51b7517051ba41a6b9b1a575a450a3a0725471ba517051ba41504161b9b1a591a575a471a454a1ba81ba51a031))).map Grid.toRows)
private def box27789_2_gram23_run0 : Option (Grid 12) := box27789_2_gram23_run0Rows.map Grid.ofRows
private theorem box27789_2_gram23_run0_eq : (box27789_2_gram21_right.bind (run row27789Orientation.signs 32 0x60b880b6b096b08490a380a360a3a693b0838063a072607276b1b7a1ba51b7517051ba41a6b9b1a575a450a3a0725471ba517051ba41504161b9b1a591a575a471a454a1ba81ba51a031)) = box27789_2_gram23_run0 := by decide +kernel

private def box27789_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram23_run0.bind (run row27789Orientation.signs 5 0x60b880b6b096b08490a3))).map Grid.toRows)
private def box27789_2_gram23_run32 : Option (Grid 12) := box27789_2_gram23_run32Rows.map Grid.ofRows
private theorem box27789_2_gram23_run32_eq : (box27789_2_gram23_run0.bind (run row27789Orientation.signs 5 0x60b880b6b096b08490a3)) = box27789_2_gram23_run32 := by decide +kernel

private theorem box27789_2_gram23_run : box27789_2_gram21_right.bind (run row27789Orientation.signs 37 0x60b880b6b096b08490a380a360a3a693b0838063a072607276b1b7a1ba51b7517051ba41a6b9b1a575a450a3a0725471ba517051ba41504161b9b1a591a575a471a454a1ba81ba51a031) = box27789_2_gram23_run32 :=
  run_from_eq row27789Orientation.signs 32 5 0x60b880b6b096b08490a380a360a3a693b0838063a072607276b1b7a1ba51b7517051ba41a6b9b1a575a450a3a0725471ba517051ba41504161b9b1a591a575a471a454a1ba81ba51a031 box27789_2_gram23_run0_eq (box27789_2_gram23_run32_eq)

def box27789_2_gram23 : Tree 12 := .close 37 0x60b880b6b096b08490a380a360a3a693b0838063a072607276b1b7a1ba51b7517051ba41a6b9b1a575a450a3a0725471ba517051ba41504161b9b1a591a575a471a454a1ba81ba51a031
private theorem box27789_2_gram23_checked : box27789_2_gram23.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box27789_2_gram23_run (by decide +kernel)

def box27789_2_gram21 : Tree 12 := .split 1 0x43a5 1 10 (145394551684834) box27789_2_gram22 box27789_2_gram23
private theorem box27789_2_gram21_checked : box27789_2_gram21.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box27789_2_gram21_run box27789_2_gram21_left_eq box27789_2_gram21_right_eq box27789_2_gram22_checked box27789_2_gram23_checked

def box27789_2_gram15 : Tree 12 := .split 7 0x5471a0515041b1a591a571a454a1 3 10 (-37933701057229) box27789_2_gram16 box27789_2_gram21
private theorem box27789_2_gram15_checked : box27789_2_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box27789_2_gram15_run box27789_2_gram15_left_eq box27789_2_gram15_right_eq box27789_2_gram16_checked box27789_2_gram21_checked

private def box27789_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_2_gram14_right.bind (run row27789Orientation.signs 28 0x4310408643958063607276b154a143517051b74161b950a9a1b8b7a8b1a571a4ba51a051a03150a9a1b5b1a591a387a154a1ba81ba51a031))).map Grid.toRows)
private def box27789_2_gram24_run0 : Option (Grid 12) := box27789_2_gram24_run0Rows.map Grid.ofRows
private theorem box27789_2_gram24_run0_eq : (box27789_2_gram14_right.bind (run row27789Orientation.signs 28 0x4310408643958063607276b154a143517051b74161b950a9a1b8b7a8b1a571a4ba51a051a03150a9a1b5b1a591a387a154a1ba81ba51a031)) = box27789_2_gram24_run0 := by decide +kernel

private theorem box27789_2_gram24_run : box27789_2_gram14_right.bind (run row27789Orientation.signs 28 0x4310408643958063607276b154a143517051b74161b950a9a1b8b7a8b1a571a4ba51a051a03150a9a1b5b1a591a387a154a1ba81ba51a031) = box27789_2_gram24_run0 :=
  box27789_2_gram24_run0_eq

def box27789_2_gram24 : Tree 12 := .close 28 0x4310408643958063607276b154a143517051b74161b950a9a1b8b7a8b1a571a4ba51a051a03150a9a1b5b1a591a387a154a1ba81ba51a031
private theorem box27789_2_gram24_checked : box27789_2_gram24.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27789_2_gram24_run (by decide +kernel)

def box27789_2_gram14 : Tree 12 := .split 0 0x0 1 10 (165228431409660) box27789_2_gram15 box27789_2_gram24
private theorem box27789_2_gram14_checked : box27789_2_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27789_2_gram14_run box27789_2_gram14_left_eq box27789_2_gram14_right_eq box27789_2_gram15_checked box27789_2_gram24_checked

def box27789_2_gram12 : Tree 12 := .split 2 0xb1a5ba81 3 10 (-60113872190571) box27789_2_gram13 box27789_2_gram14
private theorem box27789_2_gram12_checked : box27789_2_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_2_gram12_run box27789_2_gram12_left_eq box27789_2_gram12_right_eq box27789_2_gram13_checked box27789_2_gram14_checked

def box27789_2_gram0 : Tree 12 := .split 4 0x61b8a3956184a093 1 10 (125560671960009) box27789_2_gram1 box27789_2_gram12
private theorem box27789_2_gram0_checked : box27789_2_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_2_start = true :=
  Tree.checkToFrom_split_eq box27789_2_gram0_run box27789_2_gram0_left_eq box27789_2_gram0_right_eq box27789_2_gram1_checked box27789_2_gram12_checked

def box27789_2 : CoherenceTree 12 := .box box27789_2_gram0

theorem box27789_2_checked : box27789_2.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27789_2_gram0)
    box27789_2_start_eq box27789_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
