module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27789_3_start : Option (Grid 12) := box27789_3_startRows.map Grid.ofRows
private theorem box27789_3_start_eq : (some (angleStart row27789Pattern row27789Cuts (204896190859312, 205265626766245))) = box27789_3_start := by decide +kernel

private def box27789_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_start.bind (run row27789Orientation.signs 6 0x61b8a395a175b1846184b041))).map Grid.toRows)
private def box27789_3_gram0_run0 : Option (Grid 12) := box27789_3_gram0_run0Rows.map Grid.ofRows
private theorem box27789_3_gram0_run0_eq : (box27789_3_start.bind (run row27789Orientation.signs 6 0x61b8a395a175b1846184b041)) = box27789_3_gram0_run0 := by decide +kernel

private theorem box27789_3_gram0_run : box27789_3_start.bind (run row27789Orientation.signs 6 0x61b8a395a175b1846184b041) = box27789_3_gram0_run0 :=
  box27789_3_gram0_run0_eq

private def box27789_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram0_run0 0 0 1 10 (126192800193955) false).map Grid.toRows)
private def box27789_3_gram0_left : Option (Grid 12) := box27789_3_gram0_leftRows.map Grid.ofRows
private theorem box27789_3_gram0_left_eq : splitChild? row27789Orientation.signs box27789_3_gram0_run0 0 0 1 10 (126192800193955) false = box27789_3_gram0_left := by decide +kernel

private def box27789_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram0_run0 0 0 1 10 (126192800193955) true).map Grid.toRows)
private def box27789_3_gram0_right : Option (Grid 12) := box27789_3_gram0_rightRows.map Grid.ofRows
private theorem box27789_3_gram0_right_eq : splitChild? row27789Orientation.signs box27789_3_gram0_run0 0 0 1 10 (126192800193955) true = box27789_3_gram0_right := by decide +kernel

private def box27789_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram0_left.bind (run row27789Orientation.signs 1 0x91a5))).map Grid.toRows)
private def box27789_3_gram1_run0 : Option (Grid 12) := box27789_3_gram1_run0Rows.map Grid.ofRows
private theorem box27789_3_gram1_run0_eq : (box27789_3_gram0_left.bind (run row27789Orientation.signs 1 0x91a5)) = box27789_3_gram1_run0 := by decide +kernel

private theorem box27789_3_gram1_run : box27789_3_gram0_left.bind (run row27789Orientation.signs 1 0x91a5) = box27789_3_gram1_run0 :=
  box27789_3_gram1_run0_eq

private def box27789_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram1_run0 0 0 3 10 (-59085059708303) false).map Grid.toRows)
private def box27789_3_gram1_left : Option (Grid 12) := box27789_3_gram1_leftRows.map Grid.ofRows
private theorem box27789_3_gram1_left_eq : splitChild? row27789Orientation.signs box27789_3_gram1_run0 0 0 3 10 (-59085059708303) false = box27789_3_gram1_left := by decide +kernel

private def box27789_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram1_run0 0 0 3 10 (-59085059708303) true).map Grid.toRows)
private def box27789_3_gram1_right : Option (Grid 12) := box27789_3_gram1_rightRows.map Grid.ofRows
private theorem box27789_3_gram1_right_eq : splitChild? row27789Orientation.signs box27789_3_gram1_run0 0 0 3 10 (-59085059708303) true = box27789_3_gram1_right := by decide +kernel

private def box27789_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram1_left.bind (run row27789Orientation.signs 15 0x607291a4709460947653a09164a973a5739565a3a683a95397a1a693a093))).map Grid.toRows)
private def box27789_3_gram2_run0 : Option (Grid 12) := box27789_3_gram2_run0Rows.map Grid.ofRows
private theorem box27789_3_gram2_run0_eq : (box27789_3_gram1_left.bind (run row27789Orientation.signs 15 0x607291a4709460947653a09164a973a5739565a3a683a95397a1a693a093)) = box27789_3_gram2_run0 := by decide +kernel

private theorem box27789_3_gram2_run : box27789_3_gram1_left.bind (run row27789Orientation.signs 15 0x607291a4709460947653a09164a973a5739565a3a683a95397a1a693a093) = box27789_3_gram2_run0 :=
  box27789_3_gram2_run0_eq

private def box27789_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram2_run0 0 0 1 10 (86656386907810) false).map Grid.toRows)
private def box27789_3_gram2_left : Option (Grid 12) := box27789_3_gram2_leftRows.map Grid.ofRows
private theorem box27789_3_gram2_left_eq : splitChild? row27789Orientation.signs box27789_3_gram2_run0 0 0 1 10 (86656386907810) false = box27789_3_gram2_left := by decide +kernel

private def box27789_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram2_run0 0 0 1 10 (86656386907810) true).map Grid.toRows)
private def box27789_3_gram2_right : Option (Grid 12) := box27789_3_gram2_rightRows.map Grid.ofRows
private theorem box27789_3_gram2_right_eq : splitChild? row27789Orientation.signs box27789_3_gram2_run0 0 0 1 10 (86656386907810) true = box27789_3_gram2_right := by decide +kernel

private def box27789_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram2_left.bind (run row27789Orientation.signs 8 0x7062768161a991a471a4709497a187a1))).map Grid.toRows)
private def box27789_3_gram3_run0 : Option (Grid 12) := box27789_3_gram3_run0Rows.map Grid.ofRows
private theorem box27789_3_gram3_run0_eq : (box27789_3_gram2_left.bind (run row27789Orientation.signs 8 0x7062768161a991a471a4709497a187a1)) = box27789_3_gram3_run0 := by decide +kernel

private theorem box27789_3_gram3_run : box27789_3_gram2_left.bind (run row27789Orientation.signs 8 0x7062768161a991a471a4709497a187a1) = box27789_3_gram3_run0 :=
  box27789_3_gram3_run0_eq

def box27789_3_gram3 : Tree 12 := .close 8 0x7062768161a991a471a4709497a187a1
private theorem box27789_3_gram3_checked : box27789_3_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box27789_3_gram3_run (by decide +kernel)

private def box27789_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram2_right.bind (run row27789Orientation.signs 17 0x706276816031618087a38063607273a1739571a46194709491a361a380a397a1a031))).map Grid.toRows)
private def box27789_3_gram4_run0 : Option (Grid 12) := box27789_3_gram4_run0Rows.map Grid.ofRows
private theorem box27789_3_gram4_run0_eq : (box27789_3_gram2_right.bind (run row27789Orientation.signs 17 0x706276816031618087a38063607273a1739571a46194709491a361a380a397a1a031)) = box27789_3_gram4_run0 := by decide +kernel

private theorem box27789_3_gram4_run : box27789_3_gram2_right.bind (run row27789Orientation.signs 17 0x706276816031618087a38063607273a1739571a46194709491a361a380a397a1a031) = box27789_3_gram4_run0 :=
  box27789_3_gram4_run0_eq

def box27789_3_gram4 : Tree 12 := .close 17 0x706276816031618087a38063607273a1739571a46194709491a361a380a397a1a031
private theorem box27789_3_gram4_checked : box27789_3_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box27789_3_gram4_run (by decide +kernel)

def box27789_3_gram2 : Tree 12 := .split 15 0x607291a4709460947653a09164a973a5739565a3a683a95397a1a693a093 1 10 (86656386907810) box27789_3_gram3 box27789_3_gram4
private theorem box27789_3_gram2_checked : box27789_3_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27789_3_gram2_run box27789_3_gram2_left_eq box27789_3_gram2_right_eq box27789_3_gram3_checked box27789_3_gram4_checked

private def box27789_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram1_right.bind (run row27789Orientation.signs 3 0xa072709497a1))).map Grid.toRows)
private def box27789_3_gram5_run0 : Option (Grid 12) := box27789_3_gram5_run0Rows.map Grid.ofRows
private theorem box27789_3_gram5_run0_eq : (box27789_3_gram1_right.bind (run row27789Orientation.signs 3 0xa072709497a1)) = box27789_3_gram5_run0 := by decide +kernel

private theorem box27789_3_gram5_run : box27789_3_gram1_right.bind (run row27789Orientation.signs 3 0xa072709497a1) = box27789_3_gram5_run0 :=
  box27789_3_gram5_run0_eq

private def box27789_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram5_run0 0 0 1 10 (86656386907810) false).map Grid.toRows)
private def box27789_3_gram5_left : Option (Grid 12) := box27789_3_gram5_leftRows.map Grid.ofRows
private theorem box27789_3_gram5_left_eq : splitChild? row27789Orientation.signs box27789_3_gram5_run0 0 0 1 10 (86656386907810) false = box27789_3_gram5_left := by decide +kernel

private def box27789_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram5_run0 0 0 1 10 (86656386907810) true).map Grid.toRows)
private def box27789_3_gram5_right : Option (Grid 12) := box27789_3_gram5_rightRows.map Grid.ofRows
private theorem box27789_3_gram5_right_eq : splitChild? row27789Orientation.signs box27789_3_gram5_run0 0 0 1 10 (86656386907810) true = box27789_3_gram5_right := by decide +kernel

private def box27789_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram5_left.bind (run row27789Orientation.signs 21 0x60536072703273a1509176815371954190317031732061b973a891a471a4a1947094975491a387a154a1))).map Grid.toRows)
private def box27789_3_gram6_run0 : Option (Grid 12) := box27789_3_gram6_run0Rows.map Grid.ofRows
private theorem box27789_3_gram6_run0_eq : (box27789_3_gram5_left.bind (run row27789Orientation.signs 21 0x60536072703273a1509176815371954190317031732061b973a891a471a4a1947094975491a387a154a1)) = box27789_3_gram6_run0 := by decide +kernel

private theorem box27789_3_gram6_run : box27789_3_gram5_left.bind (run row27789Orientation.signs 21 0x60536072703273a1509176815371954190317031732061b973a891a471a4a1947094975491a387a154a1) = box27789_3_gram6_run0 :=
  box27789_3_gram6_run0_eq

def box27789_3_gram6 : Tree 12 := .close 21 0x60536072703273a1509176815371954190317031732061b973a891a471a4a1947094975491a387a154a1
private theorem box27789_3_gram6_checked : box27789_3_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box27789_3_gram6_run (by decide +kernel)

private def box27789_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram5_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091))).map Grid.toRows)
private def box27789_3_gram7_run0 : Option (Grid 12) := box27789_3_gram7_run0Rows.map Grid.ofRows
private theorem box27789_3_gram7_run0_eq : (box27789_3_gram5_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091)) = box27789_3_gram7_run0 := by decide +kernel

private theorem box27789_3_gram7_run : box27789_3_gram5_right.bind (run row27789Orientation.signs 4 0x439571a454a1a091) = box27789_3_gram7_run0 :=
  box27789_3_gram7_run0_eq

private def box27789_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram7_run0 0 0 3 10 (-37956662432473) false).map Grid.toRows)
private def box27789_3_gram7_left : Option (Grid 12) := box27789_3_gram7_leftRows.map Grid.ofRows
private theorem box27789_3_gram7_left_eq : splitChild? row27789Orientation.signs box27789_3_gram7_run0 0 0 3 10 (-37956662432473) false = box27789_3_gram7_left := by decide +kernel

private def box27789_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram7_run0 0 0 3 10 (-37956662432473) true).map Grid.toRows)
private def box27789_3_gram7_right : Option (Grid 12) := box27789_3_gram7_rightRows.map Grid.ofRows
private theorem box27789_3_gram7_right_eq : splitChild? row27789Orientation.signs box27789_3_gram7_run0 0 0 3 10 (-37956662432473) true = box27789_3_gram7_right := by decide +kernel

private def box27789_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031))).map Grid.toRows)
private def box27789_3_gram8_run0 : Option (Grid 12) := box27789_3_gram8_run0Rows.map Grid.ofRows
private theorem box27789_3_gram8_run0_eq : (box27789_3_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031)) = box27789_3_gram8_run0 := by decide +kernel

private theorem box27789_3_gram8_run : box27789_3_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031) = box27789_3_gram8_run0 :=
  box27789_3_gram8_run0_eq

private def box27789_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram8_run0 0 0 1 10 (106424593550882) false).map Grid.toRows)
private def box27789_3_gram8_left : Option (Grid 12) := box27789_3_gram8_leftRows.map Grid.ofRows
private theorem box27789_3_gram8_left_eq : splitChild? row27789Orientation.signs box27789_3_gram8_run0 0 0 1 10 (106424593550882) false = box27789_3_gram8_left := by decide +kernel

private def box27789_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram8_run0 0 0 1 10 (106424593550882) true).map Grid.toRows)
private def box27789_3_gram8_right : Option (Grid 12) := box27789_3_gram8_rightRows.map Grid.ofRows
private theorem box27789_3_gram8_right_eq : splitChild? row27789Orientation.signs box27789_3_gram8_run0 0 0 1 10 (106424593550882) true = box27789_3_gram8_right := by decide +kernel

private def box27789_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram8_left.bind (run row27789Orientation.signs 6 0x7062768171a4709497a187a1))).map Grid.toRows)
private def box27789_3_gram9_run0 : Option (Grid 12) := box27789_3_gram9_run0Rows.map Grid.ofRows
private theorem box27789_3_gram9_run0_eq : (box27789_3_gram8_left.bind (run row27789Orientation.signs 6 0x7062768171a4709497a187a1)) = box27789_3_gram9_run0 := by decide +kernel

private theorem box27789_3_gram9_run : box27789_3_gram8_left.bind (run row27789Orientation.signs 6 0x7062768171a4709497a187a1) = box27789_3_gram9_run0 :=
  box27789_3_gram9_run0_eq

def box27789_3_gram9 : Tree 12 := .close 6 0x7062768171a4709497a187a1
private theorem box27789_3_gram9_checked : box27789_3_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box27789_3_gram9_run (by decide +kernel)

private def box27789_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram8_right.bind (run row27789Orientation.signs 8 0x70627031765373a17341534171a443a1))).map Grid.toRows)
private def box27789_3_gram10_run0 : Option (Grid 12) := box27789_3_gram10_run0Rows.map Grid.ofRows
private theorem box27789_3_gram10_run0_eq : (box27789_3_gram8_right.bind (run row27789Orientation.signs 8 0x70627031765373a17341534171a443a1)) = box27789_3_gram10_run0 := by decide +kernel

private theorem box27789_3_gram10_run : box27789_3_gram8_right.bind (run row27789Orientation.signs 8 0x70627031765373a17341534171a443a1) = box27789_3_gram10_run0 :=
  box27789_3_gram10_run0_eq

def box27789_3_gram10 : Tree 12 := .close 8 0x70627031765373a17341534171a443a1
private theorem box27789_3_gram10_checked : box27789_3_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box27789_3_gram10_run (by decide +kernel)

def box27789_3_gram8 : Tree 12 := .split 3 0x608380a3a031 1 10 (106424593550882) box27789_3_gram9 box27789_3_gram10
private theorem box27789_3_gram8_checked : box27789_3_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram7_left = true :=
  Tree.checkToFrom_split_eq box27789_3_gram8_run box27789_3_gram8_left_eq box27789_3_gram8_right_eq box27789_3_gram9_checked box27789_3_gram10_checked

private def box27789_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram7_right.bind (run row27789Orientation.signs 12 0x7062765373a173947094608397a143a1439191a380a3a031))).map Grid.toRows)
private def box27789_3_gram11_run0 : Option (Grid 12) := box27789_3_gram11_run0Rows.map Grid.ofRows
private theorem box27789_3_gram11_run0_eq : (box27789_3_gram7_right.bind (run row27789Orientation.signs 12 0x7062765373a173947094608397a143a1439191a380a3a031)) = box27789_3_gram11_run0 := by decide +kernel

private theorem box27789_3_gram11_run : box27789_3_gram7_right.bind (run row27789Orientation.signs 12 0x7062765373a173947094608397a143a1439191a380a3a031) = box27789_3_gram11_run0 :=
  box27789_3_gram11_run0_eq

def box27789_3_gram11 : Tree 12 := .close 12 0x7062765373a173947094608397a143a1439191a380a3a031
private theorem box27789_3_gram11_checked : box27789_3_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box27789_3_gram11_run (by decide +kernel)

def box27789_3_gram7 : Tree 12 := .split 4 0x439571a454a1a091 3 10 (-37956662432473) box27789_3_gram8 box27789_3_gram11
private theorem box27789_3_gram7_checked : box27789_3_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box27789_3_gram7_run box27789_3_gram7_left_eq box27789_3_gram7_right_eq box27789_3_gram8_checked box27789_3_gram11_checked

def box27789_3_gram5 : Tree 12 := .split 3 0xa072709497a1 1 10 (86656386907810) box27789_3_gram6 box27789_3_gram7
private theorem box27789_3_gram5_checked : box27789_3_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_3_gram5_run box27789_3_gram5_left_eq box27789_3_gram5_right_eq box27789_3_gram6_checked box27789_3_gram7_checked

def box27789_3_gram1 : Tree 12 := .split 1 0x91a5 3 10 (-59085059708303) box27789_3_gram2 box27789_3_gram5
private theorem box27789_3_gram1_checked : box27789_3_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_3_gram1_run box27789_3_gram1_left_eq box27789_3_gram1_right_eq box27789_3_gram2_checked box27789_3_gram5_checked

private def box27789_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81))).map Grid.toRows)
private def box27789_3_gram12_run0 : Option (Grid 12) := box27789_3_gram12_run0Rows.map Grid.ofRows
private theorem box27789_3_gram12_run0_eq : (box27789_3_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81)) = box27789_3_gram12_run0 := by decide +kernel

private theorem box27789_3_gram12_run : box27789_3_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81) = box27789_3_gram12_run0 :=
  box27789_3_gram12_run0_eq

private def box27789_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram12_run0 0 0 3 10 (-59085059708303) false).map Grid.toRows)
private def box27789_3_gram12_left : Option (Grid 12) := box27789_3_gram12_leftRows.map Grid.ofRows
private theorem box27789_3_gram12_left_eq : splitChild? row27789Orientation.signs box27789_3_gram12_run0 0 0 3 10 (-59085059708303) false = box27789_3_gram12_left := by decide +kernel

private def box27789_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram12_run0 0 0 3 10 (-59085059708303) true).map Grid.toRows)
private def box27789_3_gram12_right : Option (Grid 12) := box27789_3_gram12_rightRows.map Grid.ofRows
private theorem box27789_3_gram12_right_eq : splitChild? row27789Orientation.signs box27789_3_gram12_run0 0 0 3 10 (-59085059708303) true = box27789_3_gram12_right := by decide +kernel

private def box27789_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram12_left.bind (run row27789Orientation.signs 32 0xa0747062768160316130619460946072768164816130619460946072768164816180806360727681a03161808063607276816180806360727681705171a461a3a683a15350b1b031503163b9b3a953a9b1a5618464b3ba93a953a15353a943b8b3a8b08491a380a3a693a093a953a031))).map Grid.toRows)
private def box27789_3_gram13_run0 : Option (Grid 12) := box27789_3_gram13_run0Rows.map Grid.ofRows
private theorem box27789_3_gram13_run0_eq : (box27789_3_gram12_left.bind (run row27789Orientation.signs 32 0xa0747062768160316130619460946072768164816130619460946072768164816180806360727681a03161808063607276816180806360727681705171a461a3a683a15350b1b031503163b9b3a953a9b1a5618464b3ba93a953a15353a943b8b3a8b08491a380a3a693a093a953a031)) = box27789_3_gram13_run0 := by decide +kernel

private def box27789_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram13_run0.bind (run row27789Orientation.signs 24 0xa0747062768160316130619460946072768164816130619460946072768164816180806360727681a031618080636072))).map Grid.toRows)
private def box27789_3_gram13_run32 : Option (Grid 12) := box27789_3_gram13_run32Rows.map Grid.ofRows
private theorem box27789_3_gram13_run32_eq : (box27789_3_gram13_run0.bind (run row27789Orientation.signs 24 0xa0747062768160316130619460946072768164816130619460946072768164816180806360727681a031618080636072)) = box27789_3_gram13_run32 := by decide +kernel

private theorem box27789_3_gram13_run : box27789_3_gram12_left.bind (run row27789Orientation.signs 56 0xa0747062768160316130619460946072768164816130619460946072768164816180806360727681a03161808063607276816180806360727681705171a461a3a683a15350b1b031503163b9b3a953a9b1a5618464b3ba93a953a15353a943b8b3a8b08491a380a3a693a093a953a031) = box27789_3_gram13_run32 :=
  run_from_eq row27789Orientation.signs 32 24 0xa0747062768160316130619460946072768164816130619460946072768164816180806360727681a03161808063607276816180806360727681705171a461a3a683a15350b1b031503163b9b3a953a9b1a5618464b3ba93a953a15353a943b8b3a8b08491a380a3a693a093a953a031 box27789_3_gram13_run0_eq (box27789_3_gram13_run32_eq)

def box27789_3_gram13 : Tree 12 := .close 56 0xa0747062768160316130619460946072768164816130619460946072768164816180806360727681a03161808063607276816180806360727681705171a461a3a683a15350b1b031503163b9b3a953a9b1a5618464b3ba93a953a15353a943b8b3a8b08491a380a3a693a093a953a031
private theorem box27789_3_gram13_checked : box27789_3_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box27789_3_gram13_run (by decide +kernel)

private theorem box27789_3_gram14_run : box27789_3_gram12_right.bind (run row27789Orientation.signs 0 0x0) = box27789_3_gram12_right :=
  run_from_zero row27789Orientation.signs 0 box27789_3_gram12_right

private def box27789_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram12_right 0 0 1 10 (165729213480100) false).map Grid.toRows)
private def box27789_3_gram14_left : Option (Grid 12) := box27789_3_gram14_leftRows.map Grid.ofRows
private theorem box27789_3_gram14_left_eq : splitChild? row27789Orientation.signs box27789_3_gram12_right 0 0 1 10 (165729213480100) false = box27789_3_gram14_left := by decide +kernel

private def box27789_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram12_right 0 0 1 10 (165729213480100) true).map Grid.toRows)
private def box27789_3_gram14_right : Option (Grid 12) := box27789_3_gram14_rightRows.map Grid.ofRows
private theorem box27789_3_gram14_right_eq : splitChild? row27789Orientation.signs box27789_3_gram12_right 0 0 1 10 (165729213480100) true = box27789_3_gram14_right := by decide +kernel

private def box27789_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram14_left.bind (run row27789Orientation.signs 8 0x43955471a0515041b1a591a571a454a1))).map Grid.toRows)
private def box27789_3_gram15_run0 : Option (Grid 12) := box27789_3_gram15_run0Rows.map Grid.ofRows
private theorem box27789_3_gram15_run0_eq : (box27789_3_gram14_left.bind (run row27789Orientation.signs 8 0x43955471a0515041b1a591a571a454a1)) = box27789_3_gram15_run0 := by decide +kernel

private theorem box27789_3_gram15_run : box27789_3_gram14_left.bind (run row27789Orientation.signs 8 0x43955471a0515041b1a591a571a454a1) = box27789_3_gram15_run0 :=
  box27789_3_gram15_run0_eq

private def box27789_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram15_run0 0 0 3 10 (-37956662432473) false).map Grid.toRows)
private def box27789_3_gram15_left : Option (Grid 12) := box27789_3_gram15_leftRows.map Grid.ofRows
private theorem box27789_3_gram15_left_eq : splitChild? row27789Orientation.signs box27789_3_gram15_run0 0 0 3 10 (-37956662432473) false = box27789_3_gram15_left := by decide +kernel

private def box27789_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram15_run0 0 0 3 10 (-37956662432473) true).map Grid.toRows)
private def box27789_3_gram15_right : Option (Grid 12) := box27789_3_gram15_rightRows.map Grid.ofRows
private theorem box27789_3_gram15_right_eq : splitChild? row27789Orientation.signs box27789_3_gram15_run0 0 0 3 10 (-37956662432473) true = box27789_3_gram15_right := by decide +kernel

private def box27789_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram15_left.bind (run row27789Orientation.signs 1 0xa693))).map Grid.toRows)
private def box27789_3_gram16_run0 : Option (Grid 12) := box27789_3_gram16_run0Rows.map Grid.ofRows
private theorem box27789_3_gram16_run0_eq : (box27789_3_gram15_left.bind (run row27789Orientation.signs 1 0xa693)) = box27789_3_gram16_run0 := by decide +kernel

private theorem box27789_3_gram16_run : box27789_3_gram15_left.bind (run row27789Orientation.signs 1 0xa693) = box27789_3_gram16_run0 :=
  box27789_3_gram16_run0_eq

private def box27789_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram16_run0 0 0 1 10 (145961006837027) false).map Grid.toRows)
private def box27789_3_gram16_left : Option (Grid 12) := box27789_3_gram16_leftRows.map Grid.ofRows
private theorem box27789_3_gram16_left_eq : splitChild? row27789Orientation.signs box27789_3_gram16_run0 0 0 1 10 (145961006837027) false = box27789_3_gram16_left := by decide +kernel

private def box27789_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram16_run0 0 0 1 10 (145961006837027) true).map Grid.toRows)
private def box27789_3_gram16_right : Option (Grid 12) := box27789_3_gram16_rightRows.map Grid.ofRows
private theorem box27789_3_gram16_right_eq : splitChild? row27789Orientation.signs box27789_3_gram16_run0 0 0 1 10 (145961006837027) true = box27789_3_gram16_right := by decide +kernel

private def box27789_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram16_left.bind (run row27789Orientation.signs 9 0x739575a45471a0519741504191a571a454a1))).map Grid.toRows)
private def box27789_3_gram17_run0 : Option (Grid 12) := box27789_3_gram17_run0Rows.map Grid.ofRows
private theorem box27789_3_gram17_run0_eq : (box27789_3_gram16_left.bind (run row27789Orientation.signs 9 0x739575a45471a0519741504191a571a454a1)) = box27789_3_gram17_run0 := by decide +kernel

private theorem box27789_3_gram17_run : box27789_3_gram16_left.bind (run row27789Orientation.signs 9 0x739575a45471a0519741504191a571a454a1) = box27789_3_gram17_run0 :=
  box27789_3_gram17_run0_eq

private def box27789_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram17_run0 0 0 3 10 (-48520861070388) false).map Grid.toRows)
private def box27789_3_gram17_left : Option (Grid 12) := box27789_3_gram17_leftRows.map Grid.ofRows
private theorem box27789_3_gram17_left_eq : splitChild? row27789Orientation.signs box27789_3_gram17_run0 0 0 3 10 (-48520861070388) false = box27789_3_gram17_left := by decide +kernel

private def box27789_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram17_run0 0 0 3 10 (-48520861070388) true).map Grid.toRows)
private def box27789_3_gram17_right : Option (Grid 12) := box27789_3_gram17_rightRows.map Grid.ofRows
private theorem box27789_3_gram17_right_eq : splitChild? row27789Orientation.signs box27789_3_gram17_run0 0 0 3 10 (-48520861070388) true = box27789_3_gram17_right := by decide +kernel

private def box27789_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram17_left.bind (run row27789Orientation.signs 23 0xa641a690649064806180a630619464b38063a07260727681705161b9b3a887a391a380a350a3504373a143a1a031))).map Grid.toRows)
private def box27789_3_gram18_run0 : Option (Grid 12) := box27789_3_gram18_run0Rows.map Grid.ofRows
private theorem box27789_3_gram18_run0_eq : (box27789_3_gram17_left.bind (run row27789Orientation.signs 23 0xa641a690649064806180a630619464b38063a07260727681705161b9b3a887a391a380a350a3504373a143a1a031)) = box27789_3_gram18_run0 := by decide +kernel

private theorem box27789_3_gram18_run : box27789_3_gram17_left.bind (run row27789Orientation.signs 23 0xa641a690649064806180a630619464b38063a07260727681705161b9b3a887a391a380a350a3504373a143a1a031) = box27789_3_gram18_run0 :=
  box27789_3_gram18_run0_eq

def box27789_3_gram18 : Tree 12 := .close 23 0xa641a690649064806180a630619464b38063a07260727681705161b9b3a887a391a380a350a3504373a143a1a031
private theorem box27789_3_gram18_checked : box27789_3_gram18.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box27789_3_gram18_run (by decide +kernel)

private def box27789_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram17_right.bind (run row27789Orientation.signs 25 0xa67176416490a680648061807620612090a3a08360838063607270627681705161b950a991a380a360a350a3a68353a1a031))).map Grid.toRows)
private def box27789_3_gram19_run0 : Option (Grid 12) := box27789_3_gram19_run0Rows.map Grid.ofRows
private theorem box27789_3_gram19_run0_eq : (box27789_3_gram17_right.bind (run row27789Orientation.signs 25 0xa67176416490a680648061807620612090a3a08360838063607270627681705161b950a991a380a360a350a3a68353a1a031)) = box27789_3_gram19_run0 := by decide +kernel

private theorem box27789_3_gram19_run : box27789_3_gram17_right.bind (run row27789Orientation.signs 25 0xa67176416490a680648061807620612090a3a08360838063607270627681705161b950a991a380a360a350a3a68353a1a031) = box27789_3_gram19_run0 :=
  box27789_3_gram19_run0_eq

def box27789_3_gram19 : Tree 12 := .close 25 0xa67176416490a680648061807620612090a3a08360838063607270627681705161b950a991a380a360a350a3a68353a1a031
private theorem box27789_3_gram19_checked : box27789_3_gram19.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box27789_3_gram19_run (by decide +kernel)

def box27789_3_gram17 : Tree 12 := .split 9 0x739575a45471a0519741504191a571a454a1 3 10 (-48520861070388) box27789_3_gram18 box27789_3_gram19
private theorem box27789_3_gram17_checked : box27789_3_gram17.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box27789_3_gram17_run box27789_3_gram17_left_eq box27789_3_gram17_right_eq box27789_3_gram18_checked box27789_3_gram19_checked

private def box27789_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram16_right.bind (run row27789Orientation.signs 29 0xa640a630643063b9b3a8a096b3a5a6b3a063a07260727681ba517051ba41a6b961b9b3a9b3a8b1a575a471a491a3504354a143a1ba81ba51a031))).map Grid.toRows)
private def box27789_3_gram20_run0 : Option (Grid 12) := box27789_3_gram20_run0Rows.map Grid.ofRows
private theorem box27789_3_gram20_run0_eq : (box27789_3_gram16_right.bind (run row27789Orientation.signs 29 0xa640a630643063b9b3a8a096b3a5a6b3a063a07260727681ba517051ba41a6b961b9b3a9b3a8b1a575a471a491a3504354a143a1ba81ba51a031)) = box27789_3_gram20_run0 := by decide +kernel

private theorem box27789_3_gram20_run : box27789_3_gram16_right.bind (run row27789Orientation.signs 29 0xa640a630643063b9b3a8a096b3a5a6b3a063a07260727681ba517051ba41a6b961b9b3a9b3a8b1a575a471a491a3504354a143a1ba81ba51a031) = box27789_3_gram20_run0 :=
  box27789_3_gram20_run0_eq

def box27789_3_gram20 : Tree 12 := .close 29 0xa640a630643063b9b3a8a096b3a5a6b3a063a07260727681ba517051ba41a6b961b9b3a9b3a8b1a575a471a491a3504354a143a1ba81ba51a031
private theorem box27789_3_gram20_checked : box27789_3_gram20.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27789_3_gram20_run (by decide +kernel)

def box27789_3_gram16 : Tree 12 := .split 1 0xa693 1 10 (145961006837027) box27789_3_gram17 box27789_3_gram20
private theorem box27789_3_gram16_checked : box27789_3_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box27789_3_gram16_run box27789_3_gram16_left_eq box27789_3_gram16_right_eq box27789_3_gram17_checked box27789_3_gram20_checked

private def box27789_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram15_right.bind (run row27789Orientation.signs 2 0xa693a683))).map Grid.toRows)
private def box27789_3_gram21_run0 : Option (Grid 12) := box27789_3_gram21_run0Rows.map Grid.ofRows
private theorem box27789_3_gram21_run0_eq : (box27789_3_gram15_right.bind (run row27789Orientation.signs 2 0xa693a683)) = box27789_3_gram21_run0 := by decide +kernel

private theorem box27789_3_gram21_run : box27789_3_gram15_right.bind (run row27789Orientation.signs 2 0xa693a683) = box27789_3_gram21_run0 :=
  box27789_3_gram21_run0_eq

private def box27789_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram21_run0 0 0 1 10 (145961006837027) false).map Grid.toRows)
private def box27789_3_gram21_left : Option (Grid 12) := box27789_3_gram21_leftRows.map Grid.ofRows
private theorem box27789_3_gram21_left_eq : splitChild? row27789Orientation.signs box27789_3_gram21_run0 0 0 1 10 (145961006837027) false = box27789_3_gram21_left := by decide +kernel

private def box27789_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_3_gram21_run0 0 0 1 10 (145961006837027) true).map Grid.toRows)
private def box27789_3_gram21_right : Option (Grid 12) := box27789_3_gram21_rightRows.map Grid.ofRows
private theorem box27789_3_gram21_right_eq : splitChild? row27789Orientation.signs box27789_3_gram21_run0 0 0 1 10 (145961006837027) true = box27789_3_gram21_right := by decide +kernel

private def box27789_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram21_left.bind (run row27789Orientation.signs 12 0x70627031765373a17341608343a143a571a480a353a1a031))).map Grid.toRows)
private def box27789_3_gram22_run0 : Option (Grid 12) := box27789_3_gram22_run0Rows.map Grid.ofRows
private theorem box27789_3_gram22_run0_eq : (box27789_3_gram21_left.bind (run row27789Orientation.signs 12 0x70627031765373a17341608343a143a571a480a353a1a031)) = box27789_3_gram22_run0 := by decide +kernel

private theorem box27789_3_gram22_run : box27789_3_gram21_left.bind (run row27789Orientation.signs 12 0x70627031765373a17341608343a143a571a480a353a1a031) = box27789_3_gram22_run0 :=
  box27789_3_gram22_run0_eq

def box27789_3_gram22 : Tree 12 := .close 12 0x70627031765373a17341608343a143a571a480a353a1a031
private theorem box27789_3_gram22_checked : box27789_3_gram22.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box27789_3_gram22_run (by decide +kernel)

private def box27789_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram21_right.bind (run row27789Orientation.signs 32 0xa640a630643063b940b990b6b096b3a5b08480a360a3a063a0726072706276b1b7a1ba51b7517051ba41b031a6b961b9b3a5b1a575a460a350a3a0725471ba517051ba415041b1a591a575a471a454a143a1ba81ba51a031))).map Grid.toRows)
private def box27789_3_gram23_run0 : Option (Grid 12) := box27789_3_gram23_run0Rows.map Grid.ofRows
private theorem box27789_3_gram23_run0_eq : (box27789_3_gram21_right.bind (run row27789Orientation.signs 32 0xa640a630643063b940b990b6b096b3a5b08480a360a3a063a0726072706276b1b7a1ba51b7517051ba41b031a6b961b9b3a5b1a575a460a350a3a0725471ba517051ba415041b1a591a575a471a454a143a1ba81ba51a031)) = box27789_3_gram23_run0 := by decide +kernel

private def box27789_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram23_run0.bind (run row27789Orientation.signs 12 0xa640a630643063b940b990b6b096b3a5b08480a360a3a063))).map Grid.toRows)
private def box27789_3_gram23_run32 : Option (Grid 12) := box27789_3_gram23_run32Rows.map Grid.ofRows
private theorem box27789_3_gram23_run32_eq : (box27789_3_gram23_run0.bind (run row27789Orientation.signs 12 0xa640a630643063b940b990b6b096b3a5b08480a360a3a063)) = box27789_3_gram23_run32 := by decide +kernel

private theorem box27789_3_gram23_run : box27789_3_gram21_right.bind (run row27789Orientation.signs 44 0xa640a630643063b940b990b6b096b3a5b08480a360a3a063a0726072706276b1b7a1ba51b7517051ba41b031a6b961b9b3a5b1a575a460a350a3a0725471ba517051ba415041b1a591a575a471a454a143a1ba81ba51a031) = box27789_3_gram23_run32 :=
  run_from_eq row27789Orientation.signs 32 12 0xa640a630643063b940b990b6b096b3a5b08480a360a3a063a0726072706276b1b7a1ba51b7517051ba41b031a6b961b9b3a5b1a575a460a350a3a0725471ba517051ba415041b1a591a575a471a454a143a1ba81ba51a031 box27789_3_gram23_run0_eq (box27789_3_gram23_run32_eq)

def box27789_3_gram23 : Tree 12 := .close 44 0xa640a630643063b940b990b6b096b3a5b08480a360a3a063a0726072706276b1b7a1ba51b7517051ba41b031a6b961b9b3a5b1a575a460a350a3a0725471ba517051ba415041b1a591a575a471a454a143a1ba81ba51a031
private theorem box27789_3_gram23_checked : box27789_3_gram23.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27789_3_gram23_run (by decide +kernel)

def box27789_3_gram21 : Tree 12 := .split 2 0xa693a683 1 10 (145961006837027) box27789_3_gram22 box27789_3_gram23
private theorem box27789_3_gram21_checked : box27789_3_gram21.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box27789_3_gram21_run box27789_3_gram21_left_eq box27789_3_gram21_right_eq box27789_3_gram22_checked box27789_3_gram23_checked

def box27789_3_gram15 : Tree 12 := .split 8 0x43955471a0515041b1a591a571a454a1 3 10 (-37956662432473) box27789_3_gram16 box27789_3_gram21
private theorem box27789_3_gram15_checked : box27789_3_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box27789_3_gram15_run box27789_3_gram15_left_eq box27789_3_gram15_right_eq box27789_3_gram16_checked box27789_3_gram21_checked

private def box27789_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_3_gram14_right.bind (run row27789Orientation.signs 32 0xa096a6b56584a063a0726072ba51705185ba76b950a9b7a8b1a585b475a471a49754975387a154a173a1ba51a051a031a6b950a9a6b5a1b5b1a5ba81ba51a031))).map Grid.toRows)
private def box27789_3_gram24_run0 : Option (Grid 12) := box27789_3_gram24_run0Rows.map Grid.ofRows
private theorem box27789_3_gram24_run0_eq : (box27789_3_gram14_right.bind (run row27789Orientation.signs 32 0xa096a6b56584a063a0726072ba51705185ba76b950a9b7a8b1a585b475a471a49754975387a154a173a1ba51a051a031a6b950a9a6b5a1b5b1a5ba81ba51a031)) = box27789_3_gram24_run0 := by decide +kernel

private theorem box27789_3_gram24_run : box27789_3_gram14_right.bind (run row27789Orientation.signs 32 0xa096a6b56584a063a0726072ba51705185ba76b950a9b7a8b1a585b475a471a49754975387a154a173a1ba51a051a031a6b950a9a6b5a1b5b1a5ba81ba51a031) = box27789_3_gram24_run0 :=
  box27789_3_gram24_run0_eq

def box27789_3_gram24 : Tree 12 := .close 32 0xa096a6b56584a063a0726072ba51705185ba76b950a9b7a8b1a585b475a471a49754975387a154a173a1ba51a051a031a6b950a9a6b5a1b5b1a5ba81ba51a031
private theorem box27789_3_gram24_checked : box27789_3_gram24.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27789_3_gram24_run (by decide +kernel)

def box27789_3_gram14 : Tree 12 := .split 0 0x0 1 10 (165729213480100) box27789_3_gram15 box27789_3_gram24
private theorem box27789_3_gram14_checked : box27789_3_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27789_3_gram14_run box27789_3_gram14_left_eq box27789_3_gram14_right_eq box27789_3_gram15_checked box27789_3_gram24_checked

def box27789_3_gram12 : Tree 12 := .split 2 0xb1a5ba81 3 10 (-59085059708303) box27789_3_gram13 box27789_3_gram14
private theorem box27789_3_gram12_checked : box27789_3_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_3_gram12_run box27789_3_gram12_left_eq box27789_3_gram12_right_eq box27789_3_gram13_checked box27789_3_gram14_checked

def box27789_3_gram0 : Tree 12 := .split 6 0x61b8a395a175b1846184b041 1 10 (126192800193955) box27789_3_gram1 box27789_3_gram12
private theorem box27789_3_gram0_checked : box27789_3_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_3_start = true :=
  Tree.checkToFrom_split_eq box27789_3_gram0_run box27789_3_gram0_left_eq box27789_3_gram0_right_eq box27789_3_gram1_checked box27789_3_gram12_checked

def box27789_3 : CoherenceTree 12 := .box box27789_3_gram0

theorem box27789_3_checked : box27789_3.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27789_3_gram0)
    box27789_3_start_eq box27789_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
