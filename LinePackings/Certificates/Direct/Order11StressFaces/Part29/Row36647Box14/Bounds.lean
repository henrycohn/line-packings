module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (200235844854287, 200665709920282)))).map Grid.toRows)
def box36647_14_start : Option (Grid 11) := box36647_14_startRows.map Grid.ofRows
theorem box36647_14_start_eq : (some (angleStart row36647Pattern row36647Cuts (200235844854287, 200665709920282))) = box36647_14_start := by decide +kernel

def box36647_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_start.bind (run row36647Orientation.signs 2 0x63723270))).map Grid.toRows)
def box36647_14_gram0_run0 : Option (Grid 11) := box36647_14_gram0_run0Rows.map Grid.ofRows
theorem box36647_14_gram0_run0_eq : (box36647_14_start.bind (run row36647Orientation.signs 2 0x63723270)) = box36647_14_gram0_run0 := by decide +kernel

theorem box36647_14_gram0_run : box36647_14_start.bind (run row36647Orientation.signs 2 0x63723270) = box36647_14_gram0_run0 :=
  box36647_14_gram0_run0_eq

def box36647_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram0_run0 0 0 4 5 (102039267064658) false).map Grid.toRows)
def box36647_14_gram0_left : Option (Grid 11) := box36647_14_gram0_leftRows.map Grid.ofRows
theorem box36647_14_gram0_left_eq : splitChild? row36647Orientation.signs box36647_14_gram0_run0 0 0 4 5 (102039267064658) false = box36647_14_gram0_left := by decide +kernel

def box36647_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram0_run0 0 0 4 5 (102039267064658) true).map Grid.toRows)
def box36647_14_gram0_right : Option (Grid 11) := box36647_14_gram0_rightRows.map Grid.ofRows
theorem box36647_14_gram0_right_eq : splitChild? row36647Orientation.signs box36647_14_gram0_run0 0 0 4 5 (102039267064658) true = box36647_14_gram0_right := by decide +kernel

theorem box36647_14_gram1_run : box36647_14_gram0_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram0_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram0_left

def box36647_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram0_left 0 0 4 6 (-102039267064658) false).map Grid.toRows)
def box36647_14_gram1_left : Option (Grid 11) := box36647_14_gram1_leftRows.map Grid.ofRows
theorem box36647_14_gram1_left_eq : splitChild? row36647Orientation.signs box36647_14_gram0_left 0 0 4 6 (-102039267064658) false = box36647_14_gram1_left := by decide +kernel

def box36647_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram0_left 0 0 4 6 (-102039267064658) true).map Grid.toRows)
def box36647_14_gram1_right : Option (Grid 11) := box36647_14_gram1_rightRows.map Grid.ofRows
theorem box36647_14_gram1_right_eq : splitChild? row36647Orientation.signs box36647_14_gram0_left 0 0 4 6 (-102039267064658) true = box36647_14_gram1_right := by decide +kernel

theorem box36647_14_gram2_run : box36647_14_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram1_left

def box36647_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1_left 0 0 5 6 (102039267064658) false).map Grid.toRows)
def box36647_14_gram2_left : Option (Grid 11) := box36647_14_gram2_leftRows.map Grid.ofRows
theorem box36647_14_gram2_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1_left 0 0 5 6 (102039267064658) false = box36647_14_gram2_left := by decide +kernel

def box36647_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1_left 0 0 5 6 (102039267064658) true).map Grid.toRows)
def box36647_14_gram2_right : Option (Grid 11) := box36647_14_gram2_rightRows.map Grid.ofRows
theorem box36647_14_gram2_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1_left 0 0 5 6 (102039267064658) true = box36647_14_gram2_right := by decide +kernel

def box36647_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_14_gram3_run0 : Option (Grid 11) := box36647_14_gram3_run0Rows.map Grid.ofRows
theorem box36647_14_gram3_run0_eq : (box36647_14_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_14_gram3_run0 := by decide +kernel

theorem box36647_14_gram3_run : box36647_14_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_14_gram3_run0 :=
  box36647_14_gram3_run0_eq

def box36647_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram3_run0 0 0 4 5 (52726045636846) false).map Grid.toRows)
def box36647_14_gram3_left : Option (Grid 11) := box36647_14_gram3_leftRows.map Grid.ofRows
theorem box36647_14_gram3_left_eq : splitChild? row36647Orientation.signs box36647_14_gram3_run0 0 0 4 5 (52726045636846) false = box36647_14_gram3_left := by decide +kernel

def box36647_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram3_run0 0 0 4 5 (52726045636846) true).map Grid.toRows)
def box36647_14_gram3_right : Option (Grid 11) := box36647_14_gram3_rightRows.map Grid.ofRows
theorem box36647_14_gram3_right_eq : splitChild? row36647Orientation.signs box36647_14_gram3_run0 0 0 4 5 (52726045636846) true = box36647_14_gram3_right := by decide +kernel

theorem box36647_14_gram4_run : box36647_14_gram3_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram3_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram3_left

def box36647_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram3_left 0 0 4 6 (-151352488492470) false).map Grid.toRows)
def box36647_14_gram4_left : Option (Grid 11) := box36647_14_gram4_leftRows.map Grid.ofRows
theorem box36647_14_gram4_left_eq : splitChild? row36647Orientation.signs box36647_14_gram3_left 0 0 4 6 (-151352488492470) false = box36647_14_gram4_left := by decide +kernel

def box36647_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram3_left 0 0 4 6 (-151352488492470) true).map Grid.toRows)
def box36647_14_gram4_right : Option (Grid 11) := box36647_14_gram4_rightRows.map Grid.ofRows
theorem box36647_14_gram4_right_eq : splitChild? row36647Orientation.signs box36647_14_gram3_left 0 0 4 6 (-151352488492470) true = box36647_14_gram4_right := by decide +kernel

def box36647_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram4_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
def box36647_14_gram5_run0 : Option (Grid 11) := box36647_14_gram5_run0Rows.map Grid.ofRows
theorem box36647_14_gram5_run0_eq : (box36647_14_gram4_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_14_gram5_run0 := by decide +kernel

theorem box36647_14_gram5_run : box36647_14_gram4_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_14_gram5_run0 :=
  box36647_14_gram5_run0_eq

def box36647_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram5_run0 0 0 5 6 (52726045636846) false).map Grid.toRows)
def box36647_14_gram5_left : Option (Grid 11) := box36647_14_gram5_leftRows.map Grid.ofRows
theorem box36647_14_gram5_left_eq : splitChild? row36647Orientation.signs box36647_14_gram5_run0 0 0 5 6 (52726045636846) false = box36647_14_gram5_left := by decide +kernel

def box36647_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram5_run0 0 0 5 6 (52726045636846) true).map Grid.toRows)
def box36647_14_gram5_right : Option (Grid 11) := box36647_14_gram5_rightRows.map Grid.ofRows
theorem box36647_14_gram5_right_eq : splitChild? row36647Orientation.signs box36647_14_gram5_run0 0 0 5 6 (52726045636846) true = box36647_14_gram5_right := by decide +kernel

theorem box36647_14_gram27_run : box36647_14_gram5_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram5_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram5_right

def box36647_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram5_right 0 0 4 5 (28069434922940) false).map Grid.toRows)
def box36647_14_gram27_left : Option (Grid 11) := box36647_14_gram27_leftRows.map Grid.ofRows
theorem box36647_14_gram27_left_eq : splitChild? row36647Orientation.signs box36647_14_gram5_right 0 0 4 5 (28069434922940) false = box36647_14_gram27_left := by decide +kernel

def box36647_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram5_right 0 0 4 5 (28069434922940) true).map Grid.toRows)
def box36647_14_gram27_right : Option (Grid 11) := box36647_14_gram27_rightRows.map Grid.ofRows
theorem box36647_14_gram27_right_eq : splitChild? row36647Orientation.signs box36647_14_gram5_right 0 0 4 5 (28069434922940) true = box36647_14_gram27_right := by decide +kernel

def box36647_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram27_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
def box36647_14_gram28_run0 : Option (Grid 11) := box36647_14_gram28_run0Rows.map Grid.ofRows
theorem box36647_14_gram28_run0_eq : (box36647_14_gram27_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_14_gram28_run0 := by decide +kernel

theorem box36647_14_gram28_run : box36647_14_gram27_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_14_gram28_run0 :=
  box36647_14_gram28_run0_eq

def box36647_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram28_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram28_left : Option (Grid 11) := box36647_14_gram28_leftRows.map Grid.ofRows
theorem box36647_14_gram28_left_eq : splitChild? row36647Orientation.signs box36647_14_gram28_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram28_left := by decide +kernel

def box36647_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram28_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram28_right : Option (Grid 11) := box36647_14_gram28_rightRows.map Grid.ofRows
theorem box36647_14_gram28_right_eq : splitChild? row36647Orientation.signs box36647_14_gram28_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram28_right := by decide +kernel

def box36647_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram27_right.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_14_gram77_run0 : Option (Grid 11) := box36647_14_gram77_run0Rows.map Grid.ofRows
theorem box36647_14_gram77_run0_eq : (box36647_14_gram27_right.bind (run row36647Orientation.signs 1 0x9154)) = box36647_14_gram77_run0 := by decide +kernel

theorem box36647_14_gram77_run : box36647_14_gram27_right.bind (run row36647Orientation.signs 1 0x9154) = box36647_14_gram77_run0 :=
  box36647_14_gram77_run0_eq

def box36647_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram77_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram77_left : Option (Grid 11) := box36647_14_gram77_leftRows.map Grid.ofRows
theorem box36647_14_gram77_left_eq : splitChild? row36647Orientation.signs box36647_14_gram77_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram77_left := by decide +kernel

def box36647_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram77_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram77_right : Option (Grid 11) := box36647_14_gram77_rightRows.map Grid.ofRows
theorem box36647_14_gram77_right_eq : splitChild? row36647Orientation.signs box36647_14_gram77_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram77_right := by decide +kernel

def box36647_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram77_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564))).map Grid.toRows)
def box36647_14_gram78_run0 : Option (Grid 11) := box36647_14_gram78_run0Rows.map Grid.ofRows
theorem box36647_14_gram78_run0_eq : (box36647_14_gram77_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564)) = box36647_14_gram78_run0 := by decide +kernel

theorem box36647_14_gram78_run : box36647_14_gram77_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564) = box36647_14_gram78_run0 :=
  box36647_14_gram78_run0_eq

def box36647_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram78_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
def box36647_14_gram78_left : Option (Grid 11) := box36647_14_gram78_leftRows.map Grid.ofRows
theorem box36647_14_gram78_left_eq : splitChild? row36647Orientation.signs box36647_14_gram78_run0 0 0 5 6 (77382656350752) false = box36647_14_gram78_left := by decide +kernel

def box36647_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram78_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
def box36647_14_gram78_right : Option (Grid 11) := box36647_14_gram78_rightRows.map Grid.ofRows
theorem box36647_14_gram78_right_eq : splitChild? row36647Orientation.signs box36647_14_gram78_run0 0 0 5 6 (77382656350752) true = box36647_14_gram78_right := by decide +kernel

def box36647_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram4_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
def box36647_14_gram140_run0 : Option (Grid 11) := box36647_14_gram140_run0Rows.map Grid.ofRows
theorem box36647_14_gram140_run0_eq : (box36647_14_gram4_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_14_gram140_run0 := by decide +kernel

theorem box36647_14_gram140_run : box36647_14_gram4_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_14_gram140_run0 :=
  box36647_14_gram140_run0_eq

def box36647_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram140_run0 0 0 5 6 (52726045636846) false).map Grid.toRows)
def box36647_14_gram140_left : Option (Grid 11) := box36647_14_gram140_leftRows.map Grid.ofRows
theorem box36647_14_gram140_left_eq : splitChild? row36647Orientation.signs box36647_14_gram140_run0 0 0 5 6 (52726045636846) false = box36647_14_gram140_left := by decide +kernel

def box36647_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram140_run0 0 0 5 6 (52726045636846) true).map Grid.toRows)
def box36647_14_gram140_right : Option (Grid 11) := box36647_14_gram140_rightRows.map Grid.ofRows
theorem box36647_14_gram140_right_eq : splitChild? row36647Orientation.signs box36647_14_gram140_run0 0 0 5 6 (52726045636846) true = box36647_14_gram140_right := by decide +kernel

def box36647_14_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram140_right.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
def box36647_14_gram148_run0 : Option (Grid 11) := box36647_14_gram148_run0Rows.map Grid.ofRows
theorem box36647_14_gram148_run0_eq : (box36647_14_gram140_right.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_14_gram148_run0 := by decide +kernel

theorem box36647_14_gram148_run : box36647_14_gram140_right.bind (run row36647Orientation.signs 1 0x21a6) = box36647_14_gram148_run0 :=
  box36647_14_gram148_run0_eq

def box36647_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram148_run0 0 0 4 5 (28069434922940) false).map Grid.toRows)
def box36647_14_gram148_left : Option (Grid 11) := box36647_14_gram148_leftRows.map Grid.ofRows
theorem box36647_14_gram148_left_eq : splitChild? row36647Orientation.signs box36647_14_gram148_run0 0 0 4 5 (28069434922940) false = box36647_14_gram148_left := by decide +kernel

def box36647_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram148_run0 0 0 4 5 (28069434922940) true).map Grid.toRows)
def box36647_14_gram148_right : Option (Grid 11) := box36647_14_gram148_rightRows.map Grid.ofRows
theorem box36647_14_gram148_right_eq : splitChild? row36647Orientation.signs box36647_14_gram148_run0 0 0 4 5 (28069434922940) true = box36647_14_gram148_right := by decide +kernel

def box36647_14_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram148_left.bind (run row36647Orientation.signs 3 0x91546152a451))).map Grid.toRows)
def box36647_14_gram149_run0 : Option (Grid 11) := box36647_14_gram149_run0Rows.map Grid.ofRows
theorem box36647_14_gram149_run0_eq : (box36647_14_gram148_left.bind (run row36647Orientation.signs 3 0x91546152a451)) = box36647_14_gram149_run0 := by decide +kernel

theorem box36647_14_gram149_run : box36647_14_gram148_left.bind (run row36647Orientation.signs 3 0x91546152a451) = box36647_14_gram149_run0 :=
  box36647_14_gram149_run0_eq

def box36647_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram149_run0 0 0 4 6 (-126695877778564) false).map Grid.toRows)
def box36647_14_gram149_left : Option (Grid 11) := box36647_14_gram149_leftRows.map Grid.ofRows
theorem box36647_14_gram149_left_eq : splitChild? row36647Orientation.signs box36647_14_gram149_run0 0 0 4 6 (-126695877778564) false = box36647_14_gram149_left := by decide +kernel

def box36647_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram149_run0 0 0 4 6 (-126695877778564) true).map Grid.toRows)
def box36647_14_gram149_right : Option (Grid 11) := box36647_14_gram149_rightRows.map Grid.ofRows
theorem box36647_14_gram149_right_eq : splitChild? row36647Orientation.signs box36647_14_gram149_run0 0 0 4 6 (-126695877778564) true = box36647_14_gram149_right := by decide +kernel

theorem box36647_14_gram187_run : box36647_14_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram3_right

def box36647_14_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram3_right 0 0 4 6 (-151352488492470) false).map Grid.toRows)
def box36647_14_gram187_left : Option (Grid 11) := box36647_14_gram187_leftRows.map Grid.ofRows
theorem box36647_14_gram187_left_eq : splitChild? row36647Orientation.signs box36647_14_gram3_right 0 0 4 6 (-151352488492470) false = box36647_14_gram187_left := by decide +kernel

def box36647_14_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram3_right 0 0 4 6 (-151352488492470) true).map Grid.toRows)
def box36647_14_gram187_right : Option (Grid 11) := box36647_14_gram187_rightRows.map Grid.ofRows
theorem box36647_14_gram187_right_eq : splitChild? row36647Orientation.signs box36647_14_gram3_right 0 0 4 6 (-151352488492470) true = box36647_14_gram187_right := by decide +kernel

def box36647_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram187_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_14_gram188_run0 : Option (Grid 11) := box36647_14_gram188_run0Rows.map Grid.ofRows
theorem box36647_14_gram188_run0_eq : (box36647_14_gram187_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_14_gram188_run0 := by decide +kernel

theorem box36647_14_gram188_run : box36647_14_gram187_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_14_gram188_run0 :=
  box36647_14_gram188_run0_eq

def box36647_14_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram188_run0 0 0 5 6 (52726045636846) false).map Grid.toRows)
def box36647_14_gram188_left : Option (Grid 11) := box36647_14_gram188_leftRows.map Grid.ofRows
theorem box36647_14_gram188_left_eq : splitChild? row36647Orientation.signs box36647_14_gram188_run0 0 0 5 6 (52726045636846) false = box36647_14_gram188_left := by decide +kernel

def box36647_14_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram188_run0 0 0 5 6 (52726045636846) true).map Grid.toRows)
def box36647_14_gram188_right : Option (Grid 11) := box36647_14_gram188_rightRows.map Grid.ofRows
theorem box36647_14_gram188_right_eq : splitChild? row36647Orientation.signs box36647_14_gram188_run0 0 0 5 6 (52726045636846) true = box36647_14_gram188_right := by decide +kernel

theorem box36647_14_gram210_run : box36647_14_gram188_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram188_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram188_right

def box36647_14_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram188_right 0 0 4 5 (77382656350752) false).map Grid.toRows)
def box36647_14_gram210_left : Option (Grid 11) := box36647_14_gram210_leftRows.map Grid.ofRows
theorem box36647_14_gram210_left_eq : splitChild? row36647Orientation.signs box36647_14_gram188_right 0 0 4 5 (77382656350752) false = box36647_14_gram210_left := by decide +kernel

def box36647_14_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram188_right 0 0 4 5 (77382656350752) true).map Grid.toRows)
def box36647_14_gram210_right : Option (Grid 11) := box36647_14_gram210_rightRows.map Grid.ofRows
theorem box36647_14_gram210_right_eq : splitChild? row36647Orientation.signs box36647_14_gram188_right 0 0 4 5 (77382656350752) true = box36647_14_gram210_right := by decide +kernel

theorem box36647_14_gram211_run : box36647_14_gram210_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram210_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram210_left

def box36647_14_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram210_left 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram211_left : Option (Grid 11) := box36647_14_gram211_leftRows.map Grid.ofRows
theorem box36647_14_gram211_left_eq : splitChild? row36647Orientation.signs box36647_14_gram210_left 0 0 4 6 (-176009099206376) false = box36647_14_gram211_left := by decide +kernel

def box36647_14_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram210_left 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram211_right : Option (Grid 11) := box36647_14_gram211_rightRows.map Grid.ofRows
theorem box36647_14_gram211_right_eq : splitChild? row36647Orientation.signs box36647_14_gram210_left 0 0 4 6 (-176009099206376) true = box36647_14_gram211_right := by decide +kernel

def box36647_14_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram211_left.bind (run row36647Orientation.signs 4 0x42a6a49686949564))).map Grid.toRows)
def box36647_14_gram212_run0 : Option (Grid 11) := box36647_14_gram212_run0Rows.map Grid.ofRows
theorem box36647_14_gram212_run0_eq : (box36647_14_gram211_left.bind (run row36647Orientation.signs 4 0x42a6a49686949564)) = box36647_14_gram212_run0 := by decide +kernel

theorem box36647_14_gram212_run : box36647_14_gram211_left.bind (run row36647Orientation.signs 4 0x42a6a49686949564) = box36647_14_gram212_run0 :=
  box36647_14_gram212_run0_eq

def box36647_14_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram212_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
def box36647_14_gram212_left : Option (Grid 11) := box36647_14_gram212_leftRows.map Grid.ofRows
theorem box36647_14_gram212_left_eq : splitChild? row36647Orientation.signs box36647_14_gram212_run0 0 0 5 6 (77382656350752) false = box36647_14_gram212_left := by decide +kernel

def box36647_14_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram212_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
def box36647_14_gram212_right : Option (Grid 11) := box36647_14_gram212_rightRows.map Grid.ofRows
theorem box36647_14_gram212_right_eq : splitChild? row36647Orientation.signs box36647_14_gram212_run0 0 0 5 6 (77382656350752) true = box36647_14_gram212_right := by decide +kernel

def box36647_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram212_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_14_gram238_run0 : Option (Grid 11) := box36647_14_gram238_run0Rows.map Grid.ofRows
theorem box36647_14_gram238_run0_eq : (box36647_14_gram212_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram238_run0 := by decide +kernel

theorem box36647_14_gram238_run : box36647_14_gram212_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram238_run0 :=
  box36647_14_gram238_run0_eq

def box36647_14_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram238_run0 0 0 4 5 (65054350993799) false).map Grid.toRows)
def box36647_14_gram238_left : Option (Grid 11) := box36647_14_gram238_leftRows.map Grid.ofRows
theorem box36647_14_gram238_left_eq : splitChild? row36647Orientation.signs box36647_14_gram238_run0 0 0 4 5 (65054350993799) false = box36647_14_gram238_left := by decide +kernel

def box36647_14_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram238_run0 0 0 4 5 (65054350993799) true).map Grid.toRows)
def box36647_14_gram238_right : Option (Grid 11) := box36647_14_gram238_rightRows.map Grid.ofRows
theorem box36647_14_gram238_right_eq : splitChild? row36647Orientation.signs box36647_14_gram238_run0 0 0 4 5 (65054350993799) true = box36647_14_gram238_right := by decide +kernel

theorem box36647_14_gram270_run : box36647_14_gram210_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram210_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram210_right

def box36647_14_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram210_right 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram270_left : Option (Grid 11) := box36647_14_gram270_leftRows.map Grid.ofRows
theorem box36647_14_gram270_left_eq : splitChild? row36647Orientation.signs box36647_14_gram210_right 0 0 4 6 (-176009099206376) false = box36647_14_gram270_left := by decide +kernel

def box36647_14_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram210_right 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram270_right : Option (Grid 11) := box36647_14_gram270_rightRows.map Grid.ofRows
theorem box36647_14_gram270_right_eq : splitChild? row36647Orientation.signs box36647_14_gram210_right 0 0 4 6 (-176009099206376) true = box36647_14_gram270_right := by decide +kernel

def box36647_14_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram270_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_14_gram271_run0 : Option (Grid 11) := box36647_14_gram271_run0Rows.map Grid.ofRows
theorem box36647_14_gram271_run0_eq : (box36647_14_gram270_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_14_gram271_run0 := by decide +kernel

theorem box36647_14_gram271_run : box36647_14_gram270_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_14_gram271_run0 :=
  box36647_14_gram271_run0_eq

def box36647_14_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram271_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
def box36647_14_gram271_left : Option (Grid 11) := box36647_14_gram271_leftRows.map Grid.ofRows
theorem box36647_14_gram271_left_eq : splitChild? row36647Orientation.signs box36647_14_gram271_run0 0 0 5 6 (77382656350752) false = box36647_14_gram271_left := by decide +kernel

def box36647_14_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram271_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
def box36647_14_gram271_right : Option (Grid 11) := box36647_14_gram271_rightRows.map Grid.ofRows
theorem box36647_14_gram271_right_eq : splitChild? row36647Orientation.signs box36647_14_gram271_run0 0 0 5 6 (77382656350752) true = box36647_14_gram271_right := by decide +kernel

def box36647_14_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram271_right.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box36647_14_gram315_run0 : Option (Grid 11) := box36647_14_gram315_run0Rows.map Grid.ofRows
theorem box36647_14_gram315_run0_eq : (box36647_14_gram271_right.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_14_gram315_run0 := by decide +kernel

theorem box36647_14_gram315_run : box36647_14_gram271_right.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_14_gram315_run0 :=
  box36647_14_gram315_run0_eq

def box36647_14_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram315_run0 0 0 4 5 (89710961707705) false).map Grid.toRows)
def box36647_14_gram315_left : Option (Grid 11) := box36647_14_gram315_leftRows.map Grid.ofRows
theorem box36647_14_gram315_left_eq : splitChild? row36647Orientation.signs box36647_14_gram315_run0 0 0 4 5 (89710961707705) false = box36647_14_gram315_left := by decide +kernel

def box36647_14_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram315_run0 0 0 4 5 (89710961707705) true).map Grid.toRows)
def box36647_14_gram315_right : Option (Grid 11) := box36647_14_gram315_rightRows.map Grid.ofRows
theorem box36647_14_gram315_right_eq : splitChild? row36647Orientation.signs box36647_14_gram315_run0 0 0 4 5 (89710961707705) true = box36647_14_gram315_right := by decide +kernel

def box36647_14_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram2_right.bind (run row36647Orientation.signs 1 0x5062))).map Grid.toRows)
def box36647_14_gram348_run0 : Option (Grid 11) := box36647_14_gram348_run0Rows.map Grid.ofRows
theorem box36647_14_gram348_run0_eq : (box36647_14_gram2_right.bind (run row36647Orientation.signs 1 0x5062)) = box36647_14_gram348_run0 := by decide +kernel

theorem box36647_14_gram348_run : box36647_14_gram2_right.bind (run row36647Orientation.signs 1 0x5062) = box36647_14_gram348_run0 :=
  box36647_14_gram348_run0_eq

def box36647_14_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram348_run0 0 0 4 5 (52726045636846) false).map Grid.toRows)
def box36647_14_gram348_left : Option (Grid 11) := box36647_14_gram348_leftRows.map Grid.ofRows
theorem box36647_14_gram348_left_eq : splitChild? row36647Orientation.signs box36647_14_gram348_run0 0 0 4 5 (52726045636846) false = box36647_14_gram348_left := by decide +kernel

def box36647_14_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram348_run0 0 0 4 5 (52726045636846) true).map Grid.toRows)
def box36647_14_gram348_right : Option (Grid 11) := box36647_14_gram348_rightRows.map Grid.ofRows
theorem box36647_14_gram348_right_eq : splitChild? row36647Orientation.signs box36647_14_gram348_run0 0 0 4 5 (52726045636846) true = box36647_14_gram348_right := by decide +kernel

theorem box36647_14_gram349_run : box36647_14_gram348_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram348_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram348_left

def box36647_14_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram348_left 0 0 4 6 (-151352488492470) false).map Grid.toRows)
def box36647_14_gram349_left : Option (Grid 11) := box36647_14_gram349_leftRows.map Grid.ofRows
theorem box36647_14_gram349_left_eq : splitChild? row36647Orientation.signs box36647_14_gram348_left 0 0 4 6 (-151352488492470) false = box36647_14_gram349_left := by decide +kernel

def box36647_14_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram348_left 0 0 4 6 (-151352488492470) true).map Grid.toRows)
def box36647_14_gram349_right : Option (Grid 11) := box36647_14_gram349_rightRows.map Grid.ofRows
theorem box36647_14_gram349_right_eq : splitChild? row36647Orientation.signs box36647_14_gram348_left 0 0 4 6 (-151352488492470) true = box36647_14_gram349_right := by decide +kernel

def box36647_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram349_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_14_gram350_run0 : Option (Grid 11) := box36647_14_gram350_run0Rows.map Grid.ofRows
theorem box36647_14_gram350_run0_eq : (box36647_14_gram349_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_14_gram350_run0 := by decide +kernel

theorem box36647_14_gram350_run : box36647_14_gram349_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_14_gram350_run0 :=
  box36647_14_gram350_run0_eq

def box36647_14_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram350_run0 0 0 5 6 (151352488492470) false).map Grid.toRows)
def box36647_14_gram350_left : Option (Grid 11) := box36647_14_gram350_leftRows.map Grid.ofRows
theorem box36647_14_gram350_left_eq : splitChild? row36647Orientation.signs box36647_14_gram350_run0 0 0 5 6 (151352488492470) false = box36647_14_gram350_left := by decide +kernel

def box36647_14_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram350_run0 0 0 5 6 (151352488492470) true).map Grid.toRows)
def box36647_14_gram350_right : Option (Grid 11) := box36647_14_gram350_rightRows.map Grid.ofRows
theorem box36647_14_gram350_right_eq : splitChild? row36647Orientation.signs box36647_14_gram350_run0 0 0 5 6 (151352488492470) true = box36647_14_gram350_right := by decide +kernel

def box36647_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram350_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_14_gram351_run0 : Option (Grid 11) := box36647_14_gram351_run0Rows.map Grid.ofRows
theorem box36647_14_gram351_run0_eq : (box36647_14_gram350_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram351_run0 := by decide +kernel

theorem box36647_14_gram351_run : box36647_14_gram350_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram351_run0 :=
  box36647_14_gram351_run0_eq

def box36647_14_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram351_run0 0 0 4 5 (28069434922940) false).map Grid.toRows)
def box36647_14_gram351_left : Option (Grid 11) := box36647_14_gram351_leftRows.map Grid.ofRows
theorem box36647_14_gram351_left_eq : splitChild? row36647Orientation.signs box36647_14_gram351_run0 0 0 4 5 (28069434922940) false = box36647_14_gram351_left := by decide +kernel

def box36647_14_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram351_run0 0 0 4 5 (28069434922940) true).map Grid.toRows)
def box36647_14_gram351_right : Option (Grid 11) := box36647_14_gram351_rightRows.map Grid.ofRows
theorem box36647_14_gram351_right_eq : splitChild? row36647Orientation.signs box36647_14_gram351_run0 0 0 4 5 (28069434922940) true = box36647_14_gram351_right := by decide +kernel

def box36647_14_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram351_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_14_gram352_run0 : Option (Grid 11) := box36647_14_gram352_run0Rows.map Grid.ofRows
theorem box36647_14_gram352_run0_eq : (box36647_14_gram351_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_14_gram352_run0 := by decide +kernel

theorem box36647_14_gram352_run : box36647_14_gram351_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_14_gram352_run0 :=
  box36647_14_gram352_run0_eq

def box36647_14_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram352_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram352_left : Option (Grid 11) := box36647_14_gram352_leftRows.map Grid.ofRows
theorem box36647_14_gram352_left_eq : splitChild? row36647Orientation.signs box36647_14_gram352_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram352_left := by decide +kernel

def box36647_14_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram352_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram352_right : Option (Grid 11) := box36647_14_gram352_rightRows.map Grid.ofRows
theorem box36647_14_gram352_right_eq : splitChild? row36647Orientation.signs box36647_14_gram352_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram352_right := by decide +kernel

def box36647_14_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram352_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_14_gram353_run0 : Option (Grid 11) := box36647_14_gram353_run0Rows.map Grid.ofRows
theorem box36647_14_gram353_run0_eq : (box36647_14_gram352_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_14_gram353_run0 := by decide +kernel

theorem box36647_14_gram353_run : box36647_14_gram352_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_14_gram353_run0 :=
  box36647_14_gram353_run0_eq

def box36647_14_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram353_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
def box36647_14_gram353_left : Option (Grid 11) := box36647_14_gram353_leftRows.map Grid.ofRows
theorem box36647_14_gram353_left_eq : splitChild? row36647Orientation.signs box36647_14_gram353_run0 0 0 5 6 (126695877778564) false = box36647_14_gram353_left := by decide +kernel

def box36647_14_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram353_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
def box36647_14_gram353_right : Option (Grid 11) := box36647_14_gram353_rightRows.map Grid.ofRows
theorem box36647_14_gram353_right_eq : splitChild? row36647Orientation.signs box36647_14_gram353_run0 0 0 5 6 (126695877778564) true = box36647_14_gram353_right := by decide +kernel

def box36647_14_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram352_right.bind (run row36647Orientation.signs 3 0x6194915442a6))).map Grid.toRows)
def box36647_14_gram386_run0 : Option (Grid 11) := box36647_14_gram386_run0Rows.map Grid.ofRows
theorem box36647_14_gram386_run0_eq : (box36647_14_gram352_right.bind (run row36647Orientation.signs 3 0x6194915442a6)) = box36647_14_gram386_run0 := by decide +kernel

theorem box36647_14_gram386_run : box36647_14_gram352_right.bind (run row36647Orientation.signs 3 0x6194915442a6) = box36647_14_gram386_run0 :=
  box36647_14_gram386_run0_eq

def box36647_14_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram386_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
def box36647_14_gram386_left : Option (Grid 11) := box36647_14_gram386_leftRows.map Grid.ofRows
theorem box36647_14_gram386_left_eq : splitChild? row36647Orientation.signs box36647_14_gram386_run0 0 0 5 6 (126695877778564) false = box36647_14_gram386_left := by decide +kernel

def box36647_14_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram386_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
def box36647_14_gram386_right : Option (Grid 11) := box36647_14_gram386_rightRows.map Grid.ofRows
theorem box36647_14_gram386_right_eq : splitChild? row36647Orientation.signs box36647_14_gram386_run0 0 0 5 6 (126695877778564) true = box36647_14_gram386_right := by decide +kernel

theorem box36647_14_gram429_run : box36647_14_gram351_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram351_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram351_right

def box36647_14_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram351_right 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram429_left : Option (Grid 11) := box36647_14_gram429_leftRows.map Grid.ofRows
theorem box36647_14_gram429_left_eq : splitChild? row36647Orientation.signs box36647_14_gram351_right 0 0 4 6 (-176009099206376) false = box36647_14_gram429_left := by decide +kernel

def box36647_14_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram351_right 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram429_right : Option (Grid 11) := box36647_14_gram429_rightRows.map Grid.ofRows
theorem box36647_14_gram429_right_eq : splitChild? row36647Orientation.signs box36647_14_gram351_right 0 0 4 6 (-176009099206376) true = box36647_14_gram429_right := by decide +kernel

def box36647_14_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram429_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_14_gram430_run0 : Option (Grid 11) := box36647_14_gram430_run0Rows.map Grid.ofRows
theorem box36647_14_gram430_run0_eq : (box36647_14_gram429_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_14_gram430_run0 := by decide +kernel

theorem box36647_14_gram430_run : box36647_14_gram429_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_14_gram430_run0 :=
  box36647_14_gram430_run0_eq

def box36647_14_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram430_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
def box36647_14_gram430_left : Option (Grid 11) := box36647_14_gram430_leftRows.map Grid.ofRows
theorem box36647_14_gram430_left_eq : splitChild? row36647Orientation.signs box36647_14_gram430_run0 0 0 5 6 (126695877778564) false = box36647_14_gram430_left := by decide +kernel

def box36647_14_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram430_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
def box36647_14_gram430_right : Option (Grid 11) := box36647_14_gram430_rightRows.map Grid.ofRows
theorem box36647_14_gram430_right_eq : splitChild? row36647Orientation.signs box36647_14_gram430_run0 0 0 5 6 (126695877778564) true = box36647_14_gram430_right := by decide +kernel

def box36647_14_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram430_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_14_gram431_run0 : Option (Grid 11) := box36647_14_gram431_run0Rows.map Grid.ofRows
theorem box36647_14_gram431_run0_eq : (box36647_14_gram430_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram431_run0 := by decide +kernel

theorem box36647_14_gram431_run : box36647_14_gram430_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram431_run0 :=
  box36647_14_gram431_run0_eq

def box36647_14_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram431_run0 0 0 4 5 (40397740279893) false).map Grid.toRows)
def box36647_14_gram431_left : Option (Grid 11) := box36647_14_gram431_leftRows.map Grid.ofRows
theorem box36647_14_gram431_left_eq : splitChild? row36647Orientation.signs box36647_14_gram431_run0 0 0 4 5 (40397740279893) false = box36647_14_gram431_left := by decide +kernel

def box36647_14_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram431_run0 0 0 4 5 (40397740279893) true).map Grid.toRows)
def box36647_14_gram431_right : Option (Grid 11) := box36647_14_gram431_rightRows.map Grid.ofRows
theorem box36647_14_gram431_right_eq : splitChild? row36647Orientation.signs box36647_14_gram431_run0 0 0 4 5 (40397740279893) true = box36647_14_gram431_right := by decide +kernel

def box36647_14_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram430_right.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
def box36647_14_gram468_run0 : Option (Grid 11) := box36647_14_gram468_run0Rows.map Grid.ofRows
theorem box36647_14_gram468_run0_eq : (box36647_14_gram430_right.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_14_gram468_run0 := by decide +kernel

theorem box36647_14_gram468_run : box36647_14_gram430_right.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_14_gram468_run0 :=
  box36647_14_gram468_run0_eq

def box36647_14_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram468_run0 0 0 4 5 (40397740279893) false).map Grid.toRows)
def box36647_14_gram468_left : Option (Grid 11) := box36647_14_gram468_leftRows.map Grid.ofRows
theorem box36647_14_gram468_left_eq : splitChild? row36647Orientation.signs box36647_14_gram468_run0 0 0 4 5 (40397740279893) false = box36647_14_gram468_left := by decide +kernel

def box36647_14_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram468_run0 0 0 4 5 (40397740279893) true).map Grid.toRows)
def box36647_14_gram468_right : Option (Grid 11) := box36647_14_gram468_rightRows.map Grid.ofRows
theorem box36647_14_gram468_right_eq : splitChild? row36647Orientation.signs box36647_14_gram468_run0 0 0 4 5 (40397740279893) true = box36647_14_gram468_right := by decide +kernel

def box36647_14_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram350_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
def box36647_14_gram516_run0 : Option (Grid 11) := box36647_14_gram516_run0Rows.map Grid.ofRows
theorem box36647_14_gram516_run0_eq : (box36647_14_gram350_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_14_gram516_run0 := by decide +kernel

theorem box36647_14_gram516_run : box36647_14_gram350_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_14_gram516_run0 :=
  box36647_14_gram516_run0_eq

def box36647_14_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram516_run0 0 0 4 5 (28069434922940) false).map Grid.toRows)
def box36647_14_gram516_left : Option (Grid 11) := box36647_14_gram516_leftRows.map Grid.ofRows
theorem box36647_14_gram516_left_eq : splitChild? row36647Orientation.signs box36647_14_gram516_run0 0 0 4 5 (28069434922940) false = box36647_14_gram516_left := by decide +kernel

def box36647_14_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram516_run0 0 0 4 5 (28069434922940) true).map Grid.toRows)
def box36647_14_gram516_right : Option (Grid 11) := box36647_14_gram516_rightRows.map Grid.ofRows
theorem box36647_14_gram516_right_eq : splitChild? row36647Orientation.signs box36647_14_gram516_run0 0 0 4 5 (28069434922940) true = box36647_14_gram516_right := by decide +kernel

def box36647_14_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram516_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_14_gram517_run0 : Option (Grid 11) := box36647_14_gram517_run0Rows.map Grid.ofRows
theorem box36647_14_gram517_run0_eq : (box36647_14_gram516_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_14_gram517_run0 := by decide +kernel

theorem box36647_14_gram517_run : box36647_14_gram516_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_14_gram517_run0 :=
  box36647_14_gram517_run0_eq

def box36647_14_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram517_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram517_left : Option (Grid 11) := box36647_14_gram517_leftRows.map Grid.ofRows
theorem box36647_14_gram517_left_eq : splitChild? row36647Orientation.signs box36647_14_gram517_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram517_left := by decide +kernel

def box36647_14_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram517_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram517_right : Option (Grid 11) := box36647_14_gram517_rightRows.map Grid.ofRows
theorem box36647_14_gram517_right_eq : splitChild? row36647Orientation.signs box36647_14_gram517_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram517_right := by decide +kernel

def box36647_14_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram517_left.bind (run row36647Orientation.signs 3 0xa49686949864))).map Grid.toRows)
def box36647_14_gram518_run0 : Option (Grid 11) := box36647_14_gram518_run0Rows.map Grid.ofRows
theorem box36647_14_gram518_run0_eq : (box36647_14_gram517_left.bind (run row36647Orientation.signs 3 0xa49686949864)) = box36647_14_gram518_run0 := by decide +kernel

theorem box36647_14_gram518_run : box36647_14_gram517_left.bind (run row36647Orientation.signs 3 0xa49686949864) = box36647_14_gram518_run0 :=
  box36647_14_gram518_run0_eq

def box36647_14_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram518_run0 0 0 5 6 (175644028012142) false).map Grid.toRows)
def box36647_14_gram518_left : Option (Grid 11) := box36647_14_gram518_leftRows.map Grid.ofRows
theorem box36647_14_gram518_left_eq : splitChild? row36647Orientation.signs box36647_14_gram518_run0 0 0 5 6 (175644028012142) false = box36647_14_gram518_left := by decide +kernel

def box36647_14_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram518_run0 0 0 5 6 (175644028012142) true).map Grid.toRows)
def box36647_14_gram518_right : Option (Grid 11) := box36647_14_gram518_rightRows.map Grid.ofRows
theorem box36647_14_gram518_right_eq : splitChild? row36647Orientation.signs box36647_14_gram518_run0 0 0 5 6 (175644028012142) true = box36647_14_gram518_right := by decide +kernel

def box36647_14_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram518_left.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box36647_14_gram519_run0 : Option (Grid 11) := box36647_14_gram519_run0Rows.map Grid.ofRows
theorem box36647_14_gram519_run0_eq : (box36647_14_gram518_left.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_14_gram519_run0 := by decide +kernel

theorem box36647_14_gram519_run : box36647_14_gram518_left.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_14_gram519_run0 :=
  box36647_14_gram519_run0_eq

def box36647_14_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram519_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
def box36647_14_gram519_left : Option (Grid 11) := box36647_14_gram519_leftRows.map Grid.ofRows
theorem box36647_14_gram519_left_eq : splitChild? row36647Orientation.signs box36647_14_gram519_run0 0 0 4 5 (15741129565987) false = box36647_14_gram519_left := by decide +kernel

def box36647_14_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram519_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
def box36647_14_gram519_right : Option (Grid 11) := box36647_14_gram519_rightRows.map Grid.ofRows
theorem box36647_14_gram519_right_eq : splitChild? row36647Orientation.signs box36647_14_gram519_run0 0 0 4 5 (15741129565987) true = box36647_14_gram519_right := by decide +kernel

theorem box36647_14_gram565_run : box36647_14_gram517_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram517_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram517_right

def box36647_14_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram517_right 0 0 5 6 (176009099206376) false).map Grid.toRows)
def box36647_14_gram565_left : Option (Grid 11) := box36647_14_gram565_leftRows.map Grid.ofRows
theorem box36647_14_gram565_left_eq : splitChild? row36647Orientation.signs box36647_14_gram517_right 0 0 5 6 (176009099206376) false = box36647_14_gram565_left := by decide +kernel

def box36647_14_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram517_right 0 0 5 6 (176009099206376) true).map Grid.toRows)
def box36647_14_gram565_right : Option (Grid 11) := box36647_14_gram565_rightRows.map Grid.ofRows
theorem box36647_14_gram565_right_eq : splitChild? row36647Orientation.signs box36647_14_gram517_right 0 0 5 6 (176009099206376) true = box36647_14_gram565_right := by decide +kernel

theorem box36647_14_gram608_run : box36647_14_gram516_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram516_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram516_right

def box36647_14_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram516_right 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram608_left : Option (Grid 11) := box36647_14_gram608_leftRows.map Grid.ofRows
theorem box36647_14_gram608_left_eq : splitChild? row36647Orientation.signs box36647_14_gram516_right 0 0 4 6 (-176009099206376) false = box36647_14_gram608_left := by decide +kernel

def box36647_14_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram516_right 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram608_right : Option (Grid 11) := box36647_14_gram608_rightRows.map Grid.ofRows
theorem box36647_14_gram608_right_eq : splitChild? row36647Orientation.signs box36647_14_gram516_right 0 0 4 6 (-176009099206376) true = box36647_14_gram608_right := by decide +kernel

theorem box36647_14_gram647_run : box36647_14_gram349_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram349_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram349_right

def box36647_14_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram349_right 0 0 5 6 (151352488492470) false).map Grid.toRows)
def box36647_14_gram647_left : Option (Grid 11) := box36647_14_gram647_leftRows.map Grid.ofRows
theorem box36647_14_gram647_left_eq : splitChild? row36647Orientation.signs box36647_14_gram349_right 0 0 5 6 (151352488492470) false = box36647_14_gram647_left := by decide +kernel

def box36647_14_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram349_right 0 0 5 6 (151352488492470) true).map Grid.toRows)
def box36647_14_gram647_right : Option (Grid 11) := box36647_14_gram647_rightRows.map Grid.ofRows
theorem box36647_14_gram647_right_eq : splitChild? row36647Orientation.signs box36647_14_gram349_right 0 0 5 6 (151352488492470) true = box36647_14_gram647_right := by decide +kernel

theorem box36647_14_gram708_run : box36647_14_gram348_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram348_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram348_right

def box36647_14_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram348_right 0 0 4 6 (-151352488492470) false).map Grid.toRows)
def box36647_14_gram708_left : Option (Grid 11) := box36647_14_gram708_leftRows.map Grid.ofRows
theorem box36647_14_gram708_left_eq : splitChild? row36647Orientation.signs box36647_14_gram348_right 0 0 4 6 (-151352488492470) false = box36647_14_gram708_left := by decide +kernel

def box36647_14_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram348_right 0 0 4 6 (-151352488492470) true).map Grid.toRows)
def box36647_14_gram708_right : Option (Grid 11) := box36647_14_gram708_rightRows.map Grid.ofRows
theorem box36647_14_gram708_right_eq : splitChild? row36647Orientation.signs box36647_14_gram348_right 0 0 4 6 (-151352488492470) true = box36647_14_gram708_right := by decide +kernel

def box36647_14_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram708_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_14_gram709_run0 : Option (Grid 11) := box36647_14_gram709_run0Rows.map Grid.ofRows
theorem box36647_14_gram709_run0_eq : (box36647_14_gram708_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_14_gram709_run0 := by decide +kernel

theorem box36647_14_gram709_run : box36647_14_gram708_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_14_gram709_run0 :=
  box36647_14_gram709_run0_eq

def box36647_14_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram709_run0 0 0 5 6 (151352488492470) false).map Grid.toRows)
def box36647_14_gram709_left : Option (Grid 11) := box36647_14_gram709_leftRows.map Grid.ofRows
theorem box36647_14_gram709_left_eq : splitChild? row36647Orientation.signs box36647_14_gram709_run0 0 0 5 6 (151352488492470) false = box36647_14_gram709_left := by decide +kernel

def box36647_14_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram709_run0 0 0 5 6 (151352488492470) true).map Grid.toRows)
def box36647_14_gram709_right : Option (Grid 11) := box36647_14_gram709_rightRows.map Grid.ofRows
theorem box36647_14_gram709_right_eq : splitChild? row36647Orientation.signs box36647_14_gram709_run0 0 0 5 6 (151352488492470) true = box36647_14_gram709_right := by decide +kernel

theorem box36647_14_gram710_run : box36647_14_gram709_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram709_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram709_left

def box36647_14_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram709_left 0 0 4 5 (77382656350752) false).map Grid.toRows)
def box36647_14_gram710_left : Option (Grid 11) := box36647_14_gram710_leftRows.map Grid.ofRows
theorem box36647_14_gram710_left_eq : splitChild? row36647Orientation.signs box36647_14_gram709_left 0 0 4 5 (77382656350752) false = box36647_14_gram710_left := by decide +kernel

def box36647_14_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram709_left 0 0 4 5 (77382656350752) true).map Grid.toRows)
def box36647_14_gram710_right : Option (Grid 11) := box36647_14_gram710_rightRows.map Grid.ofRows
theorem box36647_14_gram710_right_eq : splitChild? row36647Orientation.signs box36647_14_gram709_left 0 0 4 5 (77382656350752) true = box36647_14_gram710_right := by decide +kernel

theorem box36647_14_gram711_run : box36647_14_gram710_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram710_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram710_left

def box36647_14_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram710_left 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram711_left : Option (Grid 11) := box36647_14_gram711_leftRows.map Grid.ofRows
theorem box36647_14_gram711_left_eq : splitChild? row36647Orientation.signs box36647_14_gram710_left 0 0 4 6 (-176009099206376) false = box36647_14_gram711_left := by decide +kernel

def box36647_14_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram710_left 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram711_right : Option (Grid 11) := box36647_14_gram711_rightRows.map Grid.ofRows
theorem box36647_14_gram711_right_eq : splitChild? row36647Orientation.signs box36647_14_gram710_left 0 0 4 6 (-176009099206376) true = box36647_14_gram711_right := by decide +kernel

def box36647_14_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram711_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_14_gram712_run0 : Option (Grid 11) := box36647_14_gram712_run0Rows.map Grid.ofRows
theorem box36647_14_gram712_run0_eq : (box36647_14_gram711_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_14_gram712_run0 := by decide +kernel

theorem box36647_14_gram712_run : box36647_14_gram711_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_14_gram712_run0 :=
  box36647_14_gram712_run0_eq

def box36647_14_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram712_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
def box36647_14_gram712_left : Option (Grid 11) := box36647_14_gram712_leftRows.map Grid.ofRows
theorem box36647_14_gram712_left_eq : splitChild? row36647Orientation.signs box36647_14_gram712_run0 0 0 5 6 (126695877778564) false = box36647_14_gram712_left := by decide +kernel

def box36647_14_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram712_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
def box36647_14_gram712_right : Option (Grid 11) := box36647_14_gram712_rightRows.map Grid.ofRows
theorem box36647_14_gram712_right_eq : splitChild? row36647Orientation.signs box36647_14_gram712_run0 0 0 5 6 (126695877778564) true = box36647_14_gram712_right := by decide +kernel

def box36647_14_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram712_left.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box36647_14_gram713_run0 : Option (Grid 11) := box36647_14_gram713_run0Rows.map Grid.ofRows
theorem box36647_14_gram713_run0_eq : (box36647_14_gram712_left.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_14_gram713_run0 := by decide +kernel

theorem box36647_14_gram713_run : box36647_14_gram712_left.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_14_gram713_run0 :=
  box36647_14_gram713_run0_eq

def box36647_14_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram713_run0 0 0 4 5 (65054350993799) false).map Grid.toRows)
def box36647_14_gram713_left : Option (Grid 11) := box36647_14_gram713_leftRows.map Grid.ofRows
theorem box36647_14_gram713_left_eq : splitChild? row36647Orientation.signs box36647_14_gram713_run0 0 0 4 5 (65054350993799) false = box36647_14_gram713_left := by decide +kernel

def box36647_14_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram713_run0 0 0 4 5 (65054350993799) true).map Grid.toRows)
def box36647_14_gram713_right : Option (Grid 11) := box36647_14_gram713_rightRows.map Grid.ofRows
theorem box36647_14_gram713_right_eq : splitChild? row36647Orientation.signs box36647_14_gram713_run0 0 0 4 5 (65054350993799) true = box36647_14_gram713_right := by decide +kernel

def box36647_14_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram712_right.bind (run row36647Orientation.signs 6 0x615285a6927621a5a2657652))).map Grid.toRows)
def box36647_14_gram750_run0 : Option (Grid 11) := box36647_14_gram750_run0Rows.map Grid.ofRows
theorem box36647_14_gram750_run0_eq : (box36647_14_gram712_right.bind (run row36647Orientation.signs 6 0x615285a6927621a5a2657652)) = box36647_14_gram750_run0 := by decide +kernel

theorem box36647_14_gram750_run : box36647_14_gram712_right.bind (run row36647Orientation.signs 6 0x615285a6927621a5a2657652) = box36647_14_gram750_run0 :=
  box36647_14_gram750_run0_eq

def box36647_14_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram750_run0 0 0 4 5 (65054350993799) false).map Grid.toRows)
def box36647_14_gram750_left : Option (Grid 11) := box36647_14_gram750_leftRows.map Grid.ofRows
theorem box36647_14_gram750_left_eq : splitChild? row36647Orientation.signs box36647_14_gram750_run0 0 0 4 5 (65054350993799) false = box36647_14_gram750_left := by decide +kernel

def box36647_14_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram750_run0 0 0 4 5 (65054350993799) true).map Grid.toRows)
def box36647_14_gram750_right : Option (Grid 11) := box36647_14_gram750_rightRows.map Grid.ofRows
theorem box36647_14_gram750_right_eq : splitChild? row36647Orientation.signs box36647_14_gram750_run0 0 0 4 5 (65054350993799) true = box36647_14_gram750_right := by decide +kernel

theorem box36647_14_gram780_run : box36647_14_gram710_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram710_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram710_right

def box36647_14_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram710_right 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram780_left : Option (Grid 11) := box36647_14_gram780_leftRows.map Grid.ofRows
theorem box36647_14_gram780_left_eq : splitChild? row36647Orientation.signs box36647_14_gram710_right 0 0 4 6 (-176009099206376) false = box36647_14_gram780_left := by decide +kernel

def box36647_14_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram710_right 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram780_right : Option (Grid 11) := box36647_14_gram780_rightRows.map Grid.ofRows
theorem box36647_14_gram780_right_eq : splitChild? row36647Orientation.signs box36647_14_gram710_right 0 0 4 6 (-176009099206376) true = box36647_14_gram780_right := by decide +kernel

def box36647_14_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram780_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_14_gram781_run0 : Option (Grid 11) := box36647_14_gram781_run0Rows.map Grid.ofRows
theorem box36647_14_gram781_run0_eq : (box36647_14_gram780_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_14_gram781_run0 := by decide +kernel

theorem box36647_14_gram781_run : box36647_14_gram780_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_14_gram781_run0 :=
  box36647_14_gram781_run0_eq

def box36647_14_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram781_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
def box36647_14_gram781_left : Option (Grid 11) := box36647_14_gram781_leftRows.map Grid.ofRows
theorem box36647_14_gram781_left_eq : splitChild? row36647Orientation.signs box36647_14_gram781_run0 0 0 5 6 (126695877778564) false = box36647_14_gram781_left := by decide +kernel

def box36647_14_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram781_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
def box36647_14_gram781_right : Option (Grid 11) := box36647_14_gram781_rightRows.map Grid.ofRows
theorem box36647_14_gram781_right_eq : splitChild? row36647Orientation.signs box36647_14_gram781_run0 0 0 5 6 (126695877778564) true = box36647_14_gram781_right := by decide +kernel

def box36647_14_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram781_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_14_gram782_run0 : Option (Grid 11) := box36647_14_gram782_run0Rows.map Grid.ofRows
theorem box36647_14_gram782_run0_eq : (box36647_14_gram781_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram782_run0 := by decide +kernel

theorem box36647_14_gram782_run : box36647_14_gram781_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram782_run0 :=
  box36647_14_gram782_run0_eq

def box36647_14_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram782_run0 0 0 4 5 (89710961707705) false).map Grid.toRows)
def box36647_14_gram782_left : Option (Grid 11) := box36647_14_gram782_leftRows.map Grid.ofRows
theorem box36647_14_gram782_left_eq : splitChild? row36647Orientation.signs box36647_14_gram782_run0 0 0 4 5 (89710961707705) false = box36647_14_gram782_left := by decide +kernel

def box36647_14_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram782_run0 0 0 4 5 (89710961707705) true).map Grid.toRows)
def box36647_14_gram782_right : Option (Grid 11) := box36647_14_gram782_rightRows.map Grid.ofRows
theorem box36647_14_gram782_right_eq : splitChild? row36647Orientation.signs box36647_14_gram782_run0 0 0 4 5 (89710961707705) true = box36647_14_gram782_right := by decide +kernel

def box36647_14_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_14_gram922_run0 : Option (Grid 11) := box36647_14_gram922_run0Rows.map Grid.ofRows
theorem box36647_14_gram922_run0_eq : (box36647_14_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_14_gram922_run0 := by decide +kernel

theorem box36647_14_gram922_run : box36647_14_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_14_gram922_run0 :=
  box36647_14_gram922_run0_eq

def box36647_14_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram922_run0 0 0 4 6 (-102039267064658) false).map Grid.toRows)
def box36647_14_gram922_left : Option (Grid 11) := box36647_14_gram922_leftRows.map Grid.ofRows
theorem box36647_14_gram922_left_eq : splitChild? row36647Orientation.signs box36647_14_gram922_run0 0 0 4 6 (-102039267064658) false = box36647_14_gram922_left := by decide +kernel

def box36647_14_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram922_run0 0 0 4 6 (-102039267064658) true).map Grid.toRows)
def box36647_14_gram922_right : Option (Grid 11) := box36647_14_gram922_rightRows.map Grid.ofRows
theorem box36647_14_gram922_right_eq : splitChild? row36647Orientation.signs box36647_14_gram922_run0 0 0 4 6 (-102039267064658) true = box36647_14_gram922_right := by decide +kernel

theorem box36647_14_gram923_run : box36647_14_gram922_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram922_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram922_left

def box36647_14_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram922_left 0 0 5 6 (102039267064658) false).map Grid.toRows)
def box36647_14_gram923_left : Option (Grid 11) := box36647_14_gram923_leftRows.map Grid.ofRows
theorem box36647_14_gram923_left_eq : splitChild? row36647Orientation.signs box36647_14_gram922_left 0 0 5 6 (102039267064658) false = box36647_14_gram923_left := by decide +kernel

def box36647_14_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram922_left 0 0 5 6 (102039267064658) true).map Grid.toRows)
def box36647_14_gram923_right : Option (Grid 11) := box36647_14_gram923_rightRows.map Grid.ofRows
theorem box36647_14_gram923_right_eq : splitChild? row36647Orientation.signs box36647_14_gram922_left 0 0 5 6 (102039267064658) true = box36647_14_gram923_right := by decide +kernel

def box36647_14_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram923_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
def box36647_14_gram924_run0 : Option (Grid 11) := box36647_14_gram924_run0Rows.map Grid.ofRows
theorem box36647_14_gram924_run0_eq : (box36647_14_gram923_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_14_gram924_run0 := by decide +kernel

theorem box36647_14_gram924_run : box36647_14_gram923_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_14_gram924_run0 :=
  box36647_14_gram924_run0_eq

def box36647_14_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram924_run0 0 0 4 5 (151352488492470) false).map Grid.toRows)
def box36647_14_gram924_left : Option (Grid 11) := box36647_14_gram924_leftRows.map Grid.ofRows
theorem box36647_14_gram924_left_eq : splitChild? row36647Orientation.signs box36647_14_gram924_run0 0 0 4 5 (151352488492470) false = box36647_14_gram924_left := by decide +kernel

def box36647_14_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram924_run0 0 0 4 5 (151352488492470) true).map Grid.toRows)
def box36647_14_gram924_right : Option (Grid 11) := box36647_14_gram924_rightRows.map Grid.ofRows
theorem box36647_14_gram924_right_eq : splitChild? row36647Orientation.signs box36647_14_gram924_run0 0 0 4 5 (151352488492470) true = box36647_14_gram924_right := by decide +kernel

def box36647_14_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram924_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_14_gram925_run0 : Option (Grid 11) := box36647_14_gram925_run0Rows.map Grid.ofRows
theorem box36647_14_gram925_run0_eq : (box36647_14_gram924_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_14_gram925_run0 := by decide +kernel

theorem box36647_14_gram925_run : box36647_14_gram924_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_14_gram925_run0 :=
  box36647_14_gram925_run0_eq

def box36647_14_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram925_run0 0 0 4 6 (-151352488492470) false).map Grid.toRows)
def box36647_14_gram925_left : Option (Grid 11) := box36647_14_gram925_leftRows.map Grid.ofRows
theorem box36647_14_gram925_left_eq : splitChild? row36647Orientation.signs box36647_14_gram925_run0 0 0 4 6 (-151352488492470) false = box36647_14_gram925_left := by decide +kernel

def box36647_14_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram925_run0 0 0 4 6 (-151352488492470) true).map Grid.toRows)
def box36647_14_gram925_right : Option (Grid 11) := box36647_14_gram925_rightRows.map Grid.ofRows
theorem box36647_14_gram925_right_eq : splitChild? row36647Orientation.signs box36647_14_gram925_run0 0 0 4 6 (-151352488492470) true = box36647_14_gram925_right := by decide +kernel

def box36647_14_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram925_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_14_gram926_run0 : Option (Grid 11) := box36647_14_gram926_run0Rows.map Grid.ofRows
theorem box36647_14_gram926_run0_eq : (box36647_14_gram925_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_14_gram926_run0 := by decide +kernel

theorem box36647_14_gram926_run : box36647_14_gram925_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_14_gram926_run0 :=
  box36647_14_gram926_run0_eq

def box36647_14_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram926_run0 0 0 5 6 (52726045636846) false).map Grid.toRows)
def box36647_14_gram926_left : Option (Grid 11) := box36647_14_gram926_leftRows.map Grid.ofRows
theorem box36647_14_gram926_left_eq : splitChild? row36647Orientation.signs box36647_14_gram926_run0 0 0 5 6 (52726045636846) false = box36647_14_gram926_left := by decide +kernel

def box36647_14_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram926_run0 0 0 5 6 (52726045636846) true).map Grid.toRows)
def box36647_14_gram926_right : Option (Grid 11) := box36647_14_gram926_rightRows.map Grid.ofRows
theorem box36647_14_gram926_right_eq : splitChild? row36647Orientation.signs box36647_14_gram926_run0 0 0 5 6 (52726045636846) true = box36647_14_gram926_right := by decide +kernel

theorem box36647_14_gram942_run : box36647_14_gram926_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram926_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram926_right

def box36647_14_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram926_right 0 0 4 5 (126695877778564) false).map Grid.toRows)
def box36647_14_gram942_left : Option (Grid 11) := box36647_14_gram942_leftRows.map Grid.ofRows
theorem box36647_14_gram942_left_eq : splitChild? row36647Orientation.signs box36647_14_gram926_right 0 0 4 5 (126695877778564) false = box36647_14_gram942_left := by decide +kernel

def box36647_14_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram926_right 0 0 4 5 (126695877778564) true).map Grid.toRows)
def box36647_14_gram942_right : Option (Grid 11) := box36647_14_gram942_rightRows.map Grid.ofRows
theorem box36647_14_gram942_right_eq : splitChild? row36647Orientation.signs box36647_14_gram926_right 0 0 4 5 (126695877778564) true = box36647_14_gram942_right := by decide +kernel

theorem box36647_14_gram943_run : box36647_14_gram942_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram942_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram942_left

def box36647_14_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram942_left 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram943_left : Option (Grid 11) := box36647_14_gram943_leftRows.map Grid.ofRows
theorem box36647_14_gram943_left_eq : splitChild? row36647Orientation.signs box36647_14_gram942_left 0 0 4 6 (-176009099206376) false = box36647_14_gram943_left := by decide +kernel

def box36647_14_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram942_left 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram943_right : Option (Grid 11) := box36647_14_gram943_rightRows.map Grid.ofRows
theorem box36647_14_gram943_right_eq : splitChild? row36647Orientation.signs box36647_14_gram942_left 0 0 4 6 (-176009099206376) true = box36647_14_gram943_right := by decide +kernel

def box36647_14_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram943_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_14_gram944_run0 : Option (Grid 11) := box36647_14_gram944_run0Rows.map Grid.ofRows
theorem box36647_14_gram944_run0_eq : (box36647_14_gram943_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_14_gram944_run0 := by decide +kernel

theorem box36647_14_gram944_run : box36647_14_gram943_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_14_gram944_run0 :=
  box36647_14_gram944_run0_eq

def box36647_14_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram944_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
def box36647_14_gram944_left : Option (Grid 11) := box36647_14_gram944_leftRows.map Grid.ofRows
theorem box36647_14_gram944_left_eq : splitChild? row36647Orientation.signs box36647_14_gram944_run0 0 0 5 6 (77382656350752) false = box36647_14_gram944_left := by decide +kernel

def box36647_14_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram944_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
def box36647_14_gram944_right : Option (Grid 11) := box36647_14_gram944_rightRows.map Grid.ofRows
theorem box36647_14_gram944_right_eq : splitChild? row36647Orientation.signs box36647_14_gram944_run0 0 0 5 6 (77382656350752) true = box36647_14_gram944_right := by decide +kernel

def box36647_14_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram944_left.bind (run row36647Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box36647_14_gram945_run0 : Option (Grid 11) := box36647_14_gram945_run0Rows.map Grid.ofRows
theorem box36647_14_gram945_run0_eq : (box36647_14_gram944_left.bind (run row36647Orientation.signs 2 0x82a6a265)) = box36647_14_gram945_run0 := by decide +kernel

theorem box36647_14_gram945_run : box36647_14_gram944_left.bind (run row36647Orientation.signs 2 0x82a6a265) = box36647_14_gram945_run0 :=
  box36647_14_gram945_run0_eq

def box36647_14_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram945_run0 0 0 4 5 (114367572421611) false).map Grid.toRows)
def box36647_14_gram945_left : Option (Grid 11) := box36647_14_gram945_leftRows.map Grid.ofRows
theorem box36647_14_gram945_left_eq : splitChild? row36647Orientation.signs box36647_14_gram945_run0 0 0 4 5 (114367572421611) false = box36647_14_gram945_left := by decide +kernel

def box36647_14_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram945_run0 0 0 4 5 (114367572421611) true).map Grid.toRows)
def box36647_14_gram945_right : Option (Grid 11) := box36647_14_gram945_rightRows.map Grid.ofRows
theorem box36647_14_gram945_right_eq : splitChild? row36647Orientation.signs box36647_14_gram945_run0 0 0 4 5 (114367572421611) true = box36647_14_gram945_right := by decide +kernel

def box36647_14_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram942_right.bind (run row36647Orientation.signs 2 0x8654a451))).map Grid.toRows)
def box36647_14_gram998_run0 : Option (Grid 11) := box36647_14_gram998_run0Rows.map Grid.ofRows
theorem box36647_14_gram998_run0_eq : (box36647_14_gram942_right.bind (run row36647Orientation.signs 2 0x8654a451)) = box36647_14_gram998_run0 := by decide +kernel

theorem box36647_14_gram998_run : box36647_14_gram942_right.bind (run row36647Orientation.signs 2 0x8654a451) = box36647_14_gram998_run0 :=
  box36647_14_gram998_run0_eq

def box36647_14_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram998_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram998_left : Option (Grid 11) := box36647_14_gram998_leftRows.map Grid.ofRows
theorem box36647_14_gram998_left_eq : splitChild? row36647Orientation.signs box36647_14_gram998_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram998_left := by decide +kernel

def box36647_14_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram998_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram998_right : Option (Grid 11) := box36647_14_gram998_rightRows.map Grid.ofRows
theorem box36647_14_gram998_right_eq : splitChild? row36647Orientation.signs box36647_14_gram998_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram998_right := by decide +kernel

def box36647_14_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram998_left.bind (run row36647Orientation.signs 4 0xa964a49698648654))).map Grid.toRows)
def box36647_14_gram999_run0 : Option (Grid 11) := box36647_14_gram999_run0Rows.map Grid.ofRows
theorem box36647_14_gram999_run0_eq : (box36647_14_gram998_left.bind (run row36647Orientation.signs 4 0xa964a49698648654)) = box36647_14_gram999_run0 := by decide +kernel

theorem box36647_14_gram999_run : box36647_14_gram998_left.bind (run row36647Orientation.signs 4 0xa964a49698648654) = box36647_14_gram999_run0 :=
  box36647_14_gram999_run0_eq

def box36647_14_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram999_run0 0 0 5 6 (77382656350752) false).map Grid.toRows)
def box36647_14_gram999_left : Option (Grid 11) := box36647_14_gram999_leftRows.map Grid.ofRows
theorem box36647_14_gram999_left_eq : splitChild? row36647Orientation.signs box36647_14_gram999_run0 0 0 5 6 (77382656350752) false = box36647_14_gram999_left := by decide +kernel

def box36647_14_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram999_run0 0 0 5 6 (77382656350752) true).map Grid.toRows)
def box36647_14_gram999_right : Option (Grid 11) := box36647_14_gram999_rightRows.map Grid.ofRows
theorem box36647_14_gram999_right_eq : splitChild? row36647Orientation.signs box36647_14_gram999_run0 0 0 5 6 (77382656350752) true = box36647_14_gram999_right := by decide +kernel

def box36647_14_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram924_right.bind (run row36647Orientation.signs 4 0x7154a45174514051))).map Grid.toRows)
def box36647_14_gram1054_run0 : Option (Grid 11) := box36647_14_gram1054_run0Rows.map Grid.ofRows
theorem box36647_14_gram1054_run0_eq : (box36647_14_gram924_right.bind (run row36647Orientation.signs 4 0x7154a45174514051)) = box36647_14_gram1054_run0 := by decide +kernel

theorem box36647_14_gram1054_run : box36647_14_gram924_right.bind (run row36647Orientation.signs 4 0x7154a45174514051) = box36647_14_gram1054_run0 :=
  box36647_14_gram1054_run0_eq

def box36647_14_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1054_run0 0 0 4 6 (-151352488492470) false).map Grid.toRows)
def box36647_14_gram1054_left : Option (Grid 11) := box36647_14_gram1054_leftRows.map Grid.ofRows
theorem box36647_14_gram1054_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1054_run0 0 0 4 6 (-151352488492470) false = box36647_14_gram1054_left := by decide +kernel

def box36647_14_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1054_run0 0 0 4 6 (-151352488492470) true).map Grid.toRows)
def box36647_14_gram1054_right : Option (Grid 11) := box36647_14_gram1054_rightRows.map Grid.ofRows
theorem box36647_14_gram1054_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1054_run0 0 0 4 6 (-151352488492470) true = box36647_14_gram1054_right := by decide +kernel

def box36647_14_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1054_left.bind (run row36647Orientation.signs 3 0x9864a49686a4))).map Grid.toRows)
def box36647_14_gram1055_run0 : Option (Grid 11) := box36647_14_gram1055_run0Rows.map Grid.ofRows
theorem box36647_14_gram1055_run0_eq : (box36647_14_gram1054_left.bind (run row36647Orientation.signs 3 0x9864a49686a4)) = box36647_14_gram1055_run0 := by decide +kernel

theorem box36647_14_gram1055_run : box36647_14_gram1054_left.bind (run row36647Orientation.signs 3 0x9864a49686a4) = box36647_14_gram1055_run0 :=
  box36647_14_gram1055_run0_eq

def box36647_14_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1055_run0 0 0 5 6 (52726045636846) false).map Grid.toRows)
def box36647_14_gram1055_left : Option (Grid 11) := box36647_14_gram1055_leftRows.map Grid.ofRows
theorem box36647_14_gram1055_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1055_run0 0 0 5 6 (52726045636846) false = box36647_14_gram1055_left := by decide +kernel

def box36647_14_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1055_run0 0 0 5 6 (52726045636846) true).map Grid.toRows)
def box36647_14_gram1055_right : Option (Grid 11) := box36647_14_gram1055_rightRows.map Grid.ofRows
theorem box36647_14_gram1055_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1055_run0 0 0 5 6 (52726045636846) true = box36647_14_gram1055_right := by decide +kernel

def box36647_14_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram923_right.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
def box36647_14_gram1093_run0 : Option (Grid 11) := box36647_14_gram1093_run0Rows.map Grid.ofRows
theorem box36647_14_gram1093_run0_eq : (box36647_14_gram923_right.bind (run row36647Orientation.signs 1 0x9276)) = box36647_14_gram1093_run0 := by decide +kernel

theorem box36647_14_gram1093_run : box36647_14_gram923_right.bind (run row36647Orientation.signs 1 0x9276) = box36647_14_gram1093_run0 :=
  box36647_14_gram1093_run0_eq

def box36647_14_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1093_run0 0 0 4 5 (151352488492470) false).map Grid.toRows)
def box36647_14_gram1093_left : Option (Grid 11) := box36647_14_gram1093_leftRows.map Grid.ofRows
theorem box36647_14_gram1093_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1093_run0 0 0 4 5 (151352488492470) false = box36647_14_gram1093_left := by decide +kernel

def box36647_14_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1093_run0 0 0 4 5 (151352488492470) true).map Grid.toRows)
def box36647_14_gram1093_right : Option (Grid 11) := box36647_14_gram1093_rightRows.map Grid.ofRows
theorem box36647_14_gram1093_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1093_run0 0 0 4 5 (151352488492470) true = box36647_14_gram1093_right := by decide +kernel

theorem box36647_14_gram1094_run : box36647_14_gram1093_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram1093_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram1093_left

def box36647_14_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1093_left 0 0 4 6 (-151352488492470) false).map Grid.toRows)
def box36647_14_gram1094_left : Option (Grid 11) := box36647_14_gram1094_leftRows.map Grid.ofRows
theorem box36647_14_gram1094_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1093_left 0 0 4 6 (-151352488492470) false = box36647_14_gram1094_left := by decide +kernel

def box36647_14_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1093_left 0 0 4 6 (-151352488492470) true).map Grid.toRows)
def box36647_14_gram1094_right : Option (Grid 11) := box36647_14_gram1094_rightRows.map Grid.ofRows
theorem box36647_14_gram1094_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1093_left 0 0 4 6 (-151352488492470) true = box36647_14_gram1094_right := by decide +kernel

def box36647_14_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1094_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_14_gram1095_run0 : Option (Grid 11) := box36647_14_gram1095_run0Rows.map Grid.ofRows
theorem box36647_14_gram1095_run0_eq : (box36647_14_gram1094_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_14_gram1095_run0 := by decide +kernel

theorem box36647_14_gram1095_run : box36647_14_gram1094_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_14_gram1095_run0 :=
  box36647_14_gram1095_run0_eq

def box36647_14_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1095_run0 0 0 5 6 (151111494861186) false).map Grid.toRows)
def box36647_14_gram1095_left : Option (Grid 11) := box36647_14_gram1095_leftRows.map Grid.ofRows
theorem box36647_14_gram1095_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1095_run0 0 0 5 6 (151111494861186) false = box36647_14_gram1095_left := by decide +kernel

def box36647_14_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1095_run0 0 0 5 6 (151111494861186) true).map Grid.toRows)
def box36647_14_gram1095_right : Option (Grid 11) := box36647_14_gram1095_rightRows.map Grid.ofRows
theorem box36647_14_gram1095_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1095_run0 0 0 5 6 (151111494861186) true = box36647_14_gram1095_right := by decide +kernel

def box36647_14_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1095_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_14_gram1096_run0 : Option (Grid 11) := box36647_14_gram1096_run0Rows.map Grid.ofRows
theorem box36647_14_gram1096_run0_eq : (box36647_14_gram1095_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram1096_run0 := by decide +kernel

theorem box36647_14_gram1096_run : box36647_14_gram1095_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram1096_run0 :=
  box36647_14_gram1096_run0_eq

def box36647_14_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1096_run0 0 0 4 5 (126695877778564) false).map Grid.toRows)
def box36647_14_gram1096_left : Option (Grid 11) := box36647_14_gram1096_leftRows.map Grid.ofRows
theorem box36647_14_gram1096_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1096_run0 0 0 4 5 (126695877778564) false = box36647_14_gram1096_left := by decide +kernel

def box36647_14_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1096_run0 0 0 4 5 (126695877778564) true).map Grid.toRows)
def box36647_14_gram1096_right : Option (Grid 11) := box36647_14_gram1096_rightRows.map Grid.ofRows
theorem box36647_14_gram1096_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1096_run0 0 0 4 5 (126695877778564) true = box36647_14_gram1096_right := by decide +kernel

def box36647_14_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1096_left.bind (run row36647Orientation.signs 2 0x8654a451))).map Grid.toRows)
def box36647_14_gram1097_run0 : Option (Grid 11) := box36647_14_gram1097_run0Rows.map Grid.ofRows
theorem box36647_14_gram1097_run0_eq : (box36647_14_gram1096_left.bind (run row36647Orientation.signs 2 0x8654a451)) = box36647_14_gram1097_run0 := by decide +kernel

theorem box36647_14_gram1097_run : box36647_14_gram1096_left.bind (run row36647Orientation.signs 2 0x8654a451) = box36647_14_gram1097_run0 :=
  box36647_14_gram1097_run0_eq

def box36647_14_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1097_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
def box36647_14_gram1097_left : Option (Grid 11) := box36647_14_gram1097_leftRows.map Grid.ofRows
theorem box36647_14_gram1097_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1097_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram1097_left := by decide +kernel

def box36647_14_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1097_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
def box36647_14_gram1097_right : Option (Grid 11) := box36647_14_gram1097_rightRows.map Grid.ofRows
theorem box36647_14_gram1097_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1097_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram1097_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
