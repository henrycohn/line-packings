module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30312 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30312_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30312Pattern row30312Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30312_11_start : Option (Grid 12) := box30312_11_startRows.map Grid.ofRows
theorem box30312_11_start_eq : (some (angleStart row30312Pattern row30312Cuts (207851678114774, 208221114021707))) = box30312_11_start := by decide +kernel

def box30312_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_start.bind (run row30312Orientation.signs 4 0xa49898a4a4986175))).map Grid.toRows)
def box30312_11_gram0_run0 : Option (Grid 12) := box30312_11_gram0_run0Rows.map Grid.ofRows
theorem box30312_11_gram0_run0_eq : (box30312_11_start.bind (run row30312Orientation.signs 4 0xa49898a4a4986175)) = box30312_11_gram0_run0 := by decide +kernel

theorem box30312_11_gram0_run : box30312_11_start.bind (run row30312Orientation.signs 4 0xa49898a4a4986175) = box30312_11_gram0_run0 :=
  box30312_11_gram0_run0_eq

def box30312_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram0_run0 0 0 1 6 (47591670428141) false).map Grid.toRows)
def box30312_11_gram0_left : Option (Grid 12) := box30312_11_gram0_leftRows.map Grid.ofRows
theorem box30312_11_gram0_left_eq : splitChild? row30312Orientation.signs box30312_11_gram0_run0 0 0 1 6 (47591670428141) false = box30312_11_gram0_left := by decide +kernel

def box30312_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram0_run0 0 0 1 6 (47591670428141) true).map Grid.toRows)
def box30312_11_gram0_right : Option (Grid 12) := box30312_11_gram0_rightRows.map Grid.ofRows
theorem box30312_11_gram0_right_eq : splitChild? row30312Orientation.signs box30312_11_gram0_run0 0 0 1 6 (47591670428141) true = box30312_11_gram0_right := by decide +kernel

theorem box30312_11_gram1_run : box30312_11_gram0_left.bind (run row30312Orientation.signs 0 0x0) = box30312_11_gram0_left :=
  run_from_zero row30312Orientation.signs 0 box30312_11_gram0_left

def box30312_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram0_left 0 0 5 11 (-113776093153320) false).map Grid.toRows)
def box30312_11_gram1_left : Option (Grid 12) := box30312_11_gram1_leftRows.map Grid.ofRows
theorem box30312_11_gram1_left_eq : splitChild? row30312Orientation.signs box30312_11_gram0_left 0 0 5 11 (-113776093153320) false = box30312_11_gram1_left := by decide +kernel

def box30312_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram0_left 0 0 5 11 (-113776093153320) true).map Grid.toRows)
def box30312_11_gram1_right : Option (Grid 12) := box30312_11_gram1_rightRows.map Grid.ofRows
theorem box30312_11_gram1_right_eq : splitChild? row30312Orientation.signs box30312_11_gram0_left 0 0 5 11 (-113776093153320) true = box30312_11_gram1_right := by decide +kernel

theorem box30312_11_gram3_run : box30312_11_gram1_right.bind (run row30312Orientation.signs 0 0x0) = box30312_11_gram1_right :=
  run_from_zero row30312Orientation.signs 0 box30312_11_gram1_right

def box30312_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram1_right 0 0 1 6 (-24288886638864) false).map Grid.toRows)
def box30312_11_gram3_left : Option (Grid 12) := box30312_11_gram3_leftRows.map Grid.ofRows
theorem box30312_11_gram3_left_eq : splitChild? row30312Orientation.signs box30312_11_gram1_right 0 0 1 6 (-24288886638864) false = box30312_11_gram3_left := by decide +kernel

def box30312_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram1_right 0 0 1 6 (-24288886638864) true).map Grid.toRows)
def box30312_11_gram3_right : Option (Grid 12) := box30312_11_gram3_rightRows.map Grid.ofRows
theorem box30312_11_gram3_right_eq : splitChild? row30312Orientation.signs box30312_11_gram1_right 0 0 1 6 (-24288886638864) true = box30312_11_gram3_right := by decide +kernel

def box30312_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram3_right.bind (run row30312Orientation.signs 1 0x6072))).map Grid.toRows)
def box30312_11_gram11_run0 : Option (Grid 12) := box30312_11_gram11_run0Rows.map Grid.ofRows
theorem box30312_11_gram11_run0_eq : (box30312_11_gram3_right.bind (run row30312Orientation.signs 1 0x6072)) = box30312_11_gram11_run0 := by decide +kernel

theorem box30312_11_gram11_run : box30312_11_gram3_right.bind (run row30312Orientation.signs 1 0x6072) = box30312_11_gram11_run0 :=
  box30312_11_gram11_run0_eq

def box30312_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram11_run0 0 0 5 6 (82544853069231) false).map Grid.toRows)
def box30312_11_gram11_left : Option (Grid 12) := box30312_11_gram11_leftRows.map Grid.ofRows
theorem box30312_11_gram11_left_eq : splitChild? row30312Orientation.signs box30312_11_gram11_run0 0 0 5 6 (82544853069231) false = box30312_11_gram11_left := by decide +kernel

def box30312_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram11_run0 0 0 5 6 (82544853069231) true).map Grid.toRows)
def box30312_11_gram11_right : Option (Grid 12) := box30312_11_gram11_rightRows.map Grid.ofRows
theorem box30312_11_gram11_right_eq : splitChild? row30312Orientation.signs box30312_11_gram11_run0 0 0 5 6 (82544853069231) true = box30312_11_gram11_right := by decide +kernel

def box30312_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram11_left.bind (run row30312Orientation.signs 1 0xa062))).map Grid.toRows)
def box30312_11_gram12_run0 : Option (Grid 12) := box30312_11_gram12_run0Rows.map Grid.ofRows
theorem box30312_11_gram12_run0_eq : (box30312_11_gram11_left.bind (run row30312Orientation.signs 1 0xa062)) = box30312_11_gram12_run0 := by decide +kernel

theorem box30312_11_gram12_run : box30312_11_gram11_left.bind (run row30312Orientation.signs 1 0xa062) = box30312_11_gram12_run0 :=
  box30312_11_gram12_run0_eq

def box30312_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram12_run0 0 0 5 11 (-69636031779209) false).map Grid.toRows)
def box30312_11_gram12_left : Option (Grid 12) := box30312_11_gram12_leftRows.map Grid.ofRows
theorem box30312_11_gram12_left_eq : splitChild? row30312Orientation.signs box30312_11_gram12_run0 0 0 5 11 (-69636031779209) false = box30312_11_gram12_left := by decide +kernel

def box30312_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram12_run0 0 0 5 11 (-69636031779209) true).map Grid.toRows)
def box30312_11_gram12_right : Option (Grid 12) := box30312_11_gram12_rightRows.map Grid.ofRows
theorem box30312_11_gram12_right_eq : splitChild? row30312Orientation.signs box30312_11_gram12_run0 0 0 5 11 (-69636031779209) true = box30312_11_gram12_right := by decide +kernel

def box30312_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_11_gram12_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
def box30312_11_gram13_run0 : Option (Grid 12) := box30312_11_gram13_run0Rows.map Grid.ofRows
theorem box30312_11_gram13_run0_eq : (box30312_11_gram12_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_11_gram13_run0 := by decide +kernel

theorem box30312_11_gram13_run : box30312_11_gram12_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_11_gram13_run0 :=
  box30312_11_gram13_run0_eq

def box30312_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram13_run0 0 0 1 6 (11651391894638) false).map Grid.toRows)
def box30312_11_gram13_left : Option (Grid 12) := box30312_11_gram13_leftRows.map Grid.ofRows
theorem box30312_11_gram13_left_eq : splitChild? row30312Orientation.signs box30312_11_gram13_run0 0 0 1 6 (11651391894638) false = box30312_11_gram13_left := by decide +kernel

def box30312_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_11_gram13_run0 0 0 1 6 (11651391894638) true).map Grid.toRows)
def box30312_11_gram13_right : Option (Grid 12) := box30312_11_gram13_rightRows.map Grid.ofRows
theorem box30312_11_gram13_right_eq : splitChild? row30312Orientation.signs box30312_11_gram13_run0 0 0 1 6 (11651391894638) true = box30312_11_gram13_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
