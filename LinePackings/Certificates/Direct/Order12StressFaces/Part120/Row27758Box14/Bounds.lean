module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27758 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27758_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27758Pattern row27758Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27758_14_start : Option (Grid 12) := box27758_14_startRows.map Grid.ofRows
theorem box27758_14_start_eq : (some (angleStart row27758Pattern row27758Cuts (208959985835573, 209329421742506))) = box27758_14_start := by decide +kernel

def box27758_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_14_start.bind (run row27758Orientation.signs 4 0xb398978485319140))).map Grid.toRows)
def box27758_14_gram0_run0 : Option (Grid 12) := box27758_14_gram0_run0Rows.map Grid.ofRows
theorem box27758_14_gram0_run0_eq : (box27758_14_start.bind (run row27758Orientation.signs 4 0xb398978485319140)) = box27758_14_gram0_run0 := by decide +kernel

theorem box27758_14_gram0_run : box27758_14_start.bind (run row27758Orientation.signs 4 0xb398978485319140) = box27758_14_gram0_run0 :=
  box27758_14_gram0_run0_eq

def box27758_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram0_run0 0 0 4 6 (-121023470286590) false).map Grid.toRows)
def box27758_14_gram0_left : Option (Grid 12) := box27758_14_gram0_leftRows.map Grid.ofRows
theorem box27758_14_gram0_left_eq : splitChild? row27758Orientation.signs box27758_14_gram0_run0 0 0 4 6 (-121023470286590) false = box27758_14_gram0_left := by decide +kernel

def box27758_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram0_run0 0 0 4 6 (-121023470286590) true).map Grid.toRows)
def box27758_14_gram0_right : Option (Grid 12) := box27758_14_gram0_rightRows.map Grid.ofRows
theorem box27758_14_gram0_right_eq : splitChild? row27758Orientation.signs box27758_14_gram0_run0 0 0 4 6 (-121023470286590) true = box27758_14_gram0_right := by decide +kernel

theorem box27758_14_gram1_run : box27758_14_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram0_left

def box27758_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram0_left 0 0 1 9 (133202044065256) false).map Grid.toRows)
def box27758_14_gram1_left : Option (Grid 12) := box27758_14_gram1_leftRows.map Grid.ofRows
theorem box27758_14_gram1_left_eq : splitChild? row27758Orientation.signs box27758_14_gram0_left 0 0 1 9 (133202044065256) false = box27758_14_gram1_left := by decide +kernel

def box27758_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram0_left 0 0 1 9 (133202044065256) true).map Grid.toRows)
def box27758_14_gram1_right : Option (Grid 12) := box27758_14_gram1_rightRows.map Grid.ofRows
theorem box27758_14_gram1_right_eq : splitChild? row27758Orientation.signs box27758_14_gram0_left 0 0 1 9 (133202044065256) true = box27758_14_gram1_right := by decide +kernel

theorem box27758_14_gram40_run : box27758_14_gram0_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram0_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram0_right

def box27758_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram0_right 0 0 1 9 (133202044065256) false).map Grid.toRows)
def box27758_14_gram40_left : Option (Grid 12) := box27758_14_gram40_leftRows.map Grid.ofRows
theorem box27758_14_gram40_left_eq : splitChild? row27758Orientation.signs box27758_14_gram0_right 0 0 1 9 (133202044065256) false = box27758_14_gram40_left := by decide +kernel

def box27758_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram0_right 0 0 1 9 (133202044065256) true).map Grid.toRows)
def box27758_14_gram40_right : Option (Grid 12) := box27758_14_gram40_rightRows.map Grid.ofRows
theorem box27758_14_gram40_right_eq : splitChild? row27758Orientation.signs box27758_14_gram0_right 0 0 1 9 (133202044065256) true = box27758_14_gram40_right := by decide +kernel

theorem box27758_14_gram41_run : box27758_14_gram40_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram40_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram40_left

def box27758_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram40_left 0 0 4 6 (-76870494558632) false).map Grid.toRows)
def box27758_14_gram41_left : Option (Grid 12) := box27758_14_gram41_leftRows.map Grid.ofRows
theorem box27758_14_gram41_left_eq : splitChild? row27758Orientation.signs box27758_14_gram40_left 0 0 4 6 (-76870494558632) false = box27758_14_gram41_left := by decide +kernel

def box27758_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram40_left 0 0 4 6 (-76870494558632) true).map Grid.toRows)
def box27758_14_gram41_right : Option (Grid 12) := box27758_14_gram41_rightRows.map Grid.ofRows
theorem box27758_14_gram41_right_eq : splitChild? row27758Orientation.signs box27758_14_gram40_left 0 0 4 6 (-76870494558632) true = box27758_14_gram41_right := by decide +kernel

theorem box27758_14_gram65_run : box27758_14_gram41_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram41_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram41_right

def box27758_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram41_right 0 0 1 9 (95138355226631) false).map Grid.toRows)
def box27758_14_gram65_left : Option (Grid 12) := box27758_14_gram65_leftRows.map Grid.ofRows
theorem box27758_14_gram65_left_eq : splitChild? row27758Orientation.signs box27758_14_gram41_right 0 0 1 9 (95138355226631) false = box27758_14_gram65_left := by decide +kernel

def box27758_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram41_right 0 0 1 9 (95138355226631) true).map Grid.toRows)
def box27758_14_gram65_right : Option (Grid 12) := box27758_14_gram65_rightRows.map Grid.ofRows
theorem box27758_14_gram65_right_eq : splitChild? row27758Orientation.signs box27758_14_gram41_right 0 0 1 9 (95138355226631) true = box27758_14_gram65_right := by decide +kernel

theorem box27758_14_gram102_run : box27758_14_gram40_right.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram40_right :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram40_right

def box27758_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram40_right 0 0 4 6 (-76870494558632) false).map Grid.toRows)
def box27758_14_gram102_left : Option (Grid 12) := box27758_14_gram102_leftRows.map Grid.ofRows
theorem box27758_14_gram102_left_eq : splitChild? row27758Orientation.signs box27758_14_gram40_right 0 0 4 6 (-76870494558632) false = box27758_14_gram102_left := by decide +kernel

def box27758_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram40_right 0 0 4 6 (-76870494558632) true).map Grid.toRows)
def box27758_14_gram102_right : Option (Grid 12) := box27758_14_gram102_rightRows.map Grid.ofRows
theorem box27758_14_gram102_right_eq : splitChild? row27758Orientation.signs box27758_14_gram40_right 0 0 4 6 (-76870494558632) true = box27758_14_gram102_right := by decide +kernel

theorem box27758_14_gram103_run : box27758_14_gram102_left.bind (run row27758Orientation.signs 0 0x0) = box27758_14_gram102_left :=
  run_from_zero row27758Orientation.signs 0 box27758_14_gram102_left

def box27758_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram102_left 0 0 1 9 (171265732903881) false).map Grid.toRows)
def box27758_14_gram103_left : Option (Grid 12) := box27758_14_gram103_leftRows.map Grid.ofRows
theorem box27758_14_gram103_left_eq : splitChild? row27758Orientation.signs box27758_14_gram102_left 0 0 1 9 (171265732903881) false = box27758_14_gram103_left := by decide +kernel

def box27758_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_14_gram102_left 0 0 1 9 (171265732903881) true).map Grid.toRows)
def box27758_14_gram103_right : Option (Grid 12) := box27758_14_gram103_rightRows.map Grid.ofRows
theorem box27758_14_gram103_right_eq : splitChild? row27758Orientation.signs box27758_14_gram102_left 0 0 1 9 (171265732903881) true = box27758_14_gram103_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
