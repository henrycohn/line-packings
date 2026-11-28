module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11434_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box11434_15_start : Option (Grid 12) := box11434_15_startRows.map Grid.ofRows
theorem box11434_15_start_eq : (some (angleStart row11434Pattern row11434Cuts (209329421742506, 209698857649439))) = box11434_15_start := by decide +kernel

def box11434_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_start.bind (run row11434Orientation.signs 7 0x213032707032327086baa9b86072))).map Grid.toRows)
def box11434_15_gram0_run0 : Option (Grid 12) := box11434_15_gram0_run0Rows.map Grid.ofRows
theorem box11434_15_gram0_run0_eq : (box11434_15_start.bind (run row11434Orientation.signs 7 0x213032707032327086baa9b86072)) = box11434_15_gram0_run0 := by decide +kernel

theorem box11434_15_gram0_run : box11434_15_start.bind (run row11434Orientation.signs 7 0x213032707032327086baa9b86072) = box11434_15_gram0_run0 :=
  box11434_15_gram0_run0_eq

def box11434_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram0_run0 0 0 5 6 (111479525621294) false).map Grid.toRows)
def box11434_15_gram0_left : Option (Grid 12) := box11434_15_gram0_leftRows.map Grid.ofRows
theorem box11434_15_gram0_left_eq : splitChild? row11434Orientation.signs box11434_15_gram0_run0 0 0 5 6 (111479525621294) false = box11434_15_gram0_left := by decide +kernel

def box11434_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram0_run0 0 0 5 6 (111479525621294) true).map Grid.toRows)
def box11434_15_gram0_right : Option (Grid 12) := box11434_15_gram0_rightRows.map Grid.ofRows
theorem box11434_15_gram0_right_eq : splitChild? row11434Orientation.signs box11434_15_gram0_run0 0 0 5 6 (111479525621294) true = box11434_15_gram0_right := by decide +kernel

def box11434_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_15_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265))).map Grid.toRows)
def box11434_15_gram1_run0 : Option (Grid 12) := box11434_15_gram1_run0Rows.map Grid.ofRows
theorem box11434_15_gram1_run0_eq : (box11434_15_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265)) = box11434_15_gram1_run0 := by decide +kernel

theorem box11434_15_gram1_run : box11434_15_gram0_left.bind (run row11434Orientation.signs 2 0x82a6a265) = box11434_15_gram1_run0 :=
  box11434_15_gram1_run0_eq

def box11434_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram1_run0 0 0 5 9 (99256973076574) false).map Grid.toRows)
def box11434_15_gram1_left : Option (Grid 12) := box11434_15_gram1_leftRows.map Grid.ofRows
theorem box11434_15_gram1_left_eq : splitChild? row11434Orientation.signs box11434_15_gram1_run0 0 0 5 9 (99256973076574) false = box11434_15_gram1_left := by decide +kernel

def box11434_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram1_run0 0 0 5 9 (99256973076574) true).map Grid.toRows)
def box11434_15_gram1_right : Option (Grid 12) := box11434_15_gram1_rightRows.map Grid.ofRows
theorem box11434_15_gram1_right_eq : splitChild? row11434Orientation.signs box11434_15_gram1_run0 0 0 5 9 (99256973076574) true = box11434_15_gram1_right := by decide +kernel

theorem box11434_15_gram2_run : box11434_15_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_15_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_15_gram1_left

def box11434_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram1_left 0 0 5 6 (70677948787448) false).map Grid.toRows)
def box11434_15_gram2_left : Option (Grid 12) := box11434_15_gram2_leftRows.map Grid.ofRows
theorem box11434_15_gram2_left_eq : splitChild? row11434Orientation.signs box11434_15_gram1_left 0 0 5 6 (70677948787448) false = box11434_15_gram2_left := by decide +kernel

def box11434_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram1_left 0 0 5 6 (70677948787448) true).map Grid.toRows)
def box11434_15_gram2_right : Option (Grid 12) := box11434_15_gram2_rightRows.map Grid.ofRows
theorem box11434_15_gram2_right_eq : splitChild? row11434Orientation.signs box11434_15_gram1_left 0 0 5 6 (70677948787448) true = box11434_15_gram2_right := by decide +kernel

theorem box11434_15_gram4_run : box11434_15_gram2_right.bind (run row11434Orientation.signs 0 0x0) = box11434_15_gram2_right :=
  run_from_zero row11434Orientation.signs 0 box11434_15_gram2_right

def box11434_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram2_right 0 0 5 9 (64566672515088) false).map Grid.toRows)
def box11434_15_gram4_left : Option (Grid 12) := box11434_15_gram4_leftRows.map Grid.ofRows
theorem box11434_15_gram4_left_eq : splitChild? row11434Orientation.signs box11434_15_gram2_right 0 0 5 9 (64566672515088) false = box11434_15_gram4_left := by decide +kernel

def box11434_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_15_gram2_right 0 0 5 9 (64566672515088) true).map Grid.toRows)
def box11434_15_gram4_right : Option (Grid 12) := box11434_15_gram4_rightRows.map Grid.ofRows
theorem box11434_15_gram4_right_eq : splitChild? row11434Orientation.signs box11434_15_gram2_right 0 0 5 9 (64566672515088) true = box11434_15_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
