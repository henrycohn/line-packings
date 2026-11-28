module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30312 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30312_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30312Pattern row30312Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box30312_10_start : Option (Grid 12) := box30312_10_startRows.map Grid.ofRows
theorem box30312_10_start_eq : (some (angleStart row30312Pattern row30312Cuts (207482242207841, 207851678114774))) = box30312_10_start := by decide +kernel

def box30312_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_10_start.bind (run row30312Orientation.signs 7 0xa49898a46120a498617565726072))).map Grid.toRows)
def box30312_10_gram0_run0 : Option (Grid 12) := box30312_10_gram0_run0Rows.map Grid.ofRows
theorem box30312_10_gram0_run0_eq : (box30312_10_start.bind (run row30312Orientation.signs 7 0xa49898a46120a498617565726072)) = box30312_10_gram0_run0 := by decide +kernel

theorem box30312_10_gram0_run : box30312_10_start.bind (run row30312Orientation.signs 7 0xa49898a46120a498617565726072) = box30312_10_gram0_run0 :=
  box30312_10_gram0_run0_eq

def box30312_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram0_run0 0 0 1 6 (47738156232960) false).map Grid.toRows)
def box30312_10_gram0_left : Option (Grid 12) := box30312_10_gram0_leftRows.map Grid.ofRows
theorem box30312_10_gram0_left_eq : splitChild? row30312Orientation.signs box30312_10_gram0_run0 0 0 1 6 (47738156232960) false = box30312_10_gram0_left := by decide +kernel

def box30312_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram0_run0 0 0 1 6 (47738156232960) true).map Grid.toRows)
def box30312_10_gram0_right : Option (Grid 12) := box30312_10_gram0_rightRows.map Grid.ofRows
theorem box30312_10_gram0_right_eq : splitChild? row30312Orientation.signs box30312_10_gram0_run0 0 0 1 6 (47738156232960) true = box30312_10_gram0_right := by decide +kernel

theorem box30312_10_gram1_run : box30312_10_gram0_left.bind (run row30312Orientation.signs 0 0x0) = box30312_10_gram0_left :=
  run_from_zero row30312Orientation.signs 0 box30312_10_gram0_left

def box30312_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram0_left 0 0 5 11 (-113685203772149) false).map Grid.toRows)
def box30312_10_gram1_left : Option (Grid 12) := box30312_10_gram1_leftRows.map Grid.ofRows
theorem box30312_10_gram1_left_eq : splitChild? row30312Orientation.signs box30312_10_gram0_left 0 0 5 11 (-113685203772149) false = box30312_10_gram1_left := by decide +kernel

def box30312_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram0_left 0 0 5 11 (-113685203772149) true).map Grid.toRows)
def box30312_10_gram1_right : Option (Grid 12) := box30312_10_gram1_rightRows.map Grid.ofRows
theorem box30312_10_gram1_right_eq : splitChild? row30312Orientation.signs box30312_10_gram0_left 0 0 5 11 (-113685203772149) true = box30312_10_gram1_right := by decide +kernel

theorem box30312_10_gram3_run : box30312_10_gram1_right.bind (run row30312Orientation.signs 0 0x0) = box30312_10_gram1_right :=
  run_from_zero row30312Orientation.signs 0 box30312_10_gram1_right

def box30312_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram1_right 0 0 1 6 (-25532274610593) false).map Grid.toRows)
def box30312_10_gram3_left : Option (Grid 12) := box30312_10_gram3_leftRows.map Grid.ofRows
theorem box30312_10_gram3_left_eq : splitChild? row30312Orientation.signs box30312_10_gram1_right 0 0 1 6 (-25532274610593) false = box30312_10_gram3_left := by decide +kernel

def box30312_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram1_right 0 0 1 6 (-25532274610593) true).map Grid.toRows)
def box30312_10_gram3_right : Option (Grid 12) := box30312_10_gram3_rightRows.map Grid.ofRows
theorem box30312_10_gram3_right_eq : splitChild? row30312Orientation.signs box30312_10_gram1_right 0 0 1 6 (-25532274610593) true = box30312_10_gram3_right := by decide +kernel

theorem box30312_10_gram13_run : box30312_10_gram3_right.bind (run row30312Orientation.signs 0 0x0) = box30312_10_gram3_right :=
  run_from_zero row30312Orientation.signs 0 box30312_10_gram3_right

def box30312_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram3_right 0 0 5 6 (82427964944868) false).map Grid.toRows)
def box30312_10_gram13_left : Option (Grid 12) := box30312_10_gram13_leftRows.map Grid.ofRows
theorem box30312_10_gram13_left_eq : splitChild? row30312Orientation.signs box30312_10_gram3_right 0 0 5 6 (82427964944868) false = box30312_10_gram13_left := by decide +kernel

def box30312_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_10_gram3_right 0 0 5 6 (82427964944868) true).map Grid.toRows)
def box30312_10_gram13_right : Option (Grid 12) := box30312_10_gram13_rightRows.map Grid.ofRows
theorem box30312_10_gram13_right_eq : splitChild? row30312Orientation.signs box30312_10_gram3_right 0 0 5 6 (82427964944868) true = box30312_10_gram13_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
