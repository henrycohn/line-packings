module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27758 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27758_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27758Pattern row27758Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box27758_6_start : Option (Grid 12) := box27758_6_startRows.map Grid.ofRows
theorem box27758_6_start_eq : (some (angleStart row27758Pattern row27758Cuts (206004498580110, 206373934487043))) = box27758_6_start := by decide +kernel

def box27758_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_6_start.bind (run row27758Orientation.signs 3 0xb39891538531))).map Grid.toRows)
def box27758_6_gram0_run0 : Option (Grid 12) := box27758_6_gram0_run0Rows.map Grid.ofRows
theorem box27758_6_gram0_run0_eq : (box27758_6_start.bind (run row27758Orientation.signs 3 0xb39891538531)) = box27758_6_gram0_run0 := by decide +kernel

theorem box27758_6_gram0_run : box27758_6_start.bind (run row27758Orientation.signs 3 0xb39891538531) = box27758_6_gram0_run0 :=
  box27758_6_gram0_run0_eq

def box27758_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram0_run0 0 0 4 6 (-115447380884958) false).map Grid.toRows)
def box27758_6_gram0_left : Option (Grid 12) := box27758_6_gram0_leftRows.map Grid.ofRows
theorem box27758_6_gram0_left_eq : splitChild? row27758Orientation.signs box27758_6_gram0_run0 0 0 4 6 (-115447380884958) false = box27758_6_gram0_left := by decide +kernel

def box27758_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram0_run0 0 0 4 6 (-115447380884958) true).map Grid.toRows)
def box27758_6_gram0_right : Option (Grid 12) := box27758_6_gram0_rightRows.map Grid.ofRows
theorem box27758_6_gram0_right_eq : splitChild? row27758Orientation.signs box27758_6_gram0_run0 0 0 4 6 (-115447380884958) true = box27758_6_gram0_right := by decide +kernel

theorem box27758_6_gram22_run : box27758_6_gram0_right.bind (run row27758Orientation.signs 0 0x0) = box27758_6_gram0_right :=
  run_from_zero row27758Orientation.signs 0 box27758_6_gram0_right

def box27758_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram0_right 0 0 1 9 (128094201590957) false).map Grid.toRows)
def box27758_6_gram22_left : Option (Grid 12) := box27758_6_gram22_leftRows.map Grid.ofRows
theorem box27758_6_gram22_left_eq : splitChild? row27758Orientation.signs box27758_6_gram0_right 0 0 1 9 (128094201590957) false = box27758_6_gram22_left := by decide +kernel

def box27758_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_6_gram0_right 0 0 1 9 (128094201590957) true).map Grid.toRows)
def box27758_6_gram22_right : Option (Grid 12) := box27758_6_gram22_rightRows.map Grid.ofRows
theorem box27758_6_gram22_right_eq : splitChild? row27758Orientation.signs box27758_6_gram0_right 0 0 1 9 (128094201590957) true = box27758_6_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
