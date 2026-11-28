module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27758 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27758_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27758Pattern row27758Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27758_8_start : Option (Grid 12) := box27758_8_startRows.map Grid.ofRows
theorem box27758_8_start_eq : (some (angleStart row27758Pattern row27758Cuts (206743370393976, 207112806300908))) = box27758_8_start := by decide +kernel

def box27758_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_start.bind (run row27758Orientation.signs 3 0xb39891538531))).map Grid.toRows)
def box27758_8_gram0_run0 : Option (Grid 12) := box27758_8_gram0_run0Rows.map Grid.ofRows
theorem box27758_8_gram0_run0_eq : (box27758_8_start.bind (run row27758Orientation.signs 3 0xb39891538531)) = box27758_8_gram0_run0 := by decide +kernel

theorem box27758_8_gram0_run : box27758_8_start.bind (run row27758Orientation.signs 3 0xb39891538531) = box27758_8_gram0_run0 :=
  box27758_8_gram0_run0_eq

def box27758_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram0_run0 0 0 4 6 (-116833522949415) false).map Grid.toRows)
def box27758_8_gram0_left : Option (Grid 12) := box27758_8_gram0_leftRows.map Grid.ofRows
theorem box27758_8_gram0_left_eq : splitChild? row27758Orientation.signs box27758_8_gram0_run0 0 0 4 6 (-116833522949415) false = box27758_8_gram0_left := by decide +kernel

def box27758_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram0_run0 0 0 4 6 (-116833522949415) true).map Grid.toRows)
def box27758_8_gram0_right : Option (Grid 12) := box27758_8_gram0_rightRows.map Grid.ofRows
theorem box27758_8_gram0_right_eq : splitChild? row27758Orientation.signs box27758_8_gram0_run0 0 0 4 6 (-116833522949415) true = box27758_8_gram0_right := by decide +kernel

theorem box27758_8_gram28_run : box27758_8_gram0_right.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram0_right :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram0_right

def box27758_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram0_right 0 0 1 9 (129366020148848) false).map Grid.toRows)
def box27758_8_gram28_left : Option (Grid 12) := box27758_8_gram28_leftRows.map Grid.ofRows
theorem box27758_8_gram28_left_eq : splitChild? row27758Orientation.signs box27758_8_gram0_right 0 0 1 9 (129366020148848) false = box27758_8_gram28_left := by decide +kernel

def box27758_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram0_right 0 0 1 9 (129366020148848) true).map Grid.toRows)
def box27758_8_gram28_right : Option (Grid 12) := box27758_8_gram28_rightRows.map Grid.ofRows
theorem box27758_8_gram28_right_eq : splitChild? row27758Orientation.signs box27758_8_gram0_right 0 0 1 9 (129366020148848) true = box27758_8_gram28_right := by decide +kernel

theorem box27758_8_gram29_run : box27758_8_gram28_left.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram28_left :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram28_left

def box27758_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram28_left 0 0 4 6 (-71693881273669) false).map Grid.toRows)
def box27758_8_gram29_left : Option (Grid 12) := box27758_8_gram29_leftRows.map Grid.ofRows
theorem box27758_8_gram29_left_eq : splitChild? row27758Orientation.signs box27758_8_gram28_left 0 0 4 6 (-71693881273669) false = box27758_8_gram29_left := by decide +kernel

def box27758_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram28_left 0 0 4 6 (-71693881273669) true).map Grid.toRows)
def box27758_8_gram29_right : Option (Grid 12) := box27758_8_gram29_rightRows.map Grid.ofRows
theorem box27758_8_gram29_right_eq : splitChild? row27758Orientation.signs box27758_8_gram28_left 0 0 4 6 (-71693881273669) true = box27758_8_gram29_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
