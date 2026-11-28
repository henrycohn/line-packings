module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box27919_0_start : Option (Grid 12) := box27919_0_startRows.map Grid.ofRows
theorem box27919_0_start_eq : (some (angleStart row27919Pattern row27919Cuts (203787883138514, 204157319045446))) = box27919_0_start := by decide +kernel

def box27919_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_start.bind (run row27919Orientation.signs 4 0x92b5b15261525021))).map Grid.toRows)
def box27919_0_gram0_run0 : Option (Grid 12) := box27919_0_gram0_run0Rows.map Grid.ofRows
theorem box27919_0_gram0_run0_eq : (box27919_0_start.bind (run row27919Orientation.signs 4 0x92b5b15261525021)) = box27919_0_gram0_run0 := by decide +kernel

theorem box27919_0_gram0_run : box27919_0_start.bind (run row27919Orientation.signs 4 0x92b5b15261525021) = box27919_0_gram0_run0 :=
  box27919_0_gram0_run0_eq

def box27919_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram0_run0 0 0 1 7 (-108883598559678) false).map Grid.toRows)
def box27919_0_gram0_left : Option (Grid 12) := box27919_0_gram0_leftRows.map Grid.ofRows
theorem box27919_0_gram0_left_eq : splitChild? row27919Orientation.signs box27919_0_gram0_run0 0 0 1 7 (-108883598559678) false = box27919_0_gram0_left := by decide +kernel

def box27919_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram0_run0 0 0 1 7 (-108883598559678) true).map Grid.toRows)
def box27919_0_gram0_right : Option (Grid 12) := box27919_0_gram0_rightRows.map Grid.ofRows
theorem box27919_0_gram0_right_eq : splitChild? row27919Orientation.signs box27919_0_gram0_run0 0 0 1 7 (-108883598559678) true = box27919_0_gram0_right := by decide +kernel

theorem box27919_0_gram24_run : box27919_0_gram0_right.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram0_right :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram0_right

def box27919_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram0_right 0 0 3 7 (108883598559678) false).map Grid.toRows)
def box27919_0_gram24_left : Option (Grid 12) := box27919_0_gram24_leftRows.map Grid.ofRows
theorem box27919_0_gram24_left_eq : splitChild? row27919Orientation.signs box27919_0_gram0_right 0 0 3 7 (108883598559678) false = box27919_0_gram24_left := by decide +kernel

def box27919_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram0_right 0 0 3 7 (108883598559678) true).map Grid.toRows)
def box27919_0_gram24_right : Option (Grid 12) := box27919_0_gram24_rightRows.map Grid.ofRows
theorem box27919_0_gram24_right_eq : splitChild? row27919Orientation.signs box27919_0_gram0_right 0 0 3 7 (108883598559678) true = box27919_0_gram24_right := by decide +kernel

theorem box27919_0_gram25_run : box27919_0_gram24_left.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram24_left :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram24_left

def box27919_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram24_left 0 0 1 7 (-61246738316794) false).map Grid.toRows)
def box27919_0_gram25_left : Option (Grid 12) := box27919_0_gram25_leftRows.map Grid.ofRows
theorem box27919_0_gram25_left_eq : splitChild? row27919Orientation.signs box27919_0_gram24_left 0 0 1 7 (-61246738316794) false = box27919_0_gram25_left := by decide +kernel

def box27919_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram24_left 0 0 1 7 (-61246738316794) true).map Grid.toRows)
def box27919_0_gram25_right : Option (Grid 12) := box27919_0_gram25_rightRows.map Grid.ofRows
theorem box27919_0_gram25_right_eq : splitChild? row27919Orientation.signs box27919_0_gram24_left 0 0 1 7 (-61246738316794) true = box27919_0_gram25_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
