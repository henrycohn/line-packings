module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27919_8_start : Option (Grid 12) := box27919_8_startRows.map Grid.ofRows
theorem box27919_8_start_eq : (some (angleStart row27919Pattern row27919Cuts (206743370393976, 207112806300908))) = box27919_8_start := by decide +kernel

def box27919_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_start.bind (run row27919Orientation.signs 3 0x92b5b095b152))).map Grid.toRows)
def box27919_8_gram0_run0 : Option (Grid 12) := box27919_8_gram0_run0Rows.map Grid.ofRows
theorem box27919_8_gram0_run0_eq : (box27919_8_start.bind (run row27919Orientation.signs 3 0x92b5b095b152)) = box27919_8_gram0_run0 := by decide +kernel

theorem box27919_8_gram0_run : box27919_8_start.bind (run row27919Orientation.signs 3 0x92b5b095b152) = box27919_8_gram0_run0 :=
  box27919_8_gram0_run0_eq

def box27919_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram0_run0 0 0 1 7 (-114671920349500) false).map Grid.toRows)
def box27919_8_gram0_left : Option (Grid 12) := box27919_8_gram0_leftRows.map Grid.ofRows
theorem box27919_8_gram0_left_eq : splitChild? row27919Orientation.signs box27919_8_gram0_run0 0 0 1 7 (-114671920349500) false = box27919_8_gram0_left := by decide +kernel

def box27919_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram0_run0 0 0 1 7 (-114671920349500) true).map Grid.toRows)
def box27919_8_gram0_right : Option (Grid 12) := box27919_8_gram0_rightRows.map Grid.ofRows
theorem box27919_8_gram0_right_eq : splitChild? row27919Orientation.signs box27919_8_gram0_run0 0 0 1 7 (-114671920349500) true = box27919_8_gram0_right := by decide +kernel

theorem box27919_8_gram20_run : box27919_8_gram0_right.bind (run row27919Orientation.signs 0 0x0) = box27919_8_gram0_right :=
  run_from_zero row27919Orientation.signs 0 box27919_8_gram0_right

def box27919_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram0_right 0 0 3 7 (114671920349500) false).map Grid.toRows)
def box27919_8_gram20_left : Option (Grid 12) := box27919_8_gram20_leftRows.map Grid.ofRows
theorem box27919_8_gram20_left_eq : splitChild? row27919Orientation.signs box27919_8_gram0_right 0 0 3 7 (114671920349500) false = box27919_8_gram20_left := by decide +kernel

def box27919_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram0_right 0 0 3 7 (114671920349500) true).map Grid.toRows)
def box27919_8_gram20_right : Option (Grid 12) := box27919_8_gram20_rightRows.map Grid.ofRows
theorem box27919_8_gram20_right_eq : splitChild? row27919Orientation.signs box27919_8_gram0_right 0 0 3 7 (114671920349500) true = box27919_8_gram20_right := by decide +kernel

theorem box27919_8_gram21_run : box27919_8_gram20_left.bind (run row27919Orientation.signs 0 0x0) = box27919_8_gram20_left :=
  run_from_zero row27919Orientation.signs 0 box27919_8_gram20_left

def box27919_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram20_left 0 0 1 7 (-68451477373796) false).map Grid.toRows)
def box27919_8_gram21_left : Option (Grid 12) := box27919_8_gram21_leftRows.map Grid.ofRows
theorem box27919_8_gram21_left_eq : splitChild? row27919Orientation.signs box27919_8_gram20_left 0 0 1 7 (-68451477373796) false = box27919_8_gram21_left := by decide +kernel

def box27919_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram20_left 0 0 1 7 (-68451477373796) true).map Grid.toRows)
def box27919_8_gram21_right : Option (Grid 12) := box27919_8_gram21_rightRows.map Grid.ofRows
theorem box27919_8_gram21_right_eq : splitChild? row27919Orientation.signs box27919_8_gram20_left 0 0 1 7 (-68451477373796) true = box27919_8_gram21_right := by decide +kernel

def box27919_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram21_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
def box27919_8_gram22_run0 : Option (Grid 12) := box27919_8_gram22_run0Rows.map Grid.ofRows
theorem box27919_8_gram22_run0_eq : (box27919_8_gram21_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_8_gram22_run0 := by decide +kernel

theorem box27919_8_gram22_run : box27919_8_gram21_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_8_gram22_run0 :=
  box27919_8_gram22_run0_eq

def box27919_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram22_run0 0 0 3 7 (68451477373796) false).map Grid.toRows)
def box27919_8_gram22_left : Option (Grid 12) := box27919_8_gram22_leftRows.map Grid.ofRows
theorem box27919_8_gram22_left_eq : splitChild? row27919Orientation.signs box27919_8_gram22_run0 0 0 3 7 (68451477373796) false = box27919_8_gram22_left := by decide +kernel

def box27919_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram22_run0 0 0 3 7 (68451477373796) true).map Grid.toRows)
def box27919_8_gram22_right : Option (Grid 12) := box27919_8_gram22_rightRows.map Grid.ofRows
theorem box27919_8_gram22_right_eq : splitChild? row27919Orientation.signs box27919_8_gram22_run0 0 0 3 7 (68451477373796) true = box27919_8_gram22_right := by decide +kernel

def box27919_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_8_gram22_left.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
def box27919_8_gram23_run0 : Option (Grid 12) := box27919_8_gram23_run0Rows.map Grid.ofRows
theorem box27919_8_gram23_run0_eq : (box27919_8_gram22_left.bind (run row27919Orientation.signs 1 0x9783)) = box27919_8_gram23_run0 := by decide +kernel

theorem box27919_8_gram23_run : box27919_8_gram22_left.bind (run row27919Orientation.signs 1 0x9783) = box27919_8_gram23_run0 :=
  box27919_8_gram23_run0_eq

def box27919_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram23_run0 0 0 1 7 (-91561698861648) false).map Grid.toRows)
def box27919_8_gram23_left : Option (Grid 12) := box27919_8_gram23_leftRows.map Grid.ofRows
theorem box27919_8_gram23_left_eq : splitChild? row27919Orientation.signs box27919_8_gram23_run0 0 0 1 7 (-91561698861648) false = box27919_8_gram23_left := by decide +kernel

def box27919_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram23_run0 0 0 1 7 (-91561698861648) true).map Grid.toRows)
def box27919_8_gram23_right : Option (Grid 12) := box27919_8_gram23_rightRows.map Grid.ofRows
theorem box27919_8_gram23_right_eq : splitChild? row27919Orientation.signs box27919_8_gram23_run0 0 0 1 7 (-91561698861648) true = box27919_8_gram23_right := by decide +kernel

theorem box27919_8_gram78_run : box27919_8_gram22_right.bind (run row27919Orientation.signs 0 0x0) = box27919_8_gram22_right :=
  run_from_zero row27919Orientation.signs 0 box27919_8_gram22_right

def box27919_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram22_right 0 0 1 7 (-91561698861648) false).map Grid.toRows)
def box27919_8_gram78_left : Option (Grid 12) := box27919_8_gram78_leftRows.map Grid.ofRows
theorem box27919_8_gram78_left_eq : splitChild? row27919Orientation.signs box27919_8_gram22_right 0 0 1 7 (-91561698861648) false = box27919_8_gram78_left := by decide +kernel

def box27919_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_8_gram22_right 0 0 1 7 (-91561698861648) true).map Grid.toRows)
def box27919_8_gram78_right : Option (Grid 12) := box27919_8_gram78_rightRows.map Grid.ofRows
theorem box27919_8_gram78_right_eq : splitChild? row27919Orientation.signs box27919_8_gram22_right 0 0 1 7 (-91561698861648) true = box27919_8_gram78_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
