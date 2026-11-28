module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27929_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27929_14_start : Option (Grid 12) := box27929_14_startRows.map Grid.ofRows
theorem box27929_14_start_eq : (some (angleStart row27929Pattern row27929Cuts (209329421742506, 209698857649439))) = box27929_14_start := by decide +kernel

def box27929_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_start.bind (run row27929Orientation.signs 4 0xa784756370926481))).map Grid.toRows)
def box27929_14_gram0_run0 : Option (Grid 12) := box27929_14_gram0_run0Rows.map Grid.ofRows
theorem box27929_14_gram0_run0_eq : (box27929_14_start.bind (run row27929Orientation.signs 4 0xa784756370926481)) = box27929_14_gram0_run0 := by decide +kernel

theorem box27929_14_gram0_run : box27929_14_start.bind (run row27929Orientation.signs 4 0xa784756370926481) = box27929_14_gram0_run0 :=
  box27929_14_gram0_run0_eq

def box27929_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram0_run0 0 0 3 7 (121726370613165) false).map Grid.toRows)
def box27929_14_gram0_left : Option (Grid 12) := box27929_14_gram0_leftRows.map Grid.ofRows
theorem box27929_14_gram0_left_eq : splitChild? row27929Orientation.signs box27929_14_gram0_run0 0 0 3 7 (121726370613165) false = box27929_14_gram0_left := by decide +kernel

def box27929_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram0_run0 0 0 3 7 (121726370613165) true).map Grid.toRows)
def box27929_14_gram0_right : Option (Grid 12) := box27929_14_gram0_rightRows.map Grid.ofRows
theorem box27929_14_gram0_right_eq : splitChild? row27929Orientation.signs box27929_14_gram0_run0 0 0 3 7 (121726370613165) true = box27929_14_gram0_right := by decide +kernel

theorem box27929_14_gram1_run : box27929_14_gram0_left.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram0_left :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram0_left

def box27929_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram0_left 0 0 0 7 (105190711801481) false).map Grid.toRows)
def box27929_14_gram1_left : Option (Grid 12) := box27929_14_gram1_leftRows.map Grid.ofRows
theorem box27929_14_gram1_left_eq : splitChild? row27929Orientation.signs box27929_14_gram0_left 0 0 0 7 (105190711801481) false = box27929_14_gram1_left := by decide +kernel

def box27929_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram0_left 0 0 0 7 (105190711801481) true).map Grid.toRows)
def box27929_14_gram1_right : Option (Grid 12) := box27929_14_gram1_rightRows.map Grid.ofRows
theorem box27929_14_gram1_right_eq : splitChild? row27929Orientation.signs box27929_14_gram0_left 0 0 0 7 (105190711801481) true = box27929_14_gram1_right := by decide +kernel

theorem box27929_14_gram35_run : box27929_14_gram1_right.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram1_right :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram1_right

def box27929_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram1_right 0 0 3 7 (77740127095028) false).map Grid.toRows)
def box27929_14_gram35_left : Option (Grid 12) := box27929_14_gram35_leftRows.map Grid.ofRows
theorem box27929_14_gram35_left_eq : splitChild? row27929Orientation.signs box27929_14_gram1_right 0 0 3 7 (77740127095028) false = box27929_14_gram35_left := by decide +kernel

def box27929_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram1_right 0 0 3 7 (77740127095028) true).map Grid.toRows)
def box27929_14_gram35_right : Option (Grid 12) := box27929_14_gram35_rightRows.map Grid.ofRows
theorem box27929_14_gram35_right_eq : splitChild? row27929Orientation.signs box27929_14_gram1_right 0 0 3 7 (77740127095028) true = box27929_14_gram35_right := by decide +kernel

def box27929_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram35_left.bind (run row27929Orientation.signs 3 0x9175957375b3))).map Grid.toRows)
def box27929_14_gram36_run0 : Option (Grid 12) := box27929_14_gram36_run0Rows.map Grid.ofRows
theorem box27929_14_gram36_run0_eq : (box27929_14_gram35_left.bind (run row27929Orientation.signs 3 0x9175957375b3)) = box27929_14_gram36_run0 := by decide +kernel

theorem box27929_14_gram36_run : box27929_14_gram35_left.bind (run row27929Orientation.signs 3 0x9175957375b3) = box27929_14_gram36_run0 :=
  box27929_14_gram36_run0_eq

def box27929_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram36_run0 0 0 0 7 (136704771299359) false).map Grid.toRows)
def box27929_14_gram36_left : Option (Grid 12) := box27929_14_gram36_leftRows.map Grid.ofRows
theorem box27929_14_gram36_left_eq : splitChild? row27929Orientation.signs box27929_14_gram36_run0 0 0 0 7 (136704771299359) false = box27929_14_gram36_left := by decide +kernel

def box27929_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram36_run0 0 0 0 7 (136704771299359) true).map Grid.toRows)
def box27929_14_gram36_right : Option (Grid 12) := box27929_14_gram36_rightRows.map Grid.ofRows
theorem box27929_14_gram36_right_eq : splitChild? row27929Orientation.signs box27929_14_gram36_run0 0 0 0 7 (136704771299359) true = box27929_14_gram36_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
