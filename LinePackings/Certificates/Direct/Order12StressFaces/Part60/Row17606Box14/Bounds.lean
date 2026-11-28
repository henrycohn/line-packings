module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17606_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box17606_14_start : Option (Grid 12) := box17606_14_startRows.map Grid.ofRows
theorem box17606_14_start_eq : (some (angleStart row17606Pattern row17606Cuts (208959985835573, 209329421742506))) = box17606_14_start := by decide +kernel

theorem box17606_14_gram0_run : box17606_14_start.bind (run row17606Orientation.signs 0 0x0) = box17606_14_start :=
  run_from_zero row17606Orientation.signs 0 box17606_14_start

def box17606_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_start 0 0 0 5 (121023470286590) false).map Grid.toRows)
def box17606_14_gram0_left : Option (Grid 12) := box17606_14_gram0_leftRows.map Grid.ofRows
theorem box17606_14_gram0_left_eq : splitChild? row17606Orientation.signs box17606_14_start 0 0 0 5 (121023470286590) false = box17606_14_gram0_left := by decide +kernel

def box17606_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_start 0 0 0 5 (121023470286590) true).map Grid.toRows)
def box17606_14_gram0_right : Option (Grid 12) := box17606_14_gram0_rightRows.map Grid.ofRows
theorem box17606_14_gram0_right_eq : splitChild? row17606Orientation.signs box17606_14_start 0 0 0 5 (121023470286590) true = box17606_14_gram0_right := by decide +kernel

theorem box17606_14_gram16_run : box17606_14_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_14_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_14_gram0_right

def box17606_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram0_right 0 0 1 5 (121023470286590) false).map Grid.toRows)
def box17606_14_gram16_left : Option (Grid 12) := box17606_14_gram16_leftRows.map Grid.ofRows
theorem box17606_14_gram16_left_eq : splitChild? row17606Orientation.signs box17606_14_gram0_right 0 0 1 5 (121023470286590) false = box17606_14_gram16_left := by decide +kernel

def box17606_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram0_right 0 0 1 5 (121023470286590) true).map Grid.toRows)
def box17606_14_gram16_right : Option (Grid 12) := box17606_14_gram16_rightRows.map Grid.ofRows
theorem box17606_14_gram16_right_eq : splitChild? row17606Orientation.signs box17606_14_gram0_right 0 0 1 5 (121023470286590) true = box17606_14_gram16_right := by decide +kernel

theorem box17606_14_gram22_run : box17606_14_gram16_right.bind (run row17606Orientation.signs 0 0x0) = box17606_14_gram16_right :=
  run_from_zero row17606Orientation.signs 0 box17606_14_gram16_right

def box17606_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram16_right 0 0 0 5 (165176446014548) false).map Grid.toRows)
def box17606_14_gram22_left : Option (Grid 12) := box17606_14_gram22_leftRows.map Grid.ofRows
theorem box17606_14_gram22_left_eq : splitChild? row17606Orientation.signs box17606_14_gram16_right 0 0 0 5 (165176446014548) false = box17606_14_gram22_left := by decide +kernel

def box17606_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_14_gram16_right 0 0 0 5 (165176446014548) true).map Grid.toRows)
def box17606_14_gram22_right : Option (Grid 12) := box17606_14_gram22_rightRows.map Grid.ofRows
theorem box17606_14_gram22_right_eq : splitChild? row17606Orientation.signs box17606_14_gram16_right 0 0 0 5 (165176446014548) true = box17606_14_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
