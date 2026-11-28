module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17457_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box17457_15_start : Option (Grid 12) := box17457_15_startRows.map Grid.ofRows
theorem box17457_15_start_eq : (some (angleStart row17457Pattern row17457Cuts (209329421742506, 209698857649439))) = box17457_15_start := by decide +kernel

def box17457_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_15_start.bind (run row17457Orientation.signs 6 0x32808032328042756394b382))).map Grid.toRows)
def box17457_15_gram0_run0 : Option (Grid 12) := box17457_15_gram0_run0Rows.map Grid.ofRows
theorem box17457_15_gram0_run0_eq : (box17457_15_start.bind (run row17457Orientation.signs 6 0x32808032328042756394b382)) = box17457_15_gram0_run0 := by decide +kernel

theorem box17457_15_gram0_run : box17457_15_start.bind (run row17457Orientation.signs 6 0x32808032328042756394b382) = box17457_15_gram0_run0 :=
  box17457_15_gram0_run0_eq

def box17457_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_15_gram0_run0 0 0 3 5 (-110254168524794) false).map Grid.toRows)
def box17457_15_gram0_left : Option (Grid 12) := box17457_15_gram0_leftRows.map Grid.ofRows
theorem box17457_15_gram0_left_eq : splitChild? row17457Orientation.signs box17457_15_gram0_run0 0 0 3 5 (-110254168524794) false = box17457_15_gram0_left := by decide +kernel

def box17457_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_15_gram0_run0 0 0 3 5 (-110254168524794) true).map Grid.toRows)
def box17457_15_gram0_right : Option (Grid 12) := box17457_15_gram0_rightRows.map Grid.ofRows
theorem box17457_15_gram0_right_eq : splitChild? row17457Orientation.signs box17457_15_gram0_run0 0 0 3 5 (-110254168524794) true = box17457_15_gram0_right := by decide +kernel

theorem box17457_15_gram2_run : box17457_15_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_15_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_15_gram0_right

def box17457_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_15_gram0_right 0 0 0 5 (110539420681427) false).map Grid.toRows)
def box17457_15_gram2_left : Option (Grid 12) := box17457_15_gram2_leftRows.map Grid.ofRows
theorem box17457_15_gram2_left_eq : splitChild? row17457Orientation.signs box17457_15_gram0_right 0 0 0 5 (110539420681427) false = box17457_15_gram2_left := by decide +kernel

def box17457_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_15_gram0_right 0 0 0 5 (110539420681427) true).map Grid.toRows)
def box17457_15_gram2_right : Option (Grid 12) := box17457_15_gram2_rightRows.map Grid.ofRows
theorem box17457_15_gram2_right_eq : splitChild? row17457Orientation.signs box17457_15_gram0_right 0 0 0 5 (110539420681427) true = box17457_15_gram2_right := by decide +kernel

theorem box17457_15_gram3_run : box17457_15_gram2_left.bind (run row17457Orientation.signs 0 0x0) = box17457_15_gram2_left :=
  run_from_zero row17457Orientation.signs 0 box17457_15_gram2_left

def box17457_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_15_gram2_left 0 0 3 5 (-70065270239198) false).map Grid.toRows)
def box17457_15_gram3_left : Option (Grid 12) := box17457_15_gram3_leftRows.map Grid.ofRows
theorem box17457_15_gram3_left_eq : splitChild? row17457Orientation.signs box17457_15_gram2_left 0 0 3 5 (-70065270239198) false = box17457_15_gram3_left := by decide +kernel

def box17457_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_15_gram2_left 0 0 3 5 (-70065270239198) true).map Grid.toRows)
def box17457_15_gram3_right : Option (Grid 12) := box17457_15_gram3_rightRows.map Grid.ofRows
theorem box17457_15_gram3_right_eq : splitChild? row17457Orientation.signs box17457_15_gram2_left 0 0 3 5 (-70065270239198) true = box17457_15_gram3_right := by decide +kernel

def box17457_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_15_gram3_left.bind (run row17457Orientation.signs 5 0xba42b98598534253b543))).map Grid.toRows)
def box17457_15_gram4_run0 : Option (Grid 12) := box17457_15_gram4_run0Rows.map Grid.ofRows
theorem box17457_15_gram4_run0_eq : (box17457_15_gram3_left.bind (run row17457Orientation.signs 5 0xba42b98598534253b543)) = box17457_15_gram4_run0 := by decide +kernel

theorem box17457_15_gram4_run : box17457_15_gram3_left.bind (run row17457Orientation.signs 5 0xba42b98598534253b543) = box17457_15_gram4_run0 :=
  box17457_15_gram4_run0_eq

def box17457_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_15_gram4_run0 0 0 0 5 (72146652129159) false).map Grid.toRows)
def box17457_15_gram4_left : Option (Grid 12) := box17457_15_gram4_leftRows.map Grid.ofRows
theorem box17457_15_gram4_left_eq : splitChild? row17457Orientation.signs box17457_15_gram4_run0 0 0 0 5 (72146652129159) false = box17457_15_gram4_left := by decide +kernel

def box17457_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_15_gram4_run0 0 0 0 5 (72146652129159) true).map Grid.toRows)
def box17457_15_gram4_right : Option (Grid 12) := box17457_15_gram4_rightRows.map Grid.ofRows
theorem box17457_15_gram4_right_eq : splitChild? row17457Orientation.signs box17457_15_gram4_run0 0 0 0 5 (72146652129159) true = box17457_15_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
