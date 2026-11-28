module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13175 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13175_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13175Pattern row13175Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box13175_15_start : Option (Grid 12) := box13175_15_startRows.map Grid.ofRows
theorem box13175_15_start_eq : (some (angleStart row13175Pattern row13175Cuts (209329421742506, 209698857649439))) = box13175_15_start := by decide +kernel

def box13175_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_start.bind (run row13175Orientation.signs 1 0xa072))).map Grid.toRows)
def box13175_15_gram0_run0 : Option (Grid 12) := box13175_15_gram0_run0Rows.map Grid.ofRows
theorem box13175_15_gram0_run0_eq : (box13175_15_start.bind (run row13175Orientation.signs 1 0xa072)) = box13175_15_gram0_run0 := by decide +kernel

theorem box13175_15_gram0_run : box13175_15_start.bind (run row13175Orientation.signs 1 0xa072) = box13175_15_gram0_run0 :=
  box13175_15_gram0_run0_eq

def box13175_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram0_run0 0 0 4 7 (-121026253692931) false).map Grid.toRows)
def box13175_15_gram0_left : Option (Grid 12) := box13175_15_gram0_leftRows.map Grid.ofRows
theorem box13175_15_gram0_left_eq : splitChild? row13175Orientation.signs box13175_15_gram0_run0 0 0 4 7 (-121026253692931) false = box13175_15_gram0_left := by decide +kernel

def box13175_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram0_run0 0 0 4 7 (-121026253692931) true).map Grid.toRows)
def box13175_15_gram0_right : Option (Grid 12) := box13175_15_gram0_rightRows.map Grid.ofRows
theorem box13175_15_gram0_right_eq : splitChild? row13175Orientation.signs box13175_15_gram0_run0 0 0 4 7 (-121026253692931) true = box13175_15_gram0_right := by decide +kernel

theorem box13175_15_gram2_run : box13175_15_gram0_right.bind (run row13175Orientation.signs 0 0x0) = box13175_15_gram0_right :=
  run_from_zero row13175Orientation.signs 0 box13175_15_gram0_right

def box13175_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram0_right 0 0 3 4 (108219688388556) false).map Grid.toRows)
def box13175_15_gram2_left : Option (Grid 12) := box13175_15_gram2_leftRows.map Grid.ofRows
theorem box13175_15_gram2_left_eq : splitChild? row13175Orientation.signs box13175_15_gram0_right 0 0 3 4 (108219688388556) false = box13175_15_gram2_left := by decide +kernel

def box13175_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram0_right 0 0 3 4 (108219688388556) true).map Grid.toRows)
def box13175_15_gram2_right : Option (Grid 12) := box13175_15_gram2_rightRows.map Grid.ofRows
theorem box13175_15_gram2_right_eq : splitChild? row13175Orientation.signs box13175_15_gram0_right 0 0 3 4 (108219688388556) true = box13175_15_gram2_right := by decide +kernel

theorem box13175_15_gram3_run : box13175_15_gram2_left.bind (run row13175Orientation.signs 0 0x0) = box13175_15_gram2_left :=
  run_from_zero row13175Orientation.signs 0 box13175_15_gram2_left

def box13175_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram2_left 0 0 3 4 (69048030171079) false).map Grid.toRows)
def box13175_15_gram3_left : Option (Grid 12) := box13175_15_gram3_leftRows.map Grid.ofRows
theorem box13175_15_gram3_left_eq : splitChild? row13175Orientation.signs box13175_15_gram2_left 0 0 3 4 (69048030171079) false = box13175_15_gram3_left := by decide +kernel

def box13175_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram2_left 0 0 3 4 (69048030171079) true).map Grid.toRows)
def box13175_15_gram3_right : Option (Grid 12) := box13175_15_gram3_rightRows.map Grid.ofRows
theorem box13175_15_gram3_right_eq : splitChild? row13175Orientation.signs box13175_15_gram2_left 0 0 3 4 (69048030171079) true = box13175_15_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
