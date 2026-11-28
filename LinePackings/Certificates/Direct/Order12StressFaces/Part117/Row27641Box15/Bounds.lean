module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27641Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27641 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27641_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27641Pattern row27641Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27641_15_start : Option (Grid 12) := box27641_15_startRows.map Grid.ofRows
theorem box27641_15_start_eq : (some (angleStart row27641Pattern row27641Cuts (209329421742506, 209698857649439))) = box27641_15_start := by decide +kernel

def box27641_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_start.bind (run row27641Orientation.signs 1 0x9184))).map Grid.toRows)
def box27641_15_gram0_run0 : Option (Grid 12) := box27641_15_gram0_run0Rows.map Grid.ofRows
theorem box27641_15_gram0_run0_eq : (box27641_15_start.bind (run row27641Orientation.signs 1 0x9184)) = box27641_15_gram0_run0 := by decide +kernel

theorem box27641_15_gram0_run : box27641_15_start.bind (run row27641Orientation.signs 1 0x9184) = box27641_15_gram0_run0 :=
  box27641_15_gram0_run0_eq

def box27641_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram0_run0 0 0 5 9 (-104941993127314) false).map Grid.toRows)
def box27641_15_gram0_left : Option (Grid 12) := box27641_15_gram0_leftRows.map Grid.ofRows
theorem box27641_15_gram0_left_eq : splitChild? row27641Orientation.signs box27641_15_gram0_run0 0 0 5 9 (-104941993127314) false = box27641_15_gram0_left := by decide +kernel

def box27641_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram0_run0 0 0 5 9 (-104941993127314) true).map Grid.toRows)
def box27641_15_gram0_right : Option (Grid 12) := box27641_15_gram0_rightRows.map Grid.ofRows
theorem box27641_15_gram0_right_eq : splitChild? row27641Orientation.signs box27641_15_gram0_run0 0 0 5 9 (-104941993127314) true = box27641_15_gram0_right := by decide +kernel

theorem box27641_15_gram8_run : box27641_15_gram0_right.bind (run row27641Orientation.signs 0 0x0) = box27641_15_gram0_right :=
  run_from_zero row27641Orientation.signs 0 box27641_15_gram0_right

def box27641_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram0_right 0 0 1 9 (129400946044848) false).map Grid.toRows)
def box27641_15_gram8_left : Option (Grid 12) := box27641_15_gram8_leftRows.map Grid.ofRows
theorem box27641_15_gram8_left_eq : splitChild? row27641Orientation.signs box27641_15_gram0_right 0 0 1 9 (129400946044848) false = box27641_15_gram8_left := by decide +kernel

def box27641_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram0_right 0 0 1 9 (129400946044848) true).map Grid.toRows)
def box27641_15_gram8_right : Option (Grid 12) := box27641_15_gram8_rightRows.map Grid.ofRows
theorem box27641_15_gram8_right_eq : splitChild? row27641Orientation.signs box27641_15_gram0_right 0 0 1 9 (129400946044848) true = box27641_15_gram8_right := by decide +kernel

def box27641_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27641_15_gram8_left.bind (run row27641Orientation.signs 1 0x8531))).map Grid.toRows)
def box27641_15_gram9_run0 : Option (Grid 12) := box27641_15_gram9_run0Rows.map Grid.ofRows
theorem box27641_15_gram9_run0_eq : (box27641_15_gram8_left.bind (run row27641Orientation.signs 1 0x8531)) = box27641_15_gram9_run0 := by decide +kernel

theorem box27641_15_gram9_run : box27641_15_gram8_left.bind (run row27641Orientation.signs 1 0x8531) = box27641_15_gram9_run0 :=
  box27641_15_gram9_run0_eq

def box27641_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram9_run0 0 0 5 9 (-67409182540458) false).map Grid.toRows)
def box27641_15_gram9_left : Option (Grid 12) := box27641_15_gram9_leftRows.map Grid.ofRows
theorem box27641_15_gram9_left_eq : splitChild? row27641Orientation.signs box27641_15_gram9_run0 0 0 5 9 (-67409182540458) false = box27641_15_gram9_left := by decide +kernel

def box27641_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27641Orientation.signs box27641_15_gram9_run0 0 0 5 9 (-67409182540458) true).map Grid.toRows)
def box27641_15_gram9_right : Option (Grid 12) := box27641_15_gram9_rightRows.map Grid.ofRows
theorem box27641_15_gram9_right_eq : splitChild? row27641Orientation.signs box27641_15_gram9_run0 0 0 5 9 (-67409182540458) true = box27641_15_gram9_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
