module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17156_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box17156_15_start : Option (Grid 12) := box17156_15_startRows.map Grid.ofRows
theorem box17156_15_start_eq : (some (angleStart row17156Pattern row17156Cuts (209329421742506, 209698857649439))) = box17156_15_start := by decide +kernel

def box17156_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_start.bind (run row17156Orientation.signs 1 0x7352))).map Grid.toRows)
def box17156_15_gram0_run0 : Option (Grid 12) := box17156_15_gram0_run0Rows.map Grid.ofRows
theorem box17156_15_gram0_run0_eq : (box17156_15_start.bind (run row17156Orientation.signs 1 0x7352)) = box17156_15_gram0_run0 := by decide +kernel

theorem box17156_15_gram0_run : box17156_15_start.bind (run row17156Orientation.signs 1 0x7352) = box17156_15_gram0_run0 :=
  box17156_15_gram0_run0_eq

def box17156_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram0_run0 0 0 1 6 (-121726370613166) false).map Grid.toRows)
def box17156_15_gram0_left : Option (Grid 12) := box17156_15_gram0_leftRows.map Grid.ofRows
theorem box17156_15_gram0_left_eq : splitChild? row17156Orientation.signs box17156_15_gram0_run0 0 0 1 6 (-121726370613166) false = box17156_15_gram0_left := by decide +kernel

def box17156_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram0_run0 0 0 1 6 (-121726370613166) true).map Grid.toRows)
def box17156_15_gram0_right : Option (Grid 12) := box17156_15_gram0_rightRows.map Grid.ofRows
theorem box17156_15_gram0_right_eq : splitChild? row17156Orientation.signs box17156_15_gram0_run0 0 0 1 6 (-121726370613166) true = box17156_15_gram0_right := by decide +kernel

theorem box17156_15_gram1_run : box17156_15_gram0_left.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram0_left :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram0_left

def box17156_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram0_left 0 0 1 2 (77045069062731) false).map Grid.toRows)
def box17156_15_gram1_left : Option (Grid 12) := box17156_15_gram1_leftRows.map Grid.ofRows
theorem box17156_15_gram1_left_eq : splitChild? row17156Orientation.signs box17156_15_gram0_left 0 0 1 2 (77045069062731) false = box17156_15_gram1_left := by decide +kernel

def box17156_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram0_left 0 0 1 2 (77045069062731) true).map Grid.toRows)
def box17156_15_gram1_right : Option (Grid 12) := box17156_15_gram1_rightRows.map Grid.ofRows
theorem box17156_15_gram1_right_eq : splitChild? row17156Orientation.signs box17156_15_gram0_left 0 0 1 2 (77045069062731) true = box17156_15_gram1_right := by decide +kernel

theorem box17156_15_gram2_run : box17156_15_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram1_left

def box17156_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram1_left 0 0 1 6 (-165712614131303) false).map Grid.toRows)
def box17156_15_gram2_left : Option (Grid 12) := box17156_15_gram2_leftRows.map Grid.ofRows
theorem box17156_15_gram2_left_eq : splitChild? row17156Orientation.signs box17156_15_gram1_left 0 0 1 6 (-165712614131303) false = box17156_15_gram2_left := by decide +kernel

def box17156_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram1_left 0 0 1 6 (-165712614131303) true).map Grid.toRows)
def box17156_15_gram2_right : Option (Grid 12) := box17156_15_gram2_rightRows.map Grid.ofRows
theorem box17156_15_gram2_right_eq : splitChild? row17156Orientation.signs box17156_15_gram1_left 0 0 1 6 (-165712614131303) true = box17156_15_gram2_right := by decide +kernel

theorem box17156_15_gram4_run : box17156_15_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram2_right

def box17156_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram2_right 0 0 1 2 (53460720508166) false).map Grid.toRows)
def box17156_15_gram4_left : Option (Grid 12) := box17156_15_gram4_leftRows.map Grid.ofRows
theorem box17156_15_gram4_left_eq : splitChild? row17156Orientation.signs box17156_15_gram2_right 0 0 1 2 (53460720508166) false = box17156_15_gram4_left := by decide +kernel

def box17156_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram2_right 0 0 1 2 (53460720508166) true).map Grid.toRows)
def box17156_15_gram4_right : Option (Grid 12) := box17156_15_gram4_rightRows.map Grid.ofRows
theorem box17156_15_gram4_right_eq : splitChild? row17156Orientation.signs box17156_15_gram2_right 0 0 1 2 (53460720508166) true = box17156_15_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
