module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (194217733930352, 194647598996347)))).map Grid.toRows)
def box36647_0_start : Option (Grid 11) := box36647_0_startRows.map Grid.ofRows
theorem box36647_0_start_eq : (some (angleStart row36647Pattern row36647Cuts (194217733930352, 194647598996347))) = box36647_0_start := by decide +kernel

def box36647_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_start.bind (run row36647Orientation.signs 1 0x3270))).map Grid.toRows)
def box36647_0_gram0_run0 : Option (Grid 11) := box36647_0_gram0_run0Rows.map Grid.ofRows
theorem box36647_0_gram0_run0_eq : (box36647_0_start.bind (run row36647Orientation.signs 1 0x3270)) = box36647_0_gram0_run0 := by decide +kernel

theorem box36647_0_gram0_run : box36647_0_start.bind (run row36647Orientation.signs 1 0x3270) = box36647_0_gram0_run0 :=
  box36647_0_gram0_run0_eq

def box36647_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram0_run0 0 0 4 5 (90596547554787) false).map Grid.toRows)
def box36647_0_gram0_left : Option (Grid 11) := box36647_0_gram0_leftRows.map Grid.ofRows
theorem box36647_0_gram0_left_eq : splitChild? row36647Orientation.signs box36647_0_gram0_run0 0 0 4 5 (90596547554787) false = box36647_0_gram0_left := by decide +kernel

def box36647_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram0_run0 0 0 4 5 (90596547554787) true).map Grid.toRows)
def box36647_0_gram0_right : Option (Grid 11) := box36647_0_gram0_rightRows.map Grid.ofRows
theorem box36647_0_gram0_right_eq : splitChild? row36647Orientation.signs box36647_0_gram0_run0 0 0 4 5 (90596547554787) true = box36647_0_gram0_right := by decide +kernel

def box36647_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram0_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_0_gram1_run0 : Option (Grid 11) := box36647_0_gram1_run0Rows.map Grid.ofRows
theorem box36647_0_gram1_run0_eq : (box36647_0_gram0_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_0_gram1_run0 := by decide +kernel

theorem box36647_0_gram1_run : box36647_0_gram0_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_0_gram1_run0 :=
  box36647_0_gram1_run0_eq

def box36647_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram1_run0 0 0 4 6 (-90596547554788) false).map Grid.toRows)
def box36647_0_gram1_left : Option (Grid 11) := box36647_0_gram1_leftRows.map Grid.ofRows
theorem box36647_0_gram1_left_eq : splitChild? row36647Orientation.signs box36647_0_gram1_run0 0 0 4 6 (-90596547554788) false = box36647_0_gram1_left := by decide +kernel

def box36647_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram1_run0 0 0 4 6 (-90596547554788) true).map Grid.toRows)
def box36647_0_gram1_right : Option (Grid 11) := box36647_0_gram1_rightRows.map Grid.ofRows
theorem box36647_0_gram1_right_eq : splitChild? row36647Orientation.signs box36647_0_gram1_run0 0 0 4 6 (-90596547554788) true = box36647_0_gram1_right := by decide +kernel

theorem box36647_0_gram2_run : box36647_0_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram1_left

def box36647_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram1_left 0 0 5 6 (90596547554787) false).map Grid.toRows)
def box36647_0_gram2_left : Option (Grid 11) := box36647_0_gram2_leftRows.map Grid.ofRows
theorem box36647_0_gram2_left_eq : splitChild? row36647Orientation.signs box36647_0_gram1_left 0 0 5 6 (90596547554787) false = box36647_0_gram2_left := by decide +kernel

def box36647_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram1_left 0 0 5 6 (90596547554787) true).map Grid.toRows)
def box36647_0_gram2_right : Option (Grid 11) := box36647_0_gram2_rightRows.map Grid.ofRows
theorem box36647_0_gram2_right_eq : splitChild? row36647Orientation.signs box36647_0_gram1_left 0 0 5 6 (90596547554787) true = box36647_0_gram2_right := by decide +kernel

def box36647_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_0_gram3_run0 : Option (Grid 11) := box36647_0_gram3_run0Rows.map Grid.ofRows
theorem box36647_0_gram3_run0_eq : (box36647_0_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_0_gram3_run0 := by decide +kernel

theorem box36647_0_gram3_run : box36647_0_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_0_gram3_run0 :=
  box36647_0_gram3_run0_eq

def box36647_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram3_run0 0 0 4 5 (38571021834007) false).map Grid.toRows)
def box36647_0_gram3_left : Option (Grid 11) := box36647_0_gram3_leftRows.map Grid.ofRows
theorem box36647_0_gram3_left_eq : splitChild? row36647Orientation.signs box36647_0_gram3_run0 0 0 4 5 (38571021834007) false = box36647_0_gram3_left := by decide +kernel

def box36647_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram3_run0 0 0 4 5 (38571021834007) true).map Grid.toRows)
def box36647_0_gram3_right : Option (Grid 11) := box36647_0_gram3_rightRows.map Grid.ofRows
theorem box36647_0_gram3_right_eq : splitChild? row36647Orientation.signs box36647_0_gram3_run0 0 0 4 5 (38571021834007) true = box36647_0_gram3_right := by decide +kernel

theorem box36647_0_gram48_run : box36647_0_gram2_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram2_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram2_right

def box36647_0_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram2_right 0 0 5 6 (142622073275567) false).map Grid.toRows)
def box36647_0_gram48_left : Option (Grid 11) := box36647_0_gram48_leftRows.map Grid.ofRows
theorem box36647_0_gram48_left_eq : splitChild? row36647Orientation.signs box36647_0_gram2_right 0 0 5 6 (142622073275567) false = box36647_0_gram48_left := by decide +kernel

def box36647_0_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram2_right 0 0 5 6 (142622073275567) true).map Grid.toRows)
def box36647_0_gram48_right : Option (Grid 11) := box36647_0_gram48_rightRows.map Grid.ofRows
theorem box36647_0_gram48_right_eq : splitChild? row36647Orientation.signs box36647_0_gram2_right 0 0 5 6 (142622073275567) true = box36647_0_gram48_right := by decide +kernel

def box36647_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram48_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
def box36647_0_gram49_run0 : Option (Grid 11) := box36647_0_gram49_run0Rows.map Grid.ofRows
theorem box36647_0_gram49_run0_eq : (box36647_0_gram48_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_0_gram49_run0 := by decide +kernel

theorem box36647_0_gram49_run : box36647_0_gram48_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_0_gram49_run0 :=
  box36647_0_gram49_run0_eq

def box36647_0_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram49_run0 0 0 4 5 (38571021834007) false).map Grid.toRows)
def box36647_0_gram49_left : Option (Grid 11) := box36647_0_gram49_leftRows.map Grid.ofRows
theorem box36647_0_gram49_left_eq : splitChild? row36647Orientation.signs box36647_0_gram49_run0 0 0 4 5 (38571021834007) false = box36647_0_gram49_left := by decide +kernel

def box36647_0_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram49_run0 0 0 4 5 (38571021834007) true).map Grid.toRows)
def box36647_0_gram49_right : Option (Grid 11) := box36647_0_gram49_rightRows.map Grid.ofRows
theorem box36647_0_gram49_right_eq : splitChild? row36647Orientation.signs box36647_0_gram49_run0 0 0 4 5 (38571021834007) true = box36647_0_gram49_right := by decide +kernel

def box36647_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram48_right.bind (run row36647Orientation.signs 8 0x21505062615260525062605295a6927621a5a26550627652))).map Grid.toRows)
def box36647_0_gram102_run0 : Option (Grid 11) := box36647_0_gram102_run0Rows.map Grid.ofRows
theorem box36647_0_gram102_run0_eq : (box36647_0_gram48_right.bind (run row36647Orientation.signs 8 0x21505062615260525062605295a6927621a5a26550627652)) = box36647_0_gram102_run0 := by decide +kernel

def box36647_0_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram102_run0.bind (run row36647Orientation.signs 4 0x2150506261526052))).map Grid.toRows)
def box36647_0_gram102_run8 : Option (Grid 11) := box36647_0_gram102_run8Rows.map Grid.ofRows
theorem box36647_0_gram102_run8_eq : (box36647_0_gram102_run0.bind (run row36647Orientation.signs 4 0x2150506261526052)) = box36647_0_gram102_run8 := by decide +kernel

theorem box36647_0_gram102_run : box36647_0_gram48_right.bind (run row36647Orientation.signs 12 0x21505062615260525062605295a6927621a5a26550627652) = box36647_0_gram102_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x21505062615260525062605295a6927621a5a26550627652 box36647_0_gram102_run0_eq (box36647_0_gram102_run8_eq)

def box36647_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram102_run8 0 0 4 5 (38571021834007) false).map Grid.toRows)
def box36647_0_gram102_left : Option (Grid 11) := box36647_0_gram102_leftRows.map Grid.ofRows
theorem box36647_0_gram102_left_eq : splitChild? row36647Orientation.signs box36647_0_gram102_run8 0 0 4 5 (38571021834007) false = box36647_0_gram102_left := by decide +kernel

def box36647_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram102_run8 0 0 4 5 (38571021834007) true).map Grid.toRows)
def box36647_0_gram102_right : Option (Grid 11) := box36647_0_gram102_rightRows.map Grid.ofRows
theorem box36647_0_gram102_right_eq : splitChild? row36647Orientation.signs box36647_0_gram102_run8 0 0 4 5 (38571021834007) true = box36647_0_gram102_right := by decide +kernel

def box36647_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram102_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_0_gram103_run0 : Option (Grid 11) := box36647_0_gram103_run0Rows.map Grid.ofRows
theorem box36647_0_gram103_run0_eq : (box36647_0_gram102_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_0_gram103_run0 := by decide +kernel

theorem box36647_0_gram103_run : box36647_0_gram102_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_0_gram103_run0 :=
  box36647_0_gram103_run0_eq

def box36647_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram103_run0 0 0 4 6 (-142622073275568) false).map Grid.toRows)
def box36647_0_gram103_left : Option (Grid 11) := box36647_0_gram103_leftRows.map Grid.ofRows
theorem box36647_0_gram103_left_eq : splitChild? row36647Orientation.signs box36647_0_gram103_run0 0 0 4 6 (-142622073275568) false = box36647_0_gram103_left := by decide +kernel

def box36647_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram103_run0 0 0 4 6 (-142622073275568) true).map Grid.toRows)
def box36647_0_gram103_right : Option (Grid 11) := box36647_0_gram103_rightRows.map Grid.ofRows
theorem box36647_0_gram103_right_eq : splitChild? row36647Orientation.signs box36647_0_gram103_run0 0 0 4 6 (-142622073275568) true = box36647_0_gram103_right := by decide +kernel

def box36647_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram103_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_0_gram104_run0 : Option (Grid 11) := box36647_0_gram104_run0Rows.map Grid.ofRows
theorem box36647_0_gram104_run0_eq : (box36647_0_gram103_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_0_gram104_run0 := by decide +kernel

theorem box36647_0_gram104_run : box36647_0_gram103_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_0_gram104_run0 :=
  box36647_0_gram104_run0_eq

def box36647_0_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram104_run0 0 0 5 6 (168634836135957) false).map Grid.toRows)
def box36647_0_gram104_left : Option (Grid 11) := box36647_0_gram104_leftRows.map Grid.ofRows
theorem box36647_0_gram104_left_eq : splitChild? row36647Orientation.signs box36647_0_gram104_run0 0 0 5 6 (168634836135957) false = box36647_0_gram104_left := by decide +kernel

def box36647_0_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram104_run0 0 0 5 6 (168634836135957) true).map Grid.toRows)
def box36647_0_gram104_right : Option (Grid 11) := box36647_0_gram104_rightRows.map Grid.ofRows
theorem box36647_0_gram104_right_eq : splitChild? row36647Orientation.signs box36647_0_gram104_run0 0 0 5 6 (168634836135957) true = box36647_0_gram104_right := by decide +kernel

def box36647_0_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_0_gram208_run0 : Option (Grid 11) := box36647_0_gram208_run0Rows.map Grid.ofRows
theorem box36647_0_gram208_run0_eq : (box36647_0_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_0_gram208_run0 := by decide +kernel

theorem box36647_0_gram208_run : box36647_0_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_0_gram208_run0 :=
  box36647_0_gram208_run0_eq

def box36647_0_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram208_run0 0 0 4 6 (-90596547554788) false).map Grid.toRows)
def box36647_0_gram208_left : Option (Grid 11) := box36647_0_gram208_leftRows.map Grid.ofRows
theorem box36647_0_gram208_left_eq : splitChild? row36647Orientation.signs box36647_0_gram208_run0 0 0 4 6 (-90596547554788) false = box36647_0_gram208_left := by decide +kernel

def box36647_0_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram208_run0 0 0 4 6 (-90596547554788) true).map Grid.toRows)
def box36647_0_gram208_right : Option (Grid 11) := box36647_0_gram208_rightRows.map Grid.ofRows
theorem box36647_0_gram208_right_eq : splitChild? row36647Orientation.signs box36647_0_gram208_run0 0 0 4 6 (-90596547554788) true = box36647_0_gram208_right := by decide +kernel

theorem box36647_0_gram209_run : box36647_0_gram208_left.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram208_left :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram208_left

def box36647_0_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram208_left 0 0 5 6 (90596547554787) false).map Grid.toRows)
def box36647_0_gram209_left : Option (Grid 11) := box36647_0_gram209_leftRows.map Grid.ofRows
theorem box36647_0_gram209_left_eq : splitChild? row36647Orientation.signs box36647_0_gram208_left 0 0 5 6 (90596547554787) false = box36647_0_gram209_left := by decide +kernel

def box36647_0_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram208_left 0 0 5 6 (90596547554787) true).map Grid.toRows)
def box36647_0_gram209_right : Option (Grid 11) := box36647_0_gram209_rightRows.map Grid.ofRows
theorem box36647_0_gram209_right_eq : splitChild? row36647Orientation.signs box36647_0_gram208_left 0 0 5 6 (90596547554787) true = box36647_0_gram209_right := by decide +kernel

def box36647_0_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram209_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_0_gram210_run0 : Option (Grid 11) := box36647_0_gram210_run0Rows.map Grid.ofRows
theorem box36647_0_gram210_run0_eq : (box36647_0_gram209_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_0_gram210_run0 := by decide +kernel

theorem box36647_0_gram210_run : box36647_0_gram209_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_0_gram210_run0 :=
  box36647_0_gram210_run0_eq

def box36647_0_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram210_run0 0 0 4 5 (142622073275567) false).map Grid.toRows)
def box36647_0_gram210_left : Option (Grid 11) := box36647_0_gram210_leftRows.map Grid.ofRows
theorem box36647_0_gram210_left_eq : splitChild? row36647Orientation.signs box36647_0_gram210_run0 0 0 4 5 (142622073275567) false = box36647_0_gram210_left := by decide +kernel

def box36647_0_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram210_run0 0 0 4 5 (142622073275567) true).map Grid.toRows)
def box36647_0_gram210_right : Option (Grid 11) := box36647_0_gram210_rightRows.map Grid.ofRows
theorem box36647_0_gram210_right_eq : splitChild? row36647Orientation.signs box36647_0_gram210_run0 0 0 4 5 (142622073275567) true = box36647_0_gram210_right := by decide +kernel

theorem box36647_0_gram265_run : box36647_0_gram209_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram209_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram209_right

def box36647_0_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram209_right 0 0 4 5 (142622073275567) false).map Grid.toRows)
def box36647_0_gram265_left : Option (Grid 11) := box36647_0_gram265_leftRows.map Grid.ofRows
theorem box36647_0_gram265_left_eq : splitChild? row36647Orientation.signs box36647_0_gram209_right 0 0 4 5 (142622073275567) false = box36647_0_gram265_left := by decide +kernel

def box36647_0_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram209_right 0 0 4 5 (142622073275567) true).map Grid.toRows)
def box36647_0_gram265_right : Option (Grid 11) := box36647_0_gram265_rightRows.map Grid.ofRows
theorem box36647_0_gram265_right_eq : splitChild? row36647Orientation.signs box36647_0_gram209_right 0 0 4 5 (142622073275567) true = box36647_0_gram265_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
