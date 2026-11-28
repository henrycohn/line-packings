module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box27031_6_start : Option (Grid 12) := box27031_6_startRows.map Grid.ofRows
theorem box27031_6_start_eq : (some (angleStart row27031Pattern row27031Cuts (206004498580110, 206373934487043))) = box27031_6_start := by decide +kernel

def box27031_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_start.bind (run row27031Orientation.signs 9 0x42103210213032102130321021303210a083))).map Grid.toRows)
def box27031_6_gram0_run0 : Option (Grid 12) := box27031_6_gram0_run0Rows.map Grid.ofRows
theorem box27031_6_gram0_run0_eq : (box27031_6_start.bind (run row27031Orientation.signs 9 0x42103210213032102130321021303210a083)) = box27031_6_gram0_run0 := by decide +kernel

theorem box27031_6_gram0_run : box27031_6_start.bind (run row27031Orientation.signs 9 0x42103210213032102130321021303210a083) = box27031_6_gram0_run0 :=
  box27031_6_gram0_run0_eq

def box27031_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram0_run0 0 0 0 10 (-17168987718944) false).map Grid.toRows)
def box27031_6_gram0_left : Option (Grid 12) := box27031_6_gram0_leftRows.map Grid.ofRows
theorem box27031_6_gram0_left_eq : splitChild? row27031Orientation.signs box27031_6_gram0_run0 0 0 0 10 (-17168987718944) false = box27031_6_gram0_left := by decide +kernel

def box27031_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram0_run0 0 0 0 10 (-17168987718944) true).map Grid.toRows)
def box27031_6_gram0_right : Option (Grid 12) := box27031_6_gram0_rightRows.map Grid.ofRows
theorem box27031_6_gram0_right_eq : splitChild? row27031Orientation.signs box27031_6_gram0_run0 0 0 0 10 (-17168987718944) true = box27031_6_gram0_right := by decide +kernel

theorem box27031_6_gram1_run : box27031_6_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram0_left

def box27031_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram0_left 0 0 0 10 (-111771461102994) false).map Grid.toRows)
def box27031_6_gram1_left : Option (Grid 12) := box27031_6_gram1_leftRows.map Grid.ofRows
theorem box27031_6_gram1_left_eq : splitChild? row27031Orientation.signs box27031_6_gram0_left 0 0 0 10 (-111771461102994) false = box27031_6_gram1_left := by decide +kernel

def box27031_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram0_left 0 0 0 10 (-111771461102994) true).map Grid.toRows)
def box27031_6_gram1_right : Option (Grid 12) := box27031_6_gram1_rightRows.map Grid.ofRows
theorem box27031_6_gram1_right_eq : splitChild? row27031Orientation.signs box27031_6_gram0_left 0 0 0 10 (-111771461102994) true = box27031_6_gram1_right := by decide +kernel

theorem box27031_6_gram2_run : box27031_6_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram1_left

def box27031_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram1_left 0 0 0 7 (113219021286510) false).map Grid.toRows)
def box27031_6_gram2_left : Option (Grid 12) := box27031_6_gram2_leftRows.map Grid.ofRows
theorem box27031_6_gram2_left_eq : splitChild? row27031Orientation.signs box27031_6_gram1_left 0 0 0 7 (113219021286510) false = box27031_6_gram2_left := by decide +kernel

def box27031_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram1_left 0 0 0 7 (113219021286510) true).map Grid.toRows)
def box27031_6_gram2_right : Option (Grid 12) := box27031_6_gram2_rightRows.map Grid.ofRows
theorem box27031_6_gram2_right_eq : splitChild? row27031Orientation.signs box27031_6_gram1_left 0 0 0 7 (113219021286510) true = box27031_6_gram2_right := by decide +kernel

theorem box27031_6_gram129_run : box27031_6_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram1_right

def box27031_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram1_right 0 0 0 7 (113219021286510) false).map Grid.toRows)
def box27031_6_gram129_left : Option (Grid 12) := box27031_6_gram129_leftRows.map Grid.ofRows
theorem box27031_6_gram129_left_eq : splitChild? row27031Orientation.signs box27031_6_gram1_right 0 0 0 7 (113219021286510) false = box27031_6_gram129_left := by decide +kernel

def box27031_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram1_right 0 0 0 7 (113219021286510) true).map Grid.toRows)
def box27031_6_gram129_right : Option (Grid 12) := box27031_6_gram129_rightRows.map Grid.ofRows
theorem box27031_6_gram129_right_eq : splitChild? row27031Orientation.signs box27031_6_gram1_right 0 0 0 7 (113219021286510) true = box27031_6_gram129_right := by decide +kernel

def box27031_6_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_6_gram129_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_6_gram223_run0 : Option (Grid 12) := box27031_6_gram223_run0Rows.map Grid.ofRows
theorem box27031_6_gram223_run0_eq : (box27031_6_gram129_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_6_gram223_run0 := by decide +kernel

theorem box27031_6_gram223_run : box27031_6_gram129_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_6_gram223_run0 :=
  box27031_6_gram223_run0_eq

def box27031_6_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram223_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
def box27031_6_gram223_left : Option (Grid 12) := box27031_6_gram223_leftRows.map Grid.ofRows
theorem box27031_6_gram223_left_eq : splitChild? row27031Orientation.signs box27031_6_gram223_run0 0 0 4 7 (-113219021286511) false = box27031_6_gram223_left := by decide +kernel

def box27031_6_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram223_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
def box27031_6_gram223_right : Option (Grid 12) := box27031_6_gram223_rightRows.map Grid.ofRows
theorem box27031_6_gram223_right_eq : splitChild? row27031Orientation.signs box27031_6_gram223_run0 0 0 4 7 (-113219021286511) true = box27031_6_gram223_right := by decide +kernel

theorem box27031_6_gram356_run : box27031_6_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram0_right

def box27031_6_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram0_right 0 0 0 10 (77433485665106) false).map Grid.toRows)
def box27031_6_gram356_left : Option (Grid 12) := box27031_6_gram356_leftRows.map Grid.ofRows
theorem box27031_6_gram356_left_eq : splitChild? row27031Orientation.signs box27031_6_gram0_right 0 0 0 10 (77433485665106) false = box27031_6_gram356_left := by decide +kernel

def box27031_6_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram0_right 0 0 0 10 (77433485665106) true).map Grid.toRows)
def box27031_6_gram356_right : Option (Grid 12) := box27031_6_gram356_rightRows.map Grid.ofRows
theorem box27031_6_gram356_right_eq : splitChild? row27031Orientation.signs box27031_6_gram0_right 0 0 0 10 (77433485665106) true = box27031_6_gram356_right := by decide +kernel

theorem box27031_6_gram357_run : box27031_6_gram356_left.bind (run row27031Orientation.signs 0 0x0) = box27031_6_gram356_left :=
  run_from_zero row27031Orientation.signs 0 box27031_6_gram356_left

def box27031_6_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram356_left 0 0 4 7 (-113219021286511) false).map Grid.toRows)
def box27031_6_gram357_left : Option (Grid 12) := box27031_6_gram357_leftRows.map Grid.ofRows
theorem box27031_6_gram357_left_eq : splitChild? row27031Orientation.signs box27031_6_gram356_left 0 0 4 7 (-113219021286511) false = box27031_6_gram357_left := by decide +kernel

def box27031_6_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_6_gram356_left 0 0 4 7 (-113219021286511) true).map Grid.toRows)
def box27031_6_gram357_right : Option (Grid 12) := box27031_6_gram357_rightRows.map Grid.ofRows
theorem box27031_6_gram357_right_eq : splitChild? row27031Orientation.signs box27031_6_gram356_left 0 0 4 7 (-113219021286511) true = box27031_6_gram357_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
