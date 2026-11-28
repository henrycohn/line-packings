module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box27034_6_start : Option (Grid 12) := box27034_6_startRows.map Grid.ofRows
theorem box27034_6_start_eq : (some (angleStart row27034Pattern row27034Cuts (206004498580110, 206373934487043))) = box27034_6_start := by decide +kernel

def box27034_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_start.bind (run row27034Orientation.signs 7 0x321042302130321021303210b051))).map Grid.toRows)
def box27034_6_gram0_run0 : Option (Grid 12) := box27034_6_gram0_run0Rows.map Grid.ofRows
theorem box27034_6_gram0_run0_eq : (box27034_6_start.bind (run row27034Orientation.signs 7 0x321042302130321021303210b051)) = box27034_6_gram0_run0 := by decide +kernel

theorem box27034_6_gram0_run : box27034_6_start.bind (run row27034Orientation.signs 7 0x321042302130321021303210b051) = box27034_6_gram0_run0 :=
  box27034_6_gram0_run0_eq

def box27034_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram0_run0 0 0 0 11 (17168987718943) false).map Grid.toRows)
def box27034_6_gram0_left : Option (Grid 12) := box27034_6_gram0_leftRows.map Grid.ofRows
theorem box27034_6_gram0_left_eq : splitChild? row27034Orientation.signs box27034_6_gram0_run0 0 0 0 11 (17168987718943) false = box27034_6_gram0_left := by decide +kernel

def box27034_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram0_run0 0 0 0 11 (17168987718943) true).map Grid.toRows)
def box27034_6_gram0_right : Option (Grid 12) := box27034_6_gram0_rightRows.map Grid.ofRows
theorem box27034_6_gram0_right_eq : splitChild? row27034Orientation.signs box27034_6_gram0_run0 0 0 0 11 (17168987718943) true = box27034_6_gram0_right := by decide +kernel

theorem box27034_6_gram1_run : box27034_6_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram0_left

def box27034_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram0_left 0 0 0 11 (-77433485665107) false).map Grid.toRows)
def box27034_6_gram1_left : Option (Grid 12) := box27034_6_gram1_leftRows.map Grid.ofRows
theorem box27034_6_gram1_left_eq : splitChild? row27034Orientation.signs box27034_6_gram0_left 0 0 0 11 (-77433485665107) false = box27034_6_gram1_left := by decide +kernel

def box27034_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram0_left 0 0 0 11 (-77433485665107) true).map Grid.toRows)
def box27034_6_gram1_right : Option (Grid 12) := box27034_6_gram1_rightRows.map Grid.ofRows
theorem box27034_6_gram1_right_eq : splitChild? row27034Orientation.signs box27034_6_gram0_left 0 0 0 11 (-77433485665107) true = box27034_6_gram1_right := by decide +kernel

theorem box27034_6_gram5_run : box27034_6_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram1_right

def box27034_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram1_right 0 0 4 6 (-113219021286511) false).map Grid.toRows)
def box27034_6_gram5_left : Option (Grid 12) := box27034_6_gram5_leftRows.map Grid.ofRows
theorem box27034_6_gram5_left_eq : splitChild? row27034Orientation.signs box27034_6_gram1_right 0 0 4 6 (-113219021286511) false = box27034_6_gram5_left := by decide +kernel

def box27034_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram1_right 0 0 4 6 (-113219021286511) true).map Grid.toRows)
def box27034_6_gram5_right : Option (Grid 12) := box27034_6_gram5_rightRows.map Grid.ofRows
theorem box27034_6_gram5_right_eq : splitChild? row27034Orientation.signs box27034_6_gram1_right 0 0 4 6 (-113219021286511) true = box27034_6_gram5_right := by decide +kernel

theorem box27034_6_gram114_run : box27034_6_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram0_right

def box27034_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram0_right 0 0 0 11 (111771461102993) false).map Grid.toRows)
def box27034_6_gram114_left : Option (Grid 12) := box27034_6_gram114_leftRows.map Grid.ofRows
theorem box27034_6_gram114_left_eq : splitChild? row27034Orientation.signs box27034_6_gram0_right 0 0 0 11 (111771461102993) false = box27034_6_gram114_left := by decide +kernel

def box27034_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram0_right 0 0 0 11 (111771461102993) true).map Grid.toRows)
def box27034_6_gram114_right : Option (Grid 12) := box27034_6_gram114_rightRows.map Grid.ofRows
theorem box27034_6_gram114_right_eq : splitChild? row27034Orientation.signs box27034_6_gram0_right 0 0 0 11 (111771461102993) true = box27034_6_gram114_right := by decide +kernel

theorem box27034_6_gram115_run : box27034_6_gram114_left.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram114_left :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram114_left

def box27034_6_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram114_left 0 0 0 6 (113219021286510) false).map Grid.toRows)
def box27034_6_gram115_left : Option (Grid 12) := box27034_6_gram115_leftRows.map Grid.ofRows
theorem box27034_6_gram115_left_eq : splitChild? row27034Orientation.signs box27034_6_gram114_left 0 0 0 6 (113219021286510) false = box27034_6_gram115_left := by decide +kernel

def box27034_6_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram114_left 0 0 0 6 (113219021286510) true).map Grid.toRows)
def box27034_6_gram115_right : Option (Grid 12) := box27034_6_gram115_rightRows.map Grid.ofRows
theorem box27034_6_gram115_right_eq : splitChild? row27034Orientation.signs box27034_6_gram114_left 0 0 0 6 (113219021286510) true = box27034_6_gram115_right := by decide +kernel

def box27034_6_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram115_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_6_gram209_run0 : Option (Grid 12) := box27034_6_gram209_run0Rows.map Grid.ofRows
theorem box27034_6_gram209_run0_eq : (box27034_6_gram115_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_6_gram209_run0 := by decide +kernel

theorem box27034_6_gram209_run : box27034_6_gram115_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_6_gram209_run0 :=
  box27034_6_gram209_run0_eq

def box27034_6_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram209_run0 0 0 4 6 (-113219021286511) false).map Grid.toRows)
def box27034_6_gram209_left : Option (Grid 12) := box27034_6_gram209_leftRows.map Grid.ofRows
theorem box27034_6_gram209_left_eq : splitChild? row27034Orientation.signs box27034_6_gram209_run0 0 0 4 6 (-113219021286511) false = box27034_6_gram209_left := by decide +kernel

def box27034_6_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram209_run0 0 0 4 6 (-113219021286511) true).map Grid.toRows)
def box27034_6_gram209_right : Option (Grid 12) := box27034_6_gram209_rightRows.map Grid.ofRows
theorem box27034_6_gram209_right_eq : splitChild? row27034Orientation.signs box27034_6_gram209_run0 0 0 4 6 (-113219021286511) true = box27034_6_gram209_right := by decide +kernel

theorem box27034_6_gram344_run : box27034_6_gram114_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram114_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram114_right

def box27034_6_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram114_right 0 0 0 6 (113219021286510) false).map Grid.toRows)
def box27034_6_gram344_left : Option (Grid 12) := box27034_6_gram344_leftRows.map Grid.ofRows
theorem box27034_6_gram344_left_eq : splitChild? row27034Orientation.signs box27034_6_gram114_right 0 0 0 6 (113219021286510) false = box27034_6_gram344_left := by decide +kernel

def box27034_6_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram114_right 0 0 0 6 (113219021286510) true).map Grid.toRows)
def box27034_6_gram344_right : Option (Grid 12) := box27034_6_gram344_rightRows.map Grid.ofRows
theorem box27034_6_gram344_right_eq : splitChild? row27034Orientation.signs box27034_6_gram114_right 0 0 0 6 (113219021286510) true = box27034_6_gram344_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
