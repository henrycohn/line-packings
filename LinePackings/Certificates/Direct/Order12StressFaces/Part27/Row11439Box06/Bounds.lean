module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11439 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11439_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11439Pattern row11439Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box11439_6_start : Option (Grid 12) := box11439_6_startRows.map Grid.ofRows
theorem box11439_6_start_eq : (some (angleStart row11439Pattern row11439Cuts (206004498580110, 206373934487043))) = box11439_6_start := by decide +kernel

def box11439_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_start.bind (run row11439Orientation.signs 4 0x4031213063723270))).map Grid.toRows)
def box11439_6_gram0_run0 : Option (Grid 12) := box11439_6_gram0_run0Rows.map Grid.ofRows
theorem box11439_6_gram0_run0_eq : (box11439_6_start.bind (run row11439Orientation.signs 4 0x4031213063723270)) = box11439_6_gram0_run0 := by decide +kernel

theorem box11439_6_gram0_run : box11439_6_start.bind (run row11439Orientation.signs 4 0x4031213063723270) = box11439_6_gram0_run0 :=
  box11439_6_gram0_run0_eq

def box11439_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram0_run0 0 0 3 5 (-113219021286511) false).map Grid.toRows)
def box11439_6_gram0_left : Option (Grid 12) := box11439_6_gram0_leftRows.map Grid.ofRows
theorem box11439_6_gram0_left_eq : splitChild? row11439Orientation.signs box11439_6_gram0_run0 0 0 3 5 (-113219021286511) false = box11439_6_gram0_left := by decide +kernel

def box11439_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram0_run0 0 0 3 5 (-113219021286511) true).map Grid.toRows)
def box11439_6_gram0_right : Option (Grid 12) := box11439_6_gram0_rightRows.map Grid.ofRows
theorem box11439_6_gram0_right_eq : splitChild? row11439Orientation.signs box11439_6_gram0_run0 0 0 3 5 (-113219021286511) true = box11439_6_gram0_right := by decide +kernel

theorem box11439_6_gram16_run : box11439_6_gram0_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram0_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram0_right

def box11439_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram0_right 0 0 3 10 (-113219021286511) false).map Grid.toRows)
def box11439_6_gram16_left : Option (Grid 12) := box11439_6_gram16_leftRows.map Grid.ofRows
theorem box11439_6_gram16_left_eq : splitChild? row11439Orientation.signs box11439_6_gram0_right 0 0 3 10 (-113219021286511) false = box11439_6_gram16_left := by decide +kernel

def box11439_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram0_right 0 0 3 10 (-113219021286511) true).map Grid.toRows)
def box11439_6_gram16_right : Option (Grid 12) := box11439_6_gram16_rightRows.map Grid.ofRows
theorem box11439_6_gram16_right_eq : splitChild? row11439Orientation.signs box11439_6_gram0_right 0 0 3 10 (-113219021286511) true = box11439_6_gram16_right := by decide +kernel

theorem box11439_6_gram17_run : box11439_6_gram16_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram16_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram16_left

def box11439_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram16_left 0 0 0 5 (113065928756824) false).map Grid.toRows)
def box11439_6_gram17_left : Option (Grid 12) := box11439_6_gram17_leftRows.map Grid.ofRows
theorem box11439_6_gram17_left_eq : splitChild? row11439Orientation.signs box11439_6_gram16_left 0 0 0 5 (113065928756824) false = box11439_6_gram17_left := by decide +kernel

def box11439_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram16_left 0 0 0 5 (113065928756824) true).map Grid.toRows)
def box11439_6_gram17_right : Option (Grid 12) := box11439_6_gram17_rightRows.map Grid.ofRows
theorem box11439_6_gram17_right_eq : splitChild? row11439Orientation.signs box11439_6_gram16_left 0 0 0 5 (113065928756824) true = box11439_6_gram17_right := by decide +kernel

theorem box11439_6_gram18_run : box11439_6_gram17_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram17_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram17_left

def box11439_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram17_left 0 0 3 5 (-66641564686245) false).map Grid.toRows)
def box11439_6_gram18_left : Option (Grid 12) := box11439_6_gram18_leftRows.map Grid.ofRows
theorem box11439_6_gram18_left_eq : splitChild? row11439Orientation.signs box11439_6_gram17_left 0 0 3 5 (-66641564686245) false = box11439_6_gram18_left := by decide +kernel

def box11439_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram17_left 0 0 3 5 (-66641564686245) true).map Grid.toRows)
def box11439_6_gram18_right : Option (Grid 12) := box11439_6_gram18_rightRows.map Grid.ofRows
theorem box11439_6_gram18_right_eq : splitChild? row11439Orientation.signs box11439_6_gram17_left 0 0 3 5 (-66641564686245) true = box11439_6_gram18_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
