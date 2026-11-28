module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21110 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21110_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21110Pattern row21110Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box21110_3_start : Option (Grid 12) := box21110_3_startRows.map Grid.ofRows
theorem box21110_3_start_eq : (some (angleStart row21110Pattern row21110Cuts (204896190859312, 205265626766245))) = box21110_3_start := by decide +kernel

def box21110_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_start.bind (run row21110Orientation.signs 13 0x5432321021533210846342532153904385316340213063103210))).map Grid.toRows)
def box21110_3_gram0_run0 : Option (Grid 12) := box21110_3_gram0_run0Rows.map Grid.ofRows
theorem box21110_3_gram0_run0_eq : (box21110_3_start.bind (run row21110Orientation.signs 13 0x5432321021533210846342532153904385316340213063103210)) = box21110_3_gram0_run0 := by decide +kernel

theorem box21110_3_gram0_run : box21110_3_start.bind (run row21110Orientation.signs 13 0x5432321021533210846342532153904385316340213063103210) = box21110_3_gram0_run0 :=
  box21110_3_gram0_run0_eq

def box21110_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram0_run0 0 0 0 7 (125386330179920) false).map Grid.toRows)
def box21110_3_gram0_left : Option (Grid 12) := box21110_3_gram0_leftRows.map Grid.ofRows
theorem box21110_3_gram0_left_eq : splitChild? row21110Orientation.signs box21110_3_gram0_run0 0 0 0 7 (125386330179920) false = box21110_3_gram0_left := by decide +kernel

def box21110_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram0_run0 0 0 0 7 (125386330179920) true).map Grid.toRows)
def box21110_3_gram0_right : Option (Grid 12) := box21110_3_gram0_rightRows.map Grid.ofRows
theorem box21110_3_gram0_right_eq : splitChild? row21110Orientation.signs box21110_3_gram0_run0 0 0 0 7 (125386330179920) true = box21110_3_gram0_right := by decide +kernel

theorem box21110_3_gram4_run : box21110_3_gram0_right.bind (run row21110Orientation.signs 0 0x0) = box21110_3_gram0_right :=
  run_from_zero row21110Orientation.signs 0 box21110_3_gram0_right

def box21110_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram0_right 0 0 0 7 (165325978473082) false).map Grid.toRows)
def box21110_3_gram4_left : Option (Grid 12) := box21110_3_gram4_leftRows.map Grid.ofRows
theorem box21110_3_gram4_left_eq : splitChild? row21110Orientation.signs box21110_3_gram0_right 0 0 0 7 (165325978473082) false = box21110_3_gram4_left := by decide +kernel

def box21110_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram0_right 0 0 0 7 (165325978473082) true).map Grid.toRows)
def box21110_3_gram4_right : Option (Grid 12) := box21110_3_gram4_rightRows.map Grid.ofRows
theorem box21110_3_gram4_right_eq : splitChild? row21110Orientation.signs box21110_3_gram0_right 0 0 0 7 (165325978473082) true = box21110_3_gram4_right := by decide +kernel

theorem box21110_3_gram16_run : box21110_3_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_3_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_3_gram4_right

def box21110_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram4_right 0 0 1 2 (78904284305223) false).map Grid.toRows)
def box21110_3_gram16_left : Option (Grid 12) := box21110_3_gram16_leftRows.map Grid.ofRows
theorem box21110_3_gram16_left_eq : splitChild? row21110Orientation.signs box21110_3_gram4_right 0 0 1 2 (78904284305223) false = box21110_3_gram16_left := by decide +kernel

def box21110_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram4_right 0 0 1 2 (78904284305223) true).map Grid.toRows)
def box21110_3_gram16_right : Option (Grid 12) := box21110_3_gram16_rightRows.map Grid.ofRows
theorem box21110_3_gram16_right_eq : splitChild? row21110Orientation.signs box21110_3_gram4_right 0 0 1 2 (78904284305223) true = box21110_3_gram16_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
