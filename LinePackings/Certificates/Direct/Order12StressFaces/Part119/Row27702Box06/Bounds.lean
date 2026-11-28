module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box27702_6_start : Option (Grid 12) := box27702_6_startRows.map Grid.ofRows
theorem box27702_6_start_eq : (some (angleStart row27702Pattern row27702Cuts (206004498580110, 206373934487043))) = box27702_6_start := by decide +kernel

def box27702_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_start.bind (run row27702Orientation.signs 15 0xb296321092b6b2962130321092b6b2962130321092b6b2962130b386b041))).map Grid.toRows)
def box27702_6_gram0_run0 : Option (Grid 12) := box27702_6_gram0_run0Rows.map Grid.ofRows
theorem box27702_6_gram0_run0_eq : (box27702_6_start.bind (run row27702Orientation.signs 15 0xb296321092b6b2962130321092b6b2962130321092b6b2962130b386b041)) = box27702_6_gram0_run0 := by decide +kernel

theorem box27702_6_gram0_run : box27702_6_start.bind (run row27702Orientation.signs 15 0xb296321092b6b2962130321092b6b2962130321092b6b2962130b386b041) = box27702_6_gram0_run0 :=
  box27702_6_gram0_run0_eq

def box27702_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram0_run0 0 0 1 11 (105794334605112) false).map Grid.toRows)
def box27702_6_gram0_left : Option (Grid 12) := box27702_6_gram0_leftRows.map Grid.ofRows
theorem box27702_6_gram0_left_eq : splitChild? row27702Orientation.signs box27702_6_gram0_run0 0 0 1 11 (105794334605112) false = box27702_6_gram0_left := by decide +kernel

def box27702_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram0_run0 0 0 1 11 (105794334605112) true).map Grid.toRows)
def box27702_6_gram0_right : Option (Grid 12) := box27702_6_gram0_rightRows.map Grid.ofRows
theorem box27702_6_gram0_right_eq : splitChild? row27702Orientation.signs box27702_6_gram0_run0 0 0 1 11 (105794334605112) true = box27702_6_gram0_right := by decide +kernel

theorem box27702_6_gram1_run : box27702_6_gram0_left.bind (run row27702Orientation.signs 0 0x0) = box27702_6_gram0_left :=
  run_from_zero row27702Orientation.signs 0 box27702_6_gram0_left

def box27702_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram0_left 0 0 3 11 (-125815610414991) false).map Grid.toRows)
def box27702_6_gram1_left : Option (Grid 12) := box27702_6_gram1_leftRows.map Grid.ofRows
theorem box27702_6_gram1_left_eq : splitChild? row27702Orientation.signs box27702_6_gram0_left 0 0 3 11 (-125815610414991) false = box27702_6_gram1_left := by decide +kernel

def box27702_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram0_left 0 0 3 11 (-125815610414991) true).map Grid.toRows)
def box27702_6_gram1_right : Option (Grid 12) := box27702_6_gram1_rightRows.map Grid.ofRows
theorem box27702_6_gram1_right_eq : splitChild? row27702Orientation.signs box27702_6_gram0_left 0 0 3 11 (-125815610414991) true = box27702_6_gram1_right := by decide +kernel

theorem box27702_6_gram33_run : box27702_6_gram1_right.bind (run row27702Orientation.signs 0 0x0) = box27702_6_gram1_right :=
  run_from_zero row27702Orientation.signs 0 box27702_6_gram1_right

def box27702_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram1_right 0 0 1 11 (62929221345545) false).map Grid.toRows)
def box27702_6_gram33_left : Option (Grid 12) := box27702_6_gram33_leftRows.map Grid.ofRows
theorem box27702_6_gram33_left_eq : splitChild? row27702Orientation.signs box27702_6_gram1_right 0 0 1 11 (62929221345545) false = box27702_6_gram33_left := by decide +kernel

def box27702_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram1_right 0 0 1 11 (62929221345545) true).map Grid.toRows)
def box27702_6_gram33_right : Option (Grid 12) := box27702_6_gram33_rightRows.map Grid.ofRows
theorem box27702_6_gram33_right_eq : splitChild? row27702Orientation.signs box27702_6_gram1_right 0 0 1 11 (62929221345545) true = box27702_6_gram33_right := by decide +kernel

def box27702_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram33_right.bind (run row27702Orientation.signs 2 0x61b8b041))).map Grid.toRows)
def box27702_6_gram43_run0 : Option (Grid 12) := box27702_6_gram43_run0Rows.map Grid.ofRows
theorem box27702_6_gram43_run0_eq : (box27702_6_gram33_right.bind (run row27702Orientation.signs 2 0x61b8b041)) = box27702_6_gram43_run0 := by decide +kernel

theorem box27702_6_gram43_run : box27702_6_gram33_right.bind (run row27702Orientation.signs 2 0x61b8b041) = box27702_6_gram43_run0 :=
  box27702_6_gram43_run0_eq

def box27702_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram43_run0 0 0 3 11 (-85536448378965) false).map Grid.toRows)
def box27702_6_gram43_left : Option (Grid 12) := box27702_6_gram43_leftRows.map Grid.ofRows
theorem box27702_6_gram43_left_eq : splitChild? row27702Orientation.signs box27702_6_gram43_run0 0 0 3 11 (-85536448378965) false = box27702_6_gram43_left := by decide +kernel

def box27702_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram43_run0 0 0 3 11 (-85536448378965) true).map Grid.toRows)
def box27702_6_gram43_right : Option (Grid 12) := box27702_6_gram43_rightRows.map Grid.ofRows
theorem box27702_6_gram43_right_eq : splitChild? row27702Orientation.signs box27702_6_gram43_run0 0 0 3 11 (-85536448378965) true = box27702_6_gram43_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
