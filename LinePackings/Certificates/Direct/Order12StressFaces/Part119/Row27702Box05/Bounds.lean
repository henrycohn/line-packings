module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box27702_5_start : Option (Grid 12) := box27702_5_startRows.map Grid.ofRows
theorem box27702_5_start_eq : (some (angleStart row27702Pattern row27702Cuts (205635062673177, 206004498580110))) = box27702_5_start := by decide +kernel

def box27702_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_start.bind (run row27702Orientation.signs 17 0xb296321092b6b2962130321092b6b2962130321092b6b2962130321092b6b386b041))).map Grid.toRows)
def box27702_5_gram0_run0 : Option (Grid 12) := box27702_5_gram0_run0Rows.map Grid.ofRows
theorem box27702_5_gram0_run0_eq : (box27702_5_start.bind (run row27702Orientation.signs 17 0xb296321092b6b2962130321092b6b2962130321092b6b2962130321092b6b386b041)) = box27702_5_gram0_run0 := by decide +kernel

theorem box27702_5_gram0_run : box27702_5_start.bind (run row27702Orientation.signs 17 0xb296321092b6b2962130321092b6b2962130321092b6b2962130321092b6b386b041) = box27702_5_gram0_run0 :=
  box27702_5_gram0_run0_eq

def box27702_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram0_run0 0 0 1 11 (105616240065913) false).map Grid.toRows)
def box27702_5_gram0_left : Option (Grid 12) := box27702_5_gram0_leftRows.map Grid.ofRows
theorem box27702_5_gram0_left_eq : splitChild? row27702Orientation.signs box27702_5_gram0_run0 0 0 1 11 (105616240065913) false = box27702_5_gram0_left := by decide +kernel

def box27702_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram0_run0 0 0 1 11 (105616240065913) true).map Grid.toRows)
def box27702_5_gram0_right : Option (Grid 12) := box27702_5_gram0_rightRows.map Grid.ofRows
theorem box27702_5_gram0_right_eq : splitChild? row27702Orientation.signs box27702_5_gram0_run0 0 0 1 11 (105616240065913) true = box27702_5_gram0_right := by decide +kernel

theorem box27702_5_gram1_run : box27702_5_gram0_left.bind (run row27702Orientation.signs 0 0x0) = box27702_5_gram0_left :=
  run_from_zero row27702Orientation.signs 0 box27702_5_gram0_left

def box27702_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram0_left 0 0 3 11 (-125253412774623) false).map Grid.toRows)
def box27702_5_gram1_left : Option (Grid 12) := box27702_5_gram1_leftRows.map Grid.ofRows
theorem box27702_5_gram1_left_eq : splitChild? row27702Orientation.signs box27702_5_gram0_left 0 0 3 11 (-125253412774623) false = box27702_5_gram1_left := by decide +kernel

def box27702_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram0_left 0 0 3 11 (-125253412774623) true).map Grid.toRows)
def box27702_5_gram1_right : Option (Grid 12) := box27702_5_gram1_rightRows.map Grid.ofRows
theorem box27702_5_gram1_right_eq : splitChild? row27702Orientation.signs box27702_5_gram0_left 0 0 3 11 (-125253412774623) true = box27702_5_gram1_right := by decide +kernel

theorem box27702_5_gram31_run : box27702_5_gram1_right.bind (run row27702Orientation.signs 0 0x0) = box27702_5_gram1_right :=
  run_from_zero row27702Orientation.signs 0 box27702_5_gram1_right

def box27702_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram1_right 0 0 1 11 (62299897151799) false).map Grid.toRows)
def box27702_5_gram31_left : Option (Grid 12) := box27702_5_gram31_leftRows.map Grid.ofRows
theorem box27702_5_gram31_left_eq : splitChild? row27702Orientation.signs box27702_5_gram1_right 0 0 1 11 (62299897151799) false = box27702_5_gram31_left := by decide +kernel

def box27702_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram1_right 0 0 1 11 (62299897151799) true).map Grid.toRows)
def box27702_5_gram31_right : Option (Grid 12) := box27702_5_gram31_rightRows.map Grid.ofRows
theorem box27702_5_gram31_right_eq : splitChild? row27702Orientation.signs box27702_5_gram1_right 0 0 1 11 (62299897151799) true = box27702_5_gram31_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
