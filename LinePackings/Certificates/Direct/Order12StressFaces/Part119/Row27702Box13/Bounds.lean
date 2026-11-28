module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27702_13_start : Option (Grid 12) := box27702_13_startRows.map Grid.ofRows
theorem box27702_13_start_eq : (some (angleStart row27702Pattern row27702Cuts (208590549928640, 208959985835573))) = box27702_13_start := by decide +kernel

def box27702_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_start.bind (run row27702Orientation.signs 10 0xb2962130321092b6b2962130321092b6b296b041))).map Grid.toRows)
def box27702_13_gram0_run0 : Option (Grid 12) := box27702_13_gram0_run0Rows.map Grid.ofRows
theorem box27702_13_gram0_run0_eq : (box27702_13_start.bind (run row27702Orientation.signs 10 0xb2962130321092b6b2962130321092b6b296b041)) = box27702_13_gram0_run0 := by decide +kernel

theorem box27702_13_gram0_run : box27702_13_start.bind (run row27702Orientation.signs 10 0xb2962130321092b6b2962130321092b6b296b041) = box27702_13_gram0_run0 :=
  box27702_13_gram0_run0_eq

def box27702_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram0_run0 0 0 1 11 (106894709063143) false).map Grid.toRows)
def box27702_13_gram0_left : Option (Grid 12) := box27702_13_gram0_leftRows.map Grid.ofRows
theorem box27702_13_gram0_left_eq : splitChild? row27702Orientation.signs box27702_13_gram0_run0 0 0 1 11 (106894709063143) false = box27702_13_gram0_left := by decide +kernel

def box27702_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram0_run0 0 0 1 11 (106894709063143) true).map Grid.toRows)
def box27702_13_gram0_right : Option (Grid 12) := box27702_13_gram0_rightRows.map Grid.ofRows
theorem box27702_13_gram0_right_eq : splitChild? row27702Orientation.signs box27702_13_gram0_run0 0 0 1 11 (106894709063143) true = box27702_13_gram0_right := by decide +kernel

theorem box27702_13_gram1_run : box27702_13_gram0_left.bind (run row27702Orientation.signs 0 0x0) = box27702_13_gram0_left :=
  run_from_zero row27702Orientation.signs 0 box27702_13_gram0_left

def box27702_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram0_left 0 0 3 11 (-129787871000572) false).map Grid.toRows)
def box27702_13_gram1_left : Option (Grid 12) := box27702_13_gram1_leftRows.map Grid.ofRows
theorem box27702_13_gram1_left_eq : splitChild? row27702Orientation.signs box27702_13_gram0_left 0 0 3 11 (-129787871000572) false = box27702_13_gram1_left := by decide +kernel

def box27702_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram0_left 0 0 3 11 (-129787871000572) true).map Grid.toRows)
def box27702_13_gram1_right : Option (Grid 12) := box27702_13_gram1_rightRows.map Grid.ofRows
theorem box27702_13_gram1_right_eq : splitChild? row27702Orientation.signs box27702_13_gram0_left 0 0 3 11 (-129787871000572) true = box27702_13_gram1_right := by decide +kernel

def box27702_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3))).map Grid.toRows)
def box27702_13_gram33_run0 : Option (Grid 12) := box27702_13_gram33_run0Rows.map Grid.ofRows
theorem box27702_13_gram33_run0_eq : (box27702_13_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3)) = box27702_13_gram33_run0 := by decide +kernel

theorem box27702_13_gram33_run : box27702_13_gram1_right.bind (run row27702Orientation.signs 3 0x849343b998b3) = box27702_13_gram33_run0 :=
  box27702_13_gram33_run0_eq

def box27702_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram33_run0 0 0 1 11 (67288500582735) false).map Grid.toRows)
def box27702_13_gram33_left : Option (Grid 12) := box27702_13_gram33_leftRows.map Grid.ofRows
theorem box27702_13_gram33_left_eq : splitChild? row27702Orientation.signs box27702_13_gram33_run0 0 0 1 11 (67288500582735) false = box27702_13_gram33_left := by decide +kernel

def box27702_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram33_run0 0 0 1 11 (67288500582735) true).map Grid.toRows)
def box27702_13_gram33_right : Option (Grid 12) := box27702_13_gram33_rightRows.map Grid.ofRows
theorem box27702_13_gram33_right_eq : splitChild? row27702Orientation.signs box27702_13_gram33_run0 0 0 1 11 (67288500582735) true = box27702_13_gram33_right := by decide +kernel

def box27702_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram33_right.bind (run row27702Orientation.signs 1 0xb041))).map Grid.toRows)
def box27702_13_gram53_run0 : Option (Grid 12) := box27702_13_gram53_run0Rows.map Grid.ofRows
theorem box27702_13_gram53_run0_eq : (box27702_13_gram33_right.bind (run row27702Orientation.signs 1 0xb041)) = box27702_13_gram53_run0 := by decide +kernel

theorem box27702_13_gram53_run : box27702_13_gram33_right.bind (run row27702Orientation.signs 1 0xb041) = box27702_13_gram53_run0 :=
  box27702_13_gram53_run0_eq

def box27702_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram53_run0 0 0 3 11 (-90201813583071) false).map Grid.toRows)
def box27702_13_gram53_left : Option (Grid 12) := box27702_13_gram53_leftRows.map Grid.ofRows
theorem box27702_13_gram53_left_eq : splitChild? row27702Orientation.signs box27702_13_gram53_run0 0 0 3 11 (-90201813583071) false = box27702_13_gram53_left := by decide +kernel

def box27702_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram53_run0 0 0 3 11 (-90201813583071) true).map Grid.toRows)
def box27702_13_gram53_right : Option (Grid 12) := box27702_13_gram53_rightRows.map Grid.ofRows
theorem box27702_13_gram53_right_eq : splitChild? row27702Orientation.signs box27702_13_gram53_run0 0 0 3 11 (-90201813583071) true = box27702_13_gram53_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
