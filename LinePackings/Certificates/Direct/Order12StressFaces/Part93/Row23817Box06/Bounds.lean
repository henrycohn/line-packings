module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23817_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box23817_6_start : Option (Grid 12) := box23817_6_startRows.map Grid.ofRows
theorem box23817_6_start_eq : (some (angleStart row23817Pattern row23817Cuts (206004498580110, 206373934487043))) = box23817_6_start := by decide +kernel

def box23817_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_start.bind (run row23817Orientation.signs 1 0xb062))).map Grid.toRows)
def box23817_6_gram0_run0 : Option (Grid 12) := box23817_6_gram0_run0Rows.map Grid.ofRows
theorem box23817_6_gram0_run0_eq : (box23817_6_start.bind (run row23817Orientation.signs 1 0xb062)) = box23817_6_gram0_run0 := by decide +kernel

theorem box23817_6_gram0_run : box23817_6_start.bind (run row23817Orientation.signs 1 0xb062) = box23817_6_gram0_run0 :=
  box23817_6_gram0_run0_eq

def box23817_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram0_run0 0 0 0 7 (131881113786390) false).map Grid.toRows)
def box23817_6_gram0_left : Option (Grid 12) := box23817_6_gram0_leftRows.map Grid.ofRows
theorem box23817_6_gram0_left_eq : splitChild? row23817Orientation.signs box23817_6_gram0_run0 0 0 0 7 (131881113786390) false = box23817_6_gram0_left := by decide +kernel

def box23817_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram0_run0 0 0 0 7 (131881113786390) true).map Grid.toRows)
def box23817_6_gram0_right : Option (Grid 12) := box23817_6_gram0_rightRows.map Grid.ofRows
theorem box23817_6_gram0_right_eq : splitChild? row23817Orientation.signs box23817_6_gram0_run0 0 0 0 7 (131881113786390) true = box23817_6_gram0_right := by decide +kernel

def box23817_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_6_gram0_right.bind (run row23817Orientation.signs 1 0x2130))).map Grid.toRows)
def box23817_6_gram10_run0 : Option (Grid 12) := box23817_6_gram10_run0Rows.map Grid.ofRows
theorem box23817_6_gram10_run0_eq : (box23817_6_gram0_right.bind (run row23817Orientation.signs 1 0x2130)) = box23817_6_gram10_run0 := by decide +kernel

theorem box23817_6_gram10_run : box23817_6_gram0_right.bind (run row23817Orientation.signs 1 0x2130) = box23817_6_gram10_run0 :=
  box23817_6_gram10_run0_eq

def box23817_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram10_run0 0 0 0 7 (169127524136716) false).map Grid.toRows)
def box23817_6_gram10_left : Option (Grid 12) := box23817_6_gram10_leftRows.map Grid.ofRows
theorem box23817_6_gram10_left_eq : splitChild? row23817Orientation.signs box23817_6_gram10_run0 0 0 0 7 (169127524136716) false = box23817_6_gram10_left := by decide +kernel

def box23817_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_6_gram10_run0 0 0 0 7 (169127524136716) true).map Grid.toRows)
def box23817_6_gram10_right : Option (Grid 12) := box23817_6_gram10_rightRows.map Grid.ofRows
theorem box23817_6_gram10_right_eq : splitChild? row23817Orientation.signs box23817_6_gram10_run0 0 0 0 7 (169127524136716) true = box23817_6_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
