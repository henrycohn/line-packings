module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box23068_6_start : Option (Grid 12) := box23068_6_startRows.map Grid.ofRows
theorem box23068_6_start_eq : (some (angleStart row23068Pattern row23068Cuts (206004498580110, 206373934487043))) = box23068_6_start := by decide +kernel

def box23068_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_start.bind (run row23068Orientation.signs 17 0x71207094215370327460213032102153703221303210a2732153b481769043903270))).map Grid.toRows)
def box23068_6_gram0_run0 : Option (Grid 12) := box23068_6_gram0_run0Rows.map Grid.ofRows
theorem box23068_6_gram0_run0_eq : (box23068_6_start.bind (run row23068Orientation.signs 17 0x71207094215370327460213032102153703221303210a2732153b481769043903270)) = box23068_6_gram0_run0 := by decide +kernel

theorem box23068_6_gram0_run : box23068_6_start.bind (run row23068Orientation.signs 17 0x71207094215370327460213032102153703221303210a2732153b481769043903270) = box23068_6_gram0_run0 :=
  box23068_6_gram0_run0_eq

def box23068_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram0_run0 0 0 1 11 (81121802465142) false).map Grid.toRows)
def box23068_6_gram0_left : Option (Grid 12) := box23068_6_gram0_leftRows.map Grid.ofRows
theorem box23068_6_gram0_left_eq : splitChild? row23068Orientation.signs box23068_6_gram0_run0 0 0 1 11 (81121802465142) false = box23068_6_gram0_left := by decide +kernel

def box23068_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram0_run0 0 0 1 11 (81121802465142) true).map Grid.toRows)
def box23068_6_gram0_right : Option (Grid 12) := box23068_6_gram0_rightRows.map Grid.ofRows
theorem box23068_6_gram0_right_eq : splitChild? row23068Orientation.signs box23068_6_gram0_run0 0 0 1 11 (81121802465142) true = box23068_6_gram0_right := by decide +kernel

def box23068_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram0_left.bind (run row23068Orientation.signs 8 0x50212130321021533210215321303210))).map Grid.toRows)
def box23068_6_gram1_run0 : Option (Grid 12) := box23068_6_gram1_run0Rows.map Grid.ofRows
theorem box23068_6_gram1_run0_eq : (box23068_6_gram0_left.bind (run row23068Orientation.signs 8 0x50212130321021533210215321303210)) = box23068_6_gram1_run0 := by decide +kernel

theorem box23068_6_gram1_run : box23068_6_gram0_left.bind (run row23068Orientation.signs 8 0x50212130321021533210215321303210) = box23068_6_gram1_run0 :=
  box23068_6_gram1_run0_eq

def box23068_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram1_run0 0 0 0 5 (163333357309394) false).map Grid.toRows)
def box23068_6_gram1_left : Option (Grid 12) := box23068_6_gram1_leftRows.map Grid.ofRows
theorem box23068_6_gram1_left_eq : splitChild? row23068Orientation.signs box23068_6_gram1_run0 0 0 0 5 (163333357309394) false = box23068_6_gram1_left := by decide +kernel

def box23068_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram1_run0 0 0 0 5 (163333357309394) true).map Grid.toRows)
def box23068_6_gram1_right : Option (Grid 12) := box23068_6_gram1_rightRows.map Grid.ofRows
theorem box23068_6_gram1_right_eq : splitChild? row23068Orientation.signs box23068_6_gram1_run0 0 0 0 5 (163333357309394) true = box23068_6_gram1_right := by decide +kernel

theorem box23068_6_gram3_run : box23068_6_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_6_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_6_gram1_right

def box23068_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram1_right 0 0 1 11 (50592955275560) false).map Grid.toRows)
def box23068_6_gram3_left : Option (Grid 12) := box23068_6_gram3_leftRows.map Grid.ofRows
theorem box23068_6_gram3_left_eq : splitChild? row23068Orientation.signs box23068_6_gram1_right 0 0 1 11 (50592955275560) false = box23068_6_gram3_left := by decide +kernel

def box23068_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram1_right 0 0 1 11 (50592955275560) true).map Grid.toRows)
def box23068_6_gram3_right : Option (Grid 12) := box23068_6_gram3_rightRows.map Grid.ofRows
theorem box23068_6_gram3_right_eq : splitChild? row23068Orientation.signs box23068_6_gram1_right 0 0 1 11 (50592955275560) true = box23068_6_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
