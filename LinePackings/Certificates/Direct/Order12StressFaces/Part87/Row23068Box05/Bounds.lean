module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box23068_5_start : Option (Grid 12) := box23068_5_startRows.map Grid.ofRows
theorem box23068_5_start_eq : (some (angleStart row23068Pattern row23068Cuts (205635062673177, 206004498580110))) = box23068_5_start := by decide +kernel

def box23068_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_start.bind (run row23068Orientation.signs 19 0x71207094215370327460213032102153703221303210213032102153b481a531769043903270))).map Grid.toRows)
def box23068_5_gram0_run0 : Option (Grid 12) := box23068_5_gram0_run0Rows.map Grid.ofRows
theorem box23068_5_gram0_run0_eq : (box23068_5_start.bind (run row23068Orientation.signs 19 0x71207094215370327460213032102153703221303210213032102153b481a531769043903270)) = box23068_5_gram0_run0 := by decide +kernel

theorem box23068_5_gram0_run : box23068_5_start.bind (run row23068Orientation.signs 19 0x71207094215370327460213032102153703221303210213032102153b481a531769043903270) = box23068_5_gram0_run0 :=
  box23068_5_gram0_run0_eq

def box23068_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram0_run0 0 0 1 11 (80646565814082) false).map Grid.toRows)
def box23068_5_gram0_left : Option (Grid 12) := box23068_5_gram0_leftRows.map Grid.ofRows
theorem box23068_5_gram0_left_eq : splitChild? row23068Orientation.signs box23068_5_gram0_run0 0 0 1 11 (80646565814082) false = box23068_5_gram0_left := by decide +kernel

def box23068_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram0_run0 0 0 1 11 (80646565814082) true).map Grid.toRows)
def box23068_5_gram0_right : Option (Grid 12) := box23068_5_gram0_rightRows.map Grid.ofRows
theorem box23068_5_gram0_right_eq : splitChild? row23068Orientation.signs box23068_5_gram0_run0 0 0 1 11 (80646565814082) true = box23068_5_gram0_right := by decide +kernel

def box23068_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram0_left.bind (run row23068Orientation.signs 3 0x502121303210))).map Grid.toRows)
def box23068_5_gram1_run0 : Option (Grid 12) := box23068_5_gram1_run0Rows.map Grid.ofRows
theorem box23068_5_gram1_run0_eq : (box23068_5_gram0_left.bind (run row23068Orientation.signs 3 0x502121303210)) = box23068_5_gram1_run0 := by decide +kernel

theorem box23068_5_gram1_run : box23068_5_gram0_left.bind (run row23068Orientation.signs 3 0x502121303210) = box23068_5_gram1_run0 :=
  box23068_5_gram1_run0_eq

def box23068_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram1_run0 0 0 0 5 (162939057445933) false).map Grid.toRows)
def box23068_5_gram1_left : Option (Grid 12) := box23068_5_gram1_leftRows.map Grid.ofRows
theorem box23068_5_gram1_left_eq : splitChild? row23068Orientation.signs box23068_5_gram1_run0 0 0 0 5 (162939057445933) false = box23068_5_gram1_left := by decide +kernel

def box23068_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram1_run0 0 0 0 5 (162939057445933) true).map Grid.toRows)
def box23068_5_gram1_right : Option (Grid 12) := box23068_5_gram1_rightRows.map Grid.ofRows
theorem box23068_5_gram1_right_eq : splitChild? row23068Orientation.signs box23068_5_gram1_run0 0 0 0 5 (162939057445933) true = box23068_5_gram1_right := by decide +kernel

theorem box23068_5_gram3_run : box23068_5_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_5_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_5_gram1_right

def box23068_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram1_right 0 0 1 11 (49815060025884) false).map Grid.toRows)
def box23068_5_gram3_left : Option (Grid 12) := box23068_5_gram3_leftRows.map Grid.ofRows
theorem box23068_5_gram3_left_eq : splitChild? row23068Orientation.signs box23068_5_gram1_right 0 0 1 11 (49815060025884) false = box23068_5_gram3_left := by decide +kernel

def box23068_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram1_right 0 0 1 11 (49815060025884) true).map Grid.toRows)
def box23068_5_gram3_right : Option (Grid 12) := box23068_5_gram3_rightRows.map Grid.ofRows
theorem box23068_5_gram3_right_eq : splitChild? row23068Orientation.signs box23068_5_gram1_right 0 0 1 11 (49815060025884) true = box23068_5_gram3_right := by decide +kernel

def box23068_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram0_right.bind (run row23068Orientation.signs 4 0xba81502121303210))).map Grid.toRows)
def box23068_5_gram28_run0 : Option (Grid 12) := box23068_5_gram28_run0Rows.map Grid.ofRows
theorem box23068_5_gram28_run0_eq : (box23068_5_gram0_right.bind (run row23068Orientation.signs 4 0xba81502121303210)) = box23068_5_gram28_run0 := by decide +kernel

theorem box23068_5_gram28_run : box23068_5_gram0_right.bind (run row23068Orientation.signs 4 0xba81502121303210) = box23068_5_gram28_run0 :=
  box23068_5_gram28_run0_eq

def box23068_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram28_run0 0 0 0 5 (162939057445933) false).map Grid.toRows)
def box23068_5_gram28_left : Option (Grid 12) := box23068_5_gram28_leftRows.map Grid.ofRows
theorem box23068_5_gram28_left_eq : splitChild? row23068Orientation.signs box23068_5_gram28_run0 0 0 0 5 (162939057445933) false = box23068_5_gram28_left := by decide +kernel

def box23068_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram28_run0 0 0 0 5 (162939057445933) true).map Grid.toRows)
def box23068_5_gram28_right : Option (Grid 12) := box23068_5_gram28_rightRows.map Grid.ofRows
theorem box23068_5_gram28_right_eq : splitChild? row23068Orientation.signs box23068_5_gram28_run0 0 0 0 5 (162939057445933) true = box23068_5_gram28_right := by decide +kernel

def box23068_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_5_gram28_right.bind (run row23068Orientation.signs 8 0x91737132321021532130321021535310))).map Grid.toRows)
def box23068_5_gram30_run0 : Option (Grid 12) := box23068_5_gram30_run0Rows.map Grid.ofRows
theorem box23068_5_gram30_run0_eq : (box23068_5_gram28_right.bind (run row23068Orientation.signs 8 0x91737132321021532130321021535310)) = box23068_5_gram30_run0 := by decide +kernel

theorem box23068_5_gram30_run : box23068_5_gram28_right.bind (run row23068Orientation.signs 8 0x91737132321021532130321021535310) = box23068_5_gram30_run0 :=
  box23068_5_gram30_run0_eq

def box23068_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram30_run0 0 0 1 11 (110171551885461) false).map Grid.toRows)
def box23068_5_gram30_left : Option (Grid 12) := box23068_5_gram30_leftRows.map Grid.ofRows
theorem box23068_5_gram30_left_eq : splitChild? row23068Orientation.signs box23068_5_gram30_run0 0 0 1 11 (110171551885461) false = box23068_5_gram30_left := by decide +kernel

def box23068_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_5_gram30_run0 0 0 1 11 (110171551885461) true).map Grid.toRows)
def box23068_5_gram30_right : Option (Grid 12) := box23068_5_gram30_rightRows.map Grid.ofRows
theorem box23068_5_gram30_right_eq : splitChild? row23068Orientation.signs box23068_5_gram30_run0 0 0 1 11 (110171551885461) true = box23068_5_gram30_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
