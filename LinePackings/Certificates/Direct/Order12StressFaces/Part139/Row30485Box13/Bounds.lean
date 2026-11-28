module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30485_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30485_13_start : Option (Grid 12) := box30485_13_startRows.map Grid.ofRows
theorem box30485_13_start_eq : (some (angleStart row30485Pattern row30485Cuts (208590549928640, 208959985835573))) = box30485_13_start := by decide +kernel

def box30485_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_start.bind (run row30485Orientation.signs 4 0x5497a39760825082))).map Grid.toRows)
def box30485_13_gram0_run0 : Option (Grid 12) := box30485_13_gram0_run0Rows.map Grid.ofRows
theorem box30485_13_gram0_run0_eq : (box30485_13_start.bind (run row30485Orientation.signs 4 0x5497a39760825082)) = box30485_13_gram0_run0 := by decide +kernel

theorem box30485_13_gram0_run : box30485_13_start.bind (run row30485Orientation.signs 4 0x5497a39760825082) = box30485_13_gram0_run0 :=
  box30485_13_gram0_run0_eq

def box30485_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram0_run0 0 0 5 6 (111678930471587) false).map Grid.toRows)
def box30485_13_gram0_left : Option (Grid 12) := box30485_13_gram0_leftRows.map Grid.ofRows
theorem box30485_13_gram0_left_eq : splitChild? row30485Orientation.signs box30485_13_gram0_run0 0 0 5 6 (111678930471587) false = box30485_13_gram0_left := by decide +kernel

def box30485_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram0_run0 0 0 5 6 (111678930471587) true).map Grid.toRows)
def box30485_13_gram0_right : Option (Grid 12) := box30485_13_gram0_rightRows.map Grid.ofRows
theorem box30485_13_gram0_right_eq : splitChild? row30485Orientation.signs box30485_13_gram0_run0 0 0 5 6 (111678930471587) true = box30485_13_gram0_right := by decide +kernel

def box30485_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062))).map Grid.toRows)
def box30485_13_gram1_run0 : Option (Grid 12) := box30485_13_gram1_run0Rows.map Grid.ofRows
theorem box30485_13_gram1_run0_eq : (box30485_13_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062)) = box30485_13_gram1_run0 := by decide +kernel

theorem box30485_13_gram1_run : box30485_13_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062) = box30485_13_gram1_run0 :=
  box30485_13_gram1_run0_eq

def box30485_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram1_run0 0 0 4 5 (96455493595634) false).map Grid.toRows)
def box30485_13_gram1_left : Option (Grid 12) := box30485_13_gram1_leftRows.map Grid.ofRows
theorem box30485_13_gram1_left_eq : splitChild? row30485Orientation.signs box30485_13_gram1_run0 0 0 4 5 (96455493595634) false = box30485_13_gram1_left := by decide +kernel

def box30485_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram1_run0 0 0 4 5 (96455493595634) true).map Grid.toRows)
def box30485_13_gram1_right : Option (Grid 12) := box30485_13_gram1_rightRows.map Grid.ofRows
theorem box30485_13_gram1_right_eq : splitChild? row30485Orientation.signs box30485_13_gram1_run0 0 0 4 5 (96455493595634) true = box30485_13_gram1_right := by decide +kernel

theorem box30485_13_gram2_run : box30485_13_gram1_left.bind (run row30485Orientation.signs 0 0x0) = box30485_13_gram1_left :=
  run_from_zero row30485Orientation.signs 0 box30485_13_gram1_left

def box30485_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram1_left 0 0 5 6 (71681346306827) false).map Grid.toRows)
def box30485_13_gram2_left : Option (Grid 12) := box30485_13_gram2_leftRows.map Grid.ofRows
theorem box30485_13_gram2_left_eq : splitChild? row30485Orientation.signs box30485_13_gram1_left 0 0 5 6 (71681346306827) false = box30485_13_gram2_left := by decide +kernel

def box30485_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram1_left 0 0 5 6 (71681346306827) true).map Grid.toRows)
def box30485_13_gram2_right : Option (Grid 12) := box30485_13_gram2_rightRows.map Grid.ofRows
theorem box30485_13_gram2_right_eq : splitChild? row30485Orientation.signs box30485_13_gram1_left 0 0 5 6 (71681346306827) true = box30485_13_gram2_right := by decide +kernel

def box30485_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram2_right.bind (run row30485Orientation.signs 1 0xb265))).map Grid.toRows)
def box30485_13_gram4_run0 : Option (Grid 12) := box30485_13_gram4_run0Rows.map Grid.ofRows
theorem box30485_13_gram4_run0_eq : (box30485_13_gram2_right.bind (run row30485Orientation.signs 1 0xb265)) = box30485_13_gram4_run0 := by decide +kernel

theorem box30485_13_gram4_run : box30485_13_gram2_right.bind (run row30485Orientation.signs 1 0xb265) = box30485_13_gram4_run0 :=
  box30485_13_gram4_run0_eq

def box30485_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram4_run0 0 0 4 5 (62068892848981) false).map Grid.toRows)
def box30485_13_gram4_left : Option (Grid 12) := box30485_13_gram4_leftRows.map Grid.ofRows
theorem box30485_13_gram4_left_eq : splitChild? row30485Orientation.signs box30485_13_gram4_run0 0 0 4 5 (62068892848981) false = box30485_13_gram4_left := by decide +kernel

def box30485_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram4_run0 0 0 4 5 (62068892848981) true).map Grid.toRows)
def box30485_13_gram4_right : Option (Grid 12) := box30485_13_gram4_rightRows.map Grid.ofRows
theorem box30485_13_gram4_right_eq : splitChild? row30485Orientation.signs box30485_13_gram4_run0 0 0 4 5 (62068892848981) true = box30485_13_gram4_right := by decide +kernel

def box30485_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_13_gram4_left.bind (run row30485Orientation.signs 4 0xb475b7a9b7627654))).map Grid.toRows)
def box30485_13_gram5_run0 : Option (Grid 12) := box30485_13_gram5_run0Rows.map Grid.ofRows
theorem box30485_13_gram5_run0_eq : (box30485_13_gram4_left.bind (run row30485Orientation.signs 4 0xb475b7a9b7627654)) = box30485_13_gram5_run0 := by decide +kernel

theorem box30485_13_gram5_run : box30485_13_gram4_left.bind (run row30485Orientation.signs 4 0xb475b7a9b7627654) = box30485_13_gram5_run0 :=
  box30485_13_gram5_run0_eq

def box30485_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram5_run0 0 0 5 6 (91680138389207) false).map Grid.toRows)
def box30485_13_gram5_left : Option (Grid 12) := box30485_13_gram5_leftRows.map Grid.ofRows
theorem box30485_13_gram5_left_eq : splitChild? row30485Orientation.signs box30485_13_gram5_run0 0 0 5 6 (91680138389207) false = box30485_13_gram5_left := by decide +kernel

def box30485_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_13_gram5_run0 0 0 5 6 (91680138389207) true).map Grid.toRows)
def box30485_13_gram5_right : Option (Grid 12) := box30485_13_gram5_rightRows.map Grid.ofRows
theorem box30485_13_gram5_right_eq : splitChild? row30485Orientation.signs box30485_13_gram5_run0 0 0 5 6 (91680138389207) true = box30485_13_gram5_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
