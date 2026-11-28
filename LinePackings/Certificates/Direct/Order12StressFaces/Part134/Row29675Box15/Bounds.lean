module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29675 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29675_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29675Pattern row29675Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box29675_15_start : Option (Grid 12) := box29675_15_startRows.map Grid.ofRows
theorem box29675_15_start_eq : (some (angleStart row29675Pattern row29675Cuts (209329421742506, 209698857649439))) = box29675_15_start := by decide +kernel

def box29675_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_start.bind (run row29675Orientation.signs 7 0xb49181306498b152b0528052a470))).map Grid.toRows)
def box29675_15_gram0_run0 : Option (Grid 12) := box29675_15_gram0_run0Rows.map Grid.ofRows
theorem box29675_15_gram0_run0_eq : (box29675_15_start.bind (run row29675Orientation.signs 7 0xb49181306498b152b0528052a470)) = box29675_15_gram0_run0 := by decide +kernel

theorem box29675_15_gram0_run : box29675_15_start.bind (run row29675Orientation.signs 7 0xb49181306498b152b0528052a470) = box29675_15_gram0_run0 :=
  box29675_15_gram0_run0_eq

def box29675_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram0_run0 0 0 1 8 (-112814962280857) false).map Grid.toRows)
def box29675_15_gram0_left : Option (Grid 12) := box29675_15_gram0_leftRows.map Grid.ofRows
theorem box29675_15_gram0_left_eq : splitChild? row29675Orientation.signs box29675_15_gram0_run0 0 0 1 8 (-112814962280857) false = box29675_15_gram0_left := by decide +kernel

def box29675_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram0_run0 0 0 1 8 (-112814962280857) true).map Grid.toRows)
def box29675_15_gram0_right : Option (Grid 12) := box29675_15_gram0_rightRows.map Grid.ofRows
theorem box29675_15_gram0_right_eq : splitChild? row29675Orientation.signs box29675_15_gram0_run0 0 0 1 8 (-112814962280857) true = box29675_15_gram0_right := by decide +kernel

theorem box29675_15_gram2_run : box29675_15_gram0_right.bind (run row29675Orientation.signs 0 0x0) = box29675_15_gram0_right :=
  run_from_zero row29675Orientation.signs 0 box29675_15_gram0_right

def box29675_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram0_right 0 0 0 8 (115906242516301) false).map Grid.toRows)
def box29675_15_gram2_left : Option (Grid 12) := box29675_15_gram2_leftRows.map Grid.ofRows
theorem box29675_15_gram2_left_eq : splitChild? row29675Orientation.signs box29675_15_gram0_right 0 0 0 8 (115906242516301) false = box29675_15_gram2_left := by decide +kernel

def box29675_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram0_right 0 0 0 8 (115906242516301) true).map Grid.toRows)
def box29675_15_gram2_right : Option (Grid 12) := box29675_15_gram2_rightRows.map Grid.ofRows
theorem box29675_15_gram2_right_eq : splitChild? row29675Orientation.signs box29675_15_gram0_right 0 0 0 8 (115906242516301) true = box29675_15_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
