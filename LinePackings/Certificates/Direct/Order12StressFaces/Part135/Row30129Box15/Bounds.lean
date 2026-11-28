module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30129_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30129Pattern row30129Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30129_15_start : Option (Grid 12) := box30129_15_startRows.map Grid.ofRows
theorem box30129_15_start_eq : (some (angleStart row30129Pattern row30129Cuts (209329421742506, 209698857649439))) = box30129_15_start := by decide +kernel

def box30129_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_start.bind (run row30129Orientation.signs 6 0x85baa6b5a2b582b565b254a1))).map Grid.toRows)
def box30129_15_gram0_run0 : Option (Grid 12) := box30129_15_gram0_run0Rows.map Grid.ofRows
theorem box30129_15_gram0_run0_eq : (box30129_15_start.bind (run row30129Orientation.signs 6 0x85baa6b5a2b582b565b254a1)) = box30129_15_gram0_run0 := by decide +kernel

theorem box30129_15_gram0_run : box30129_15_start.bind (run row30129Orientation.signs 6 0x85baa6b5a2b582b565b254a1) = box30129_15_gram0_run0 :=
  box30129_15_gram0_run0_eq

def box30129_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram0_run0 0 0 2 8 (-75234492447175) false).map Grid.toRows)
def box30129_15_gram0_left : Option (Grid 12) := box30129_15_gram0_leftRows.map Grid.ofRows
theorem box30129_15_gram0_left_eq : splitChild? row30129Orientation.signs box30129_15_gram0_run0 0 0 2 8 (-75234492447175) false = box30129_15_gram0_left := by decide +kernel

def box30129_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram0_run0 0 0 2 8 (-75234492447175) true).map Grid.toRows)
def box30129_15_gram0_right : Option (Grid 12) := box30129_15_gram0_rightRows.map Grid.ofRows
theorem box30129_15_gram0_right_eq : splitChild? row30129Orientation.signs box30129_15_gram0_run0 0 0 2 8 (-75234492447175) true = box30129_15_gram0_right := by decide +kernel

theorem box30129_15_gram1_run : box30129_15_gram0_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram0_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram0_left

def box30129_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram0_left 0 0 4 5 (117282897398217) false).map Grid.toRows)
def box30129_15_gram1_left : Option (Grid 12) := box30129_15_gram1_leftRows.map Grid.ofRows
theorem box30129_15_gram1_left_eq : splitChild? row30129Orientation.signs box30129_15_gram0_left 0 0 4 5 (117282897398217) false = box30129_15_gram1_left := by decide +kernel

def box30129_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram0_left 0 0 4 5 (117282897398217) true).map Grid.toRows)
def box30129_15_gram1_right : Option (Grid 12) := box30129_15_gram1_rightRows.map Grid.ofRows
theorem box30129_15_gram1_right_eq : splitChild? row30129Orientation.signs box30129_15_gram0_left 0 0 4 5 (117282897398217) true = box30129_15_gram1_right := by decide +kernel

def box30129_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram1_left.bind (run row30129Orientation.signs 2 0x91544251))).map Grid.toRows)
def box30129_15_gram2_run0 : Option (Grid 12) := box30129_15_gram2_run0Rows.map Grid.ofRows
theorem box30129_15_gram2_run0_eq : (box30129_15_gram1_left.bind (run row30129Orientation.signs 2 0x91544251)) = box30129_15_gram2_run0 := by decide +kernel

theorem box30129_15_gram2_run : box30129_15_gram1_left.bind (run row30129Orientation.signs 2 0x91544251) = box30129_15_gram2_run0 :=
  box30129_15_gram2_run0_eq

def box30129_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram2_run0 0 0 2 8 (-142466675048307) false).map Grid.toRows)
def box30129_15_gram2_left : Option (Grid 12) := box30129_15_gram2_leftRows.map Grid.ofRows
theorem box30129_15_gram2_left_eq : splitChild? row30129Orientation.signs box30129_15_gram2_run0 0 0 2 8 (-142466675048307) false = box30129_15_gram2_left := by decide +kernel

def box30129_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram2_run0 0 0 2 8 (-142466675048307) true).map Grid.toRows)
def box30129_15_gram2_right : Option (Grid 12) := box30129_15_gram2_rightRows.map Grid.ofRows
theorem box30129_15_gram2_right_eq : splitChild? row30129Orientation.signs box30129_15_gram2_run0 0 0 2 8 (-142466675048307) true = box30129_15_gram2_right := by decide +kernel

theorem box30129_15_gram3_run : box30129_15_gram2_left.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram2_left :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram2_left

def box30129_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram2_left 0 0 5 8 (-87716135059858) false).map Grid.toRows)
def box30129_15_gram3_left : Option (Grid 12) := box30129_15_gram3_leftRows.map Grid.ofRows
theorem box30129_15_gram3_left_eq : splitChild? row30129Orientation.signs box30129_15_gram2_left 0 0 5 8 (-87716135059858) false = box30129_15_gram3_left := by decide +kernel

def box30129_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram2_left 0 0 5 8 (-87716135059858) true).map Grid.toRows)
def box30129_15_gram3_right : Option (Grid 12) := box30129_15_gram3_rightRows.map Grid.ofRows
theorem box30129_15_gram3_right_eq : splitChild? row30129Orientation.signs box30129_15_gram2_left 0 0 5 8 (-87716135059858) true = box30129_15_gram3_right := by decide +kernel

def box30129_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram3_left.bind (run row30129Orientation.signs 5 0x85baba8585ba86b5ba85))).map Grid.toRows)
def box30129_15_gram4_run0 : Option (Grid 12) := box30129_15_gram4_run0Rows.map Grid.ofRows
theorem box30129_15_gram4_run0_eq : (box30129_15_gram3_left.bind (run row30129Orientation.signs 5 0x85baba8585ba86b5ba85)) = box30129_15_gram4_run0 := by decide +kernel

theorem box30129_15_gram4_run : box30129_15_gram3_left.bind (run row30129Orientation.signs 5 0x85baba8585ba86b5ba85) = box30129_15_gram4_run0 :=
  box30129_15_gram4_run0_eq

def box30129_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram4_run0 0 0 4 5 (75518390487554) false).map Grid.toRows)
def box30129_15_gram4_left : Option (Grid 12) := box30129_15_gram4_leftRows.map Grid.ofRows
theorem box30129_15_gram4_left_eq : splitChild? row30129Orientation.signs box30129_15_gram4_run0 0 0 4 5 (75518390487554) false = box30129_15_gram4_left := by decide +kernel

def box30129_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram4_run0 0 0 4 5 (75518390487554) true).map Grid.toRows)
def box30129_15_gram4_right : Option (Grid 12) := box30129_15_gram4_rightRows.map Grid.ofRows
theorem box30129_15_gram4_right_eq : splitChild? row30129Orientation.signs box30129_15_gram4_run0 0 0 4 5 (75518390487554) true = box30129_15_gram4_right := by decide +kernel

def box30129_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram4_right.bind (run row30129Orientation.signs 2 0xb194b485))).map Grid.toRows)
def box30129_15_gram24_run0 : Option (Grid 12) := box30129_15_gram24_run0Rows.map Grid.ofRows
theorem box30129_15_gram24_run0_eq : (box30129_15_gram4_right.bind (run row30129Orientation.signs 2 0xb194b485)) = box30129_15_gram24_run0 := by decide +kernel

theorem box30129_15_gram24_run : box30129_15_gram4_right.bind (run row30129Orientation.signs 2 0xb194b485) = box30129_15_gram24_run0 :=
  box30129_15_gram24_run0_eq

def box30129_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram24_run0 0 0 2 8 (-176082766348873) false).map Grid.toRows)
def box30129_15_gram24_left : Option (Grid 12) := box30129_15_gram24_leftRows.map Grid.ofRows
theorem box30129_15_gram24_left_eq : splitChild? row30129Orientation.signs box30129_15_gram24_run0 0 0 2 8 (-176082766348873) false = box30129_15_gram24_left := by decide +kernel

def box30129_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram24_run0 0 0 2 8 (-176082766348873) true).map Grid.toRows)
def box30129_15_gram24_right : Option (Grid 12) := box30129_15_gram24_rightRows.map Grid.ofRows
theorem box30129_15_gram24_right_eq : splitChild? row30129Orientation.signs box30129_15_gram24_run0 0 0 2 8 (-176082766348873) true = box30129_15_gram24_right := by decide +kernel

theorem box30129_15_gram42_run : box30129_15_gram24_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram24_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram24_right

def box30129_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram24_right 0 0 5 8 (-112421498256568) false).map Grid.toRows)
def box30129_15_gram42_left : Option (Grid 12) := box30129_15_gram42_leftRows.map Grid.ofRows
theorem box30129_15_gram42_left_eq : splitChild? row30129Orientation.signs box30129_15_gram24_right 0 0 5 8 (-112421498256568) false = box30129_15_gram42_left := by decide +kernel

def box30129_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram24_right 0 0 5 8 (-112421498256568) true).map Grid.toRows)
def box30129_15_gram42_right : Option (Grid 12) := box30129_15_gram42_rightRows.map Grid.ofRows
theorem box30129_15_gram42_right_eq : splitChild? row30129Orientation.signs box30129_15_gram24_right 0 0 5 8 (-112421498256568) true = box30129_15_gram42_right := by decide +kernel

theorem box30129_15_gram92_run : box30129_15_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_15_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_15_gram2_right

def box30129_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram2_right 0 0 5 8 (-87716135059858) false).map Grid.toRows)
def box30129_15_gram92_left : Option (Grid 12) := box30129_15_gram92_leftRows.map Grid.ofRows
theorem box30129_15_gram92_left_eq : splitChild? row30129Orientation.signs box30129_15_gram2_right 0 0 5 8 (-87716135059858) false = box30129_15_gram92_left := by decide +kernel

def box30129_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram2_right 0 0 5 8 (-87716135059858) true).map Grid.toRows)
def box30129_15_gram92_right : Option (Grid 12) := box30129_15_gram92_rightRows.map Grid.ofRows
theorem box30129_15_gram92_right_eq : splitChild? row30129Orientation.signs box30129_15_gram2_right 0 0 5 8 (-87716135059858) true = box30129_15_gram92_right := by decide +kernel

def box30129_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041))).map Grid.toRows)
def box30129_15_gram133_run0 : Option (Grid 12) := box30129_15_gram133_run0Rows.map Grid.ofRows
theorem box30129_15_gram133_run0_eq : (box30129_15_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041)) = box30129_15_gram133_run0 := by decide +kernel

theorem box30129_15_gram133_run : box30129_15_gram1_right.bind (run row30129Orientation.signs 2 0xb4855041) = box30129_15_gram133_run0 :=
  box30129_15_gram133_run0_eq

def box30129_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram133_run0 0 0 2 8 (-142466675048307) false).map Grid.toRows)
def box30129_15_gram133_left : Option (Grid 12) := box30129_15_gram133_leftRows.map Grid.ofRows
theorem box30129_15_gram133_left_eq : splitChild? row30129Orientation.signs box30129_15_gram133_run0 0 0 2 8 (-142466675048307) false = box30129_15_gram133_left := by decide +kernel

def box30129_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram133_run0 0 0 2 8 (-142466675048307) true).map Grid.toRows)
def box30129_15_gram133_right : Option (Grid 12) := box30129_15_gram133_rightRows.map Grid.ofRows
theorem box30129_15_gram133_right_eq : splitChild? row30129Orientation.signs box30129_15_gram133_run0 0 0 2 8 (-142466675048307) true = box30129_15_gram133_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
