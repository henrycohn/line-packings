module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30129 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30129_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30129Pattern row30129Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30129_14_start : Option (Grid 12) := box30129_14_startRows.map Grid.ofRows
theorem box30129_14_start_eq : (some (angleStart row30129Pattern row30129Cuts (208959985835573, 209329421742506))) = box30129_14_start := by decide +kernel

def box30129_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_start.bind (run row30129Orientation.signs 4 0x85ba82b565b254a1))).map Grid.toRows)
def box30129_14_gram0_run0 : Option (Grid 12) := box30129_14_gram0_run0Rows.map Grid.ofRows
theorem box30129_14_gram0_run0_eq : (box30129_14_start.bind (run row30129Orientation.signs 4 0x85ba82b565b254a1)) = box30129_14_gram0_run0 := by decide +kernel

theorem box30129_14_gram0_run : box30129_14_start.bind (run row30129Orientation.signs 4 0x85ba82b565b254a1) = box30129_14_gram0_run0 :=
  box30129_14_gram0_run0_eq

def box30129_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram0_run0 0 0 2 8 (-73124469683987) false).map Grid.toRows)
def box30129_14_gram0_left : Option (Grid 12) := box30129_14_gram0_leftRows.map Grid.ofRows
theorem box30129_14_gram0_left_eq : splitChild? row30129Orientation.signs box30129_14_gram0_run0 0 0 2 8 (-73124469683987) false = box30129_14_gram0_left := by decide +kernel

def box30129_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram0_run0 0 0 2 8 (-73124469683987) true).map Grid.toRows)
def box30129_14_gram0_right : Option (Grid 12) := box30129_14_gram0_rightRows.map Grid.ofRows
theorem box30129_14_gram0_right_eq : splitChild? row30129Orientation.signs box30129_14_gram0_run0 0 0 2 8 (-73124469683987) true = box30129_14_gram0_right := by decide +kernel

theorem box30129_14_gram1_run : box30129_14_gram0_left.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram0_left :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram0_left

def box30129_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram0_left 0 0 4 5 (117249782644779) false).map Grid.toRows)
def box30129_14_gram1_left : Option (Grid 12) := box30129_14_gram1_leftRows.map Grid.ofRows
theorem box30129_14_gram1_left_eq : splitChild? row30129Orientation.signs box30129_14_gram0_left 0 0 4 5 (117249782644779) false = box30129_14_gram1_left := by decide +kernel

def box30129_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram0_left 0 0 4 5 (117249782644779) true).map Grid.toRows)
def box30129_14_gram1_right : Option (Grid 12) := box30129_14_gram1_rightRows.map Grid.ofRows
theorem box30129_14_gram1_right_eq : splitChild? row30129Orientation.signs box30129_14_gram0_left 0 0 4 5 (117249782644779) true = box30129_14_gram1_right := by decide +kernel

def box30129_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram1_left.bind (run row30129Orientation.signs 1 0x4295))).map Grid.toRows)
def box30129_14_gram2_run0 : Option (Grid 12) := box30129_14_gram2_run0Rows.map Grid.ofRows
theorem box30129_14_gram2_run0_eq : (box30129_14_gram1_left.bind (run row30129Orientation.signs 1 0x4295)) = box30129_14_gram2_run0 := by decide +kernel

theorem box30129_14_gram2_run : box30129_14_gram1_left.bind (run row30129Orientation.signs 1 0x4295) = box30129_14_gram2_run0 :=
  box30129_14_gram2_run0_eq

def box30129_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram2_run0 0 0 2 8 (-141226945713247) false).map Grid.toRows)
def box30129_14_gram2_left : Option (Grid 12) := box30129_14_gram2_leftRows.map Grid.ofRows
theorem box30129_14_gram2_left_eq : splitChild? row30129Orientation.signs box30129_14_gram2_run0 0 0 2 8 (-141226945713247) false = box30129_14_gram2_left := by decide +kernel

def box30129_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram2_run0 0 0 2 8 (-141226945713247) true).map Grid.toRows)
def box30129_14_gram2_right : Option (Grid 12) := box30129_14_gram2_rightRows.map Grid.ofRows
theorem box30129_14_gram2_right_eq : splitChild? row30129Orientation.signs box30129_14_gram2_run0 0 0 2 8 (-141226945713247) true = box30129_14_gram2_right := by decide +kernel

theorem box30129_14_gram3_run : box30129_14_gram2_left.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram2_left :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram2_left

def box30129_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram2_left 0 0 5 8 (-87143645002853) false).map Grid.toRows)
def box30129_14_gram3_left : Option (Grid 12) := box30129_14_gram3_leftRows.map Grid.ofRows
theorem box30129_14_gram3_left_eq : splitChild? row30129Orientation.signs box30129_14_gram2_left 0 0 5 8 (-87143645002853) false = box30129_14_gram3_left := by decide +kernel

def box30129_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram2_left 0 0 5 8 (-87143645002853) true).map Grid.toRows)
def box30129_14_gram3_right : Option (Grid 12) := box30129_14_gram3_rightRows.map Grid.ofRows
theorem box30129_14_gram3_right_eq : splitChild? row30129Orientation.signs box30129_14_gram2_left 0 0 5 8 (-87143645002853) true = box30129_14_gram3_right := by decide +kernel

def box30129_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram3_left.bind (run row30129Orientation.signs 1 0x86b5))).map Grid.toRows)
def box30129_14_gram4_run0 : Option (Grid 12) := box30129_14_gram4_run0Rows.map Grid.ofRows
theorem box30129_14_gram4_run0_eq : (box30129_14_gram3_left.bind (run row30129Orientation.signs 1 0x86b5)) = box30129_14_gram4_run0 := by decide +kernel

theorem box30129_14_gram4_run : box30129_14_gram3_left.bind (run row30129Orientation.signs 1 0x86b5) = box30129_14_gram4_run0 :=
  box30129_14_gram4_run0_eq

def box30129_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram4_run0 0 0 4 5 (74983650737726) false).map Grid.toRows)
def box30129_14_gram4_left : Option (Grid 12) := box30129_14_gram4_leftRows.map Grid.ofRows
theorem box30129_14_gram4_left_eq : splitChild? row30129Orientation.signs box30129_14_gram4_run0 0 0 4 5 (74983650737726) false = box30129_14_gram4_left := by decide +kernel

def box30129_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram4_run0 0 0 4 5 (74983650737726) true).map Grid.toRows)
def box30129_14_gram4_right : Option (Grid 12) := box30129_14_gram4_rightRows.map Grid.ofRows
theorem box30129_14_gram4_right_eq : splitChild? row30129Orientation.signs box30129_14_gram4_run0 0 0 4 5 (74983650737726) true = box30129_14_gram4_right := by decide +kernel

def box30129_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_14_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
def box30129_14_gram24_run0 : Option (Grid 12) := box30129_14_gram24_run0Rows.map Grid.ofRows
theorem box30129_14_gram24_run0_eq : (box30129_14_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_14_gram24_run0 := by decide +kernel

theorem box30129_14_gram24_run : box30129_14_gram4_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_14_gram24_run0 :=
  box30129_14_gram24_run0_eq

def box30129_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram24_run0 0 0 2 8 (-175278183727877) false).map Grid.toRows)
def box30129_14_gram24_left : Option (Grid 12) := box30129_14_gram24_leftRows.map Grid.ofRows
theorem box30129_14_gram24_left_eq : splitChild? row30129Orientation.signs box30129_14_gram24_run0 0 0 2 8 (-175278183727877) false = box30129_14_gram24_left := by decide +kernel

def box30129_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram24_run0 0 0 2 8 (-175278183727877) true).map Grid.toRows)
def box30129_14_gram24_right : Option (Grid 12) := box30129_14_gram24_rightRows.map Grid.ofRows
theorem box30129_14_gram24_right_eq : splitChild? row30129Orientation.signs box30129_14_gram24_run0 0 0 2 8 (-175278183727877) true = box30129_14_gram24_right := by decide +kernel

theorem box30129_14_gram42_run : box30129_14_gram24_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram24_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram24_right

def box30129_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram24_right 0 0 5 8 (-112293668944570) false).map Grid.toRows)
def box30129_14_gram42_left : Option (Grid 12) := box30129_14_gram42_leftRows.map Grid.ofRows
theorem box30129_14_gram42_left_eq : splitChild? row30129Orientation.signs box30129_14_gram24_right 0 0 5 8 (-112293668944570) false = box30129_14_gram42_left := by decide +kernel

def box30129_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram24_right 0 0 5 8 (-112293668944570) true).map Grid.toRows)
def box30129_14_gram42_right : Option (Grid 12) := box30129_14_gram42_rightRows.map Grid.ofRows
theorem box30129_14_gram42_right_eq : splitChild? row30129Orientation.signs box30129_14_gram24_right 0 0 5 8 (-112293668944570) true = box30129_14_gram42_right := by decide +kernel

theorem box30129_14_gram86_run : box30129_14_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_14_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_14_gram2_right

def box30129_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram2_right 0 0 5 8 (-87143645002853) false).map Grid.toRows)
def box30129_14_gram86_left : Option (Grid 12) := box30129_14_gram86_leftRows.map Grid.ofRows
theorem box30129_14_gram86_left_eq : splitChild? row30129Orientation.signs box30129_14_gram2_right 0 0 5 8 (-87143645002853) false = box30129_14_gram86_left := by decide +kernel

def box30129_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_14_gram2_right 0 0 5 8 (-87143645002853) true).map Grid.toRows)
def box30129_14_gram86_right : Option (Grid 12) := box30129_14_gram86_rightRows.map Grid.ofRows
theorem box30129_14_gram86_right_eq : splitChild? row30129Orientation.signs box30129_14_gram2_right 0 0 5 8 (-87143645002853) true = box30129_14_gram86_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
