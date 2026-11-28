module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27924 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27924_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27924Pattern row27924Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27924_15_start : Option (Grid 12) := box27924_15_startRows.map Grid.ofRows
theorem box27924_15_start_eq : (some (angleStart row27924Pattern row27924Cuts (209329421742506, 209698857649439))) = box27924_15_start := by decide +kernel

def box27924_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_start.bind (run row27924Orientation.signs 3 0x7398a184b093))).map Grid.toRows)
def box27924_15_gram0_run0 : Option (Grid 12) := box27924_15_gram0_run0Rows.map Grid.ofRows
theorem box27924_15_gram0_run0_eq : (box27924_15_start.bind (run row27924Orientation.signs 3 0x7398a184b093)) = box27924_15_gram0_run0 := by decide +kernel

theorem box27924_15_gram0_run : box27924_15_start.bind (run row27924Orientation.signs 3 0x7398a184b093) = box27924_15_gram0_run0 :=
  box27924_15_gram0_run0_eq

def box27924_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram0_run0 0 0 1 7 (-112586144706069) false).map Grid.toRows)
def box27924_15_gram0_left : Option (Grid 12) := box27924_15_gram0_leftRows.map Grid.ofRows
theorem box27924_15_gram0_left_eq : splitChild? row27924Orientation.signs box27924_15_gram0_run0 0 0 1 7 (-112586144706069) false = box27924_15_gram0_left := by decide +kernel

def box27924_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram0_run0 0 0 1 7 (-112586144706069) true).map Grid.toRows)
def box27924_15_gram0_right : Option (Grid 12) := box27924_15_gram0_rightRows.map Grid.ofRows
theorem box27924_15_gram0_right_eq : splitChild? row27924Orientation.signs box27924_15_gram0_run0 0 0 1 7 (-112586144706069) true = box27924_15_gram0_right := by decide +kernel

theorem box27924_15_gram14_run : box27924_15_gram0_right.bind (run row27924Orientation.signs 0 0x0) = box27924_15_gram0_right :=
  run_from_zero row27924Orientation.signs 0 box27924_15_gram0_right

def box27924_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram0_right 0 0 3 7 (102785207205787) false).map Grid.toRows)
def box27924_15_gram14_left : Option (Grid 12) := box27924_15_gram14_leftRows.map Grid.ofRows
theorem box27924_15_gram14_left_eq : splitChild? row27924Orientation.signs box27924_15_gram0_right 0 0 3 7 (102785207205787) false = box27924_15_gram14_left := by decide +kernel

def box27924_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram0_right 0 0 3 7 (102785207205787) true).map Grid.toRows)
def box27924_15_gram14_right : Option (Grid 12) := box27924_15_gram14_rightRows.map Grid.ofRows
theorem box27924_15_gram14_right_eq : splitChild? row27924Orientation.signs box27924_15_gram0_right 0 0 3 7 (102785207205787) true = box27924_15_gram14_right := by decide +kernel

theorem box27924_15_gram15_run : box27924_15_gram14_left.bind (run row27924Orientation.signs 0 0x0) = box27924_15_gram14_left :=
  run_from_zero row27924Orientation.signs 0 box27924_15_gram14_left

def box27924_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram14_left 0 0 1 7 (-71231258329836) false).map Grid.toRows)
def box27924_15_gram15_left : Option (Grid 12) := box27924_15_gram15_leftRows.map Grid.ofRows
theorem box27924_15_gram15_left_eq : splitChild? row27924Orientation.signs box27924_15_gram14_left 0 0 1 7 (-71231258329836) false = box27924_15_gram15_left := by decide +kernel

def box27924_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram14_left 0 0 1 7 (-71231258329836) true).map Grid.toRows)
def box27924_15_gram15_right : Option (Grid 12) := box27924_15_gram15_rightRows.map Grid.ofRows
theorem box27924_15_gram15_right_eq : splitChild? row27924Orientation.signs box27924_15_gram14_left 0 0 1 7 (-71231258329836) true = box27924_15_gram15_right := by decide +kernel

def box27924_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram15_left.bind (run row27924Orientation.signs 1 0x8271))).map Grid.toRows)
def box27924_15_gram16_run0 : Option (Grid 12) := box27924_15_gram16_run0Rows.map Grid.ofRows
theorem box27924_15_gram16_run0_eq : (box27924_15_gram15_left.bind (run row27924Orientation.signs 1 0x8271)) = box27924_15_gram16_run0 := by decide +kernel

theorem box27924_15_gram16_run : box27924_15_gram15_left.bind (run row27924Orientation.signs 1 0x8271) = box27924_15_gram16_run0 :=
  box27924_15_gram16_run0_eq

def box27924_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram16_run0 0 0 3 7 (66330789579694) false).map Grid.toRows)
def box27924_15_gram16_left : Option (Grid 12) := box27924_15_gram16_leftRows.map Grid.ofRows
theorem box27924_15_gram16_left_eq : splitChild? row27924Orientation.signs box27924_15_gram16_run0 0 0 3 7 (66330789579694) false = box27924_15_gram16_left := by decide +kernel

def box27924_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram16_run0 0 0 3 7 (66330789579694) true).map Grid.toRows)
def box27924_15_gram16_right : Option (Grid 12) := box27924_15_gram16_rightRows.map Grid.ofRows
theorem box27924_15_gram16_right_eq : splitChild? row27924Orientation.signs box27924_15_gram16_run0 0 0 3 7 (66330789579694) true = box27924_15_gram16_right := by decide +kernel

theorem box27924_15_gram17_run : box27924_15_gram16_left.bind (run row27924Orientation.signs 0 0x0) = box27924_15_gram16_left :=
  run_from_zero row27924Orientation.signs 0 box27924_15_gram16_left

def box27924_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram16_left 0 0 1 7 (-91908701517953) false).map Grid.toRows)
def box27924_15_gram17_left : Option (Grid 12) := box27924_15_gram17_leftRows.map Grid.ofRows
theorem box27924_15_gram17_left_eq : splitChild? row27924Orientation.signs box27924_15_gram16_left 0 0 1 7 (-91908701517953) false = box27924_15_gram17_left := by decide +kernel

def box27924_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram16_left 0 0 1 7 (-91908701517953) true).map Grid.toRows)
def box27924_15_gram17_right : Option (Grid 12) := box27924_15_gram17_rightRows.map Grid.ofRows
theorem box27924_15_gram17_right_eq : splitChild? row27924Orientation.signs box27924_15_gram16_left 0 0 1 7 (-91908701517953) true = box27924_15_gram17_right := by decide +kernel

def box27924_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram16_right.bind (run row27924Orientation.signs 3 0x928797833271))).map Grid.toRows)
def box27924_15_gram52_run0 : Option (Grid 12) := box27924_15_gram52_run0Rows.map Grid.ofRows
theorem box27924_15_gram52_run0_eq : (box27924_15_gram16_right.bind (run row27924Orientation.signs 3 0x928797833271)) = box27924_15_gram52_run0 := by decide +kernel

theorem box27924_15_gram52_run : box27924_15_gram16_right.bind (run row27924Orientation.signs 3 0x928797833271) = box27924_15_gram52_run0 :=
  box27924_15_gram52_run0_eq

def box27924_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram52_run0 0 0 1 7 (-91908701517953) false).map Grid.toRows)
def box27924_15_gram52_left : Option (Grid 12) := box27924_15_gram52_leftRows.map Grid.ofRows
theorem box27924_15_gram52_left_eq : splitChild? row27924Orientation.signs box27924_15_gram52_run0 0 0 1 7 (-91908701517953) false = box27924_15_gram52_left := by decide +kernel

def box27924_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram52_run0 0 0 1 7 (-91908701517953) true).map Grid.toRows)
def box27924_15_gram52_right : Option (Grid 12) := box27924_15_gram52_rightRows.map Grid.ofRows
theorem box27924_15_gram52_right_eq : splitChild? row27924Orientation.signs box27924_15_gram52_run0 0 0 1 7 (-91908701517953) true = box27924_15_gram52_right := by decide +kernel

def box27924_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram52_right.bind (run row27924Orientation.signs 1 0x5471))).map Grid.toRows)
def box27924_15_gram60_run0 : Option (Grid 12) := box27924_15_gram60_run0Rows.map Grid.ofRows
theorem box27924_15_gram60_run0_eq : (box27924_15_gram52_right.bind (run row27924Orientation.signs 1 0x5471)) = box27924_15_gram60_run0 := by decide +kernel

theorem box27924_15_gram60_run : box27924_15_gram52_right.bind (run row27924Orientation.signs 1 0x5471) = box27924_15_gram60_run0 :=
  box27924_15_gram60_run0_eq

def box27924_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram60_run0 0 0 3 7 (84557998392740) false).map Grid.toRows)
def box27924_15_gram60_left : Option (Grid 12) := box27924_15_gram60_leftRows.map Grid.ofRows
theorem box27924_15_gram60_left_eq : splitChild? row27924Orientation.signs box27924_15_gram60_run0 0 0 3 7 (84557998392740) false = box27924_15_gram60_left := by decide +kernel

def box27924_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram60_run0 0 0 3 7 (84557998392740) true).map Grid.toRows)
def box27924_15_gram60_right : Option (Grid 12) := box27924_15_gram60_rightRows.map Grid.ofRows
theorem box27924_15_gram60_right_eq : splitChild? row27924Orientation.signs box27924_15_gram60_run0 0 0 3 7 (84557998392740) true = box27924_15_gram60_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
