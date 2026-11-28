module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27785 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27785_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27785Pattern row27785Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27785_15_start : Option (Grid 12) := box27785_15_startRows.map Grid.ofRows
theorem box27785_15_start_eq : (some (angleStart row27785Pattern row27785Cuts (209329421742506, 209698857649439))) = box27785_15_start := by decide +kernel

def box27785_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_start.bind (run row27785Orientation.signs 8 0x76b2b276843076b26472827143909240))).map Grid.toRows)
def box27785_15_gram0_run0 : Option (Grid 12) := box27785_15_gram0_run0Rows.map Grid.ofRows
theorem box27785_15_gram0_run0_eq : (box27785_15_start.bind (run row27785Orientation.signs 8 0x76b2b276843076b26472827143909240)) = box27785_15_gram0_run0 := by decide +kernel

theorem box27785_15_gram0_run : box27785_15_start.bind (run row27785Orientation.signs 8 0x76b2b276843076b26472827143909240) = box27785_15_gram0_run0 :=
  box27785_15_gram0_run0_eq

def box27785_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram0_run0 0 0 4 8 (-109636750594220) false).map Grid.toRows)
def box27785_15_gram0_left : Option (Grid 12) := box27785_15_gram0_leftRows.map Grid.ofRows
theorem box27785_15_gram0_left_eq : splitChild? row27785Orientation.signs box27785_15_gram0_run0 0 0 4 8 (-109636750594220) false = box27785_15_gram0_left := by decide +kernel

def box27785_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram0_run0 0 0 4 8 (-109636750594220) true).map Grid.toRows)
def box27785_15_gram0_right : Option (Grid 12) := box27785_15_gram0_rightRows.map Grid.ofRows
theorem box27785_15_gram0_right_eq : splitChild? row27785Orientation.signs box27785_15_gram0_run0 0 0 4 8 (-109636750594220) true = box27785_15_gram0_right := by decide +kernel

theorem box27785_15_gram8_run : box27785_15_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_15_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_15_gram0_right

def box27785_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram0_right 0 0 3 4 (125114827408375) false).map Grid.toRows)
def box27785_15_gram8_left : Option (Grid 12) := box27785_15_gram8_leftRows.map Grid.ofRows
theorem box27785_15_gram8_left_eq : splitChild? row27785Orientation.signs box27785_15_gram0_right 0 0 3 4 (125114827408375) false = box27785_15_gram8_left := by decide +kernel

def box27785_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram0_right 0 0 3 4 (125114827408375) true).map Grid.toRows)
def box27785_15_gram8_right : Option (Grid 12) := box27785_15_gram8_rightRows.map Grid.ofRows
theorem box27785_15_gram8_right_eq : splitChild? row27785Orientation.signs box27785_15_gram0_right 0 0 3 4 (125114827408375) true = box27785_15_gram8_right := by decide +kernel

theorem box27785_15_gram9_run : box27785_15_gram8_left.bind (run row27785Orientation.signs 0 0x0) = box27785_15_gram8_left :=
  run_from_zero row27785Orientation.signs 0 box27785_15_gram8_left

def box27785_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram8_left 0 0 4 8 (-69756561273911) false).map Grid.toRows)
def box27785_15_gram9_left : Option (Grid 12) := box27785_15_gram9_leftRows.map Grid.ofRows
theorem box27785_15_gram9_left_eq : splitChild? row27785Orientation.signs box27785_15_gram8_left 0 0 4 8 (-69756561273911) false = box27785_15_gram9_left := by decide +kernel

def box27785_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram8_left 0 0 4 8 (-69756561273911) true).map Grid.toRows)
def box27785_15_gram9_right : Option (Grid 12) := box27785_15_gram9_rightRows.map Grid.ofRows
theorem box27785_15_gram9_right_eq : splitChild? row27785Orientation.signs box27785_15_gram8_left 0 0 4 8 (-69756561273911) true = box27785_15_gram9_right := by decide +kernel

def box27785_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram9_left.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
def box27785_15_gram10_run0 : Option (Grid 12) := box27785_15_gram10_run0Rows.map Grid.ofRows
theorem box27785_15_gram10_run0_eq : (box27785_15_gram9_left.bind (run row27785Orientation.signs 1 0xb384)) = box27785_15_gram10_run0 := by decide +kernel

theorem box27785_15_gram10_run : box27785_15_gram9_left.bind (run row27785Orientation.signs 1 0xb384) = box27785_15_gram10_run0 :=
  box27785_15_gram10_run0_eq

def box27785_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram10_run0 0 0 3 4 (88642940384707) false).map Grid.toRows)
def box27785_15_gram10_left : Option (Grid 12) := box27785_15_gram10_leftRows.map Grid.ofRows
theorem box27785_15_gram10_left_eq : splitChild? row27785Orientation.signs box27785_15_gram10_run0 0 0 3 4 (88642940384707) false = box27785_15_gram10_left := by decide +kernel

def box27785_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram10_run0 0 0 3 4 (88642940384707) true).map Grid.toRows)
def box27785_15_gram10_right : Option (Grid 12) := box27785_15_gram10_rightRows.map Grid.ofRows
theorem box27785_15_gram10_right_eq : splitChild? row27785Orientation.signs box27785_15_gram10_run0 0 0 3 4 (88642940384707) true = box27785_15_gram10_right := by decide +kernel

def box27785_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram10_right.bind (run row27785Orientation.signs 3 0xb493b384b083))).map Grid.toRows)
def box27785_15_gram24_run0 : Option (Grid 12) := box27785_15_gram24_run0Rows.map Grid.ofRows
theorem box27785_15_gram24_run0_eq : (box27785_15_gram10_right.bind (run row27785Orientation.signs 3 0xb493b384b083)) = box27785_15_gram24_run0 := by decide +kernel

theorem box27785_15_gram24_run : box27785_15_gram10_right.bind (run row27785Orientation.signs 3 0xb493b384b083) = box27785_15_gram24_run0 :=
  box27785_15_gram24_run0_eq

def box27785_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram24_run0 0 0 4 8 (-89696655934066) false).map Grid.toRows)
def box27785_15_gram24_left : Option (Grid 12) := box27785_15_gram24_leftRows.map Grid.ofRows
theorem box27785_15_gram24_left_eq : splitChild? row27785Orientation.signs box27785_15_gram24_run0 0 0 4 8 (-89696655934066) false = box27785_15_gram24_left := by decide +kernel

def box27785_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram24_run0 0 0 4 8 (-89696655934066) true).map Grid.toRows)
def box27785_15_gram24_right : Option (Grid 12) := box27785_15_gram24_rightRows.map Grid.ofRows
theorem box27785_15_gram24_right_eq : splitChild? row27785Orientation.signs box27785_15_gram24_run0 0 0 4 8 (-89696655934066) true = box27785_15_gram24_right := by decide +kernel

def box27785_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram24_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
def box27785_15_gram42_run0 : Option (Grid 12) := box27785_15_gram42_run0Rows.map Grid.ofRows
theorem box27785_15_gram42_run0_eq : (box27785_15_gram24_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_15_gram42_run0 := by decide +kernel

theorem box27785_15_gram42_run : box27785_15_gram24_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_15_gram42_run0 :=
  box27785_15_gram42_run0_eq

def box27785_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram42_run0 0 0 3 4 (106878883896541) false).map Grid.toRows)
def box27785_15_gram42_left : Option (Grid 12) := box27785_15_gram42_leftRows.map Grid.ofRows
theorem box27785_15_gram42_left_eq : splitChild? row27785Orientation.signs box27785_15_gram42_run0 0 0 3 4 (106878883896541) false = box27785_15_gram42_left := by decide +kernel

def box27785_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram42_run0 0 0 3 4 (106878883896541) true).map Grid.toRows)
def box27785_15_gram42_right : Option (Grid 12) := box27785_15_gram42_rightRows.map Grid.ofRows
theorem box27785_15_gram42_right_eq : splitChild? row27785Orientation.signs box27785_15_gram42_run0 0 0 3 4 (106878883896541) true = box27785_15_gram42_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
