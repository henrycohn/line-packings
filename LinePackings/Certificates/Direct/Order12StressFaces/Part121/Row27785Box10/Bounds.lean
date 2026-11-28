module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27785 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27785_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27785Pattern row27785Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27785_10_start : Option (Grid 12) := box27785_10_startRows.map Grid.ofRows
theorem box27785_10_start_eq : (some (angleStart row27785Pattern row27785Cuts (207482242207841, 207851678114774))) = box27785_10_start := by decide +kernel

def box27785_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_start.bind (run row27785Orientation.signs 8 0x76b284303210b27676b2827143902130))).map Grid.toRows)
def box27785_10_gram0_run0 : Option (Grid 12) := box27785_10_gram0_run0Rows.map Grid.ofRows
theorem box27785_10_gram0_run0_eq : (box27785_10_start.bind (run row27785Orientation.signs 8 0x76b284303210b27676b2827143902130)) = box27785_10_gram0_run0 := by decide +kernel

theorem box27785_10_gram0_run : box27785_10_start.bind (run row27785Orientation.signs 8 0x76b284303210b27676b2827143902130) = box27785_10_gram0_run0 :=
  box27785_10_gram0_run0_eq

def box27785_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram0_run0 0 0 4 8 (-108433469068034) false).map Grid.toRows)
def box27785_10_gram0_left : Option (Grid 12) := box27785_10_gram0_leftRows.map Grid.ofRows
theorem box27785_10_gram0_left_eq : splitChild? row27785Orientation.signs box27785_10_gram0_run0 0 0 4 8 (-108433469068034) false = box27785_10_gram0_left := by decide +kernel

def box27785_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram0_run0 0 0 4 8 (-108433469068034) true).map Grid.toRows)
def box27785_10_gram0_right : Option (Grid 12) := box27785_10_gram0_rightRows.map Grid.ofRows
theorem box27785_10_gram0_right_eq : splitChild? row27785Orientation.signs box27785_10_gram0_run0 0 0 4 8 (-108433469068034) true = box27785_10_gram0_right := by decide +kernel

theorem box27785_10_gram10_run : box27785_10_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_10_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_10_gram0_right

def box27785_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram0_right 0 0 3 4 (125472224959788) false).map Grid.toRows)
def box27785_10_gram10_left : Option (Grid 12) := box27785_10_gram10_leftRows.map Grid.ofRows
theorem box27785_10_gram10_left_eq : splitChild? row27785Orientation.signs box27785_10_gram0_right 0 0 3 4 (125472224959788) false = box27785_10_gram10_left := by decide +kernel

def box27785_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram0_right 0 0 3 4 (125472224959788) true).map Grid.toRows)
def box27785_10_gram10_right : Option (Grid 12) := box27785_10_gram10_rightRows.map Grid.ofRows
theorem box27785_10_gram10_right_eq : splitChild? row27785Orientation.signs box27785_10_gram0_right 0 0 3 4 (125472224959788) true = box27785_10_gram10_right := by decide +kernel

theorem box27785_10_gram11_run : box27785_10_gram10_left.bind (run row27785Orientation.signs 0 0x0) = box27785_10_gram10_left :=
  run_from_zero row27785Orientation.signs 0 box27785_10_gram10_left

def box27785_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram10_left 0 0 4 8 (-66419593966142) false).map Grid.toRows)
def box27785_10_gram11_left : Option (Grid 12) := box27785_10_gram11_leftRows.map Grid.ofRows
theorem box27785_10_gram11_left_eq : splitChild? row27785Orientation.signs box27785_10_gram10_left 0 0 4 8 (-66419593966142) false = box27785_10_gram11_left := by decide +kernel

def box27785_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram10_left 0 0 4 8 (-66419593966142) true).map Grid.toRows)
def box27785_10_gram11_right : Option (Grid 12) := box27785_10_gram11_rightRows.map Grid.ofRows
theorem box27785_10_gram11_right_eq : splitChild? row27785Orientation.signs box27785_10_gram10_left 0 0 4 8 (-66419593966142) true = box27785_10_gram11_right := by decide +kernel

theorem box27785_10_gram12_run : box27785_10_gram11_left.bind (run row27785Orientation.signs 0 0x0) = box27785_10_gram11_left :=
  run_from_zero row27785Orientation.signs 0 box27785_10_gram11_left

def box27785_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram11_left 0 0 3 4 (86887744548585) false).map Grid.toRows)
def box27785_10_gram12_left : Option (Grid 12) := box27785_10_gram12_leftRows.map Grid.ofRows
theorem box27785_10_gram12_left_eq : splitChild? row27785Orientation.signs box27785_10_gram11_left 0 0 3 4 (86887744548585) false = box27785_10_gram12_left := by decide +kernel

def box27785_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram11_left 0 0 3 4 (86887744548585) true).map Grid.toRows)
def box27785_10_gram12_right : Option (Grid 12) := box27785_10_gram12_rightRows.map Grid.ofRows
theorem box27785_10_gram12_right_eq : splitChild? row27785Orientation.signs box27785_10_gram11_left 0 0 3 4 (86887744548585) true = box27785_10_gram12_right := by decide +kernel

def box27785_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram12_right.bind (run row27785Orientation.signs 2 0xb493b384))).map Grid.toRows)
def box27785_10_gram22_run0 : Option (Grid 12) := box27785_10_gram22_run0Rows.map Grid.ofRows
theorem box27785_10_gram22_run0_eq : (box27785_10_gram12_right.bind (run row27785Orientation.signs 2 0xb493b384)) = box27785_10_gram22_run0 := by decide +kernel

theorem box27785_10_gram22_run : box27785_10_gram12_right.bind (run row27785Orientation.signs 2 0xb493b384) = box27785_10_gram22_run0 :=
  box27785_10_gram22_run0_eq

def box27785_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram22_run0 0 0 4 8 (-87426531517088) false).map Grid.toRows)
def box27785_10_gram22_left : Option (Grid 12) := box27785_10_gram22_leftRows.map Grid.ofRows
theorem box27785_10_gram22_left_eq : splitChild? row27785Orientation.signs box27785_10_gram22_run0 0 0 4 8 (-87426531517088) false = box27785_10_gram22_left := by decide +kernel

def box27785_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram22_run0 0 0 4 8 (-87426531517088) true).map Grid.toRows)
def box27785_10_gram22_right : Option (Grid 12) := box27785_10_gram22_rightRows.map Grid.ofRows
theorem box27785_10_gram22_right_eq : splitChild? row27785Orientation.signs box27785_10_gram22_run0 0 0 4 8 (-87426531517088) true = box27785_10_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
