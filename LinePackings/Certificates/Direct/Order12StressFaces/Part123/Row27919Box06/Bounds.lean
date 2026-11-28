module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box27919_6_start : Option (Grid 12) := box27919_6_startRows.map Grid.ofRows
theorem box27919_6_start_eq : (some (angleStart row27919Pattern row27919Cuts (206004498580110, 206373934487043))) = box27919_6_start := by decide +kernel

def box27919_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_start.bind (run row27919Orientation.signs 3 0x92b5b152b052))).map Grid.toRows)
def box27919_6_gram0_run0 : Option (Grid 12) := box27919_6_gram0_run0Rows.map Grid.ofRows
theorem box27919_6_gram0_run0_eq : (box27919_6_start.bind (run row27919Orientation.signs 3 0x92b5b152b052)) = box27919_6_gram0_run0 := by decide +kernel

theorem box27919_6_gram0_run : box27919_6_start.bind (run row27919Orientation.signs 3 0x92b5b152b052) = box27919_6_gram0_run0 :=
  box27919_6_gram0_run0_eq

def box27919_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram0_run0 0 0 1 7 (-113219021286511) false).map Grid.toRows)
def box27919_6_gram0_left : Option (Grid 12) := box27919_6_gram0_leftRows.map Grid.ofRows
theorem box27919_6_gram0_left_eq : splitChild? row27919Orientation.signs box27919_6_gram0_run0 0 0 1 7 (-113219021286511) false = box27919_6_gram0_left := by decide +kernel

def box27919_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram0_run0 0 0 1 7 (-113219021286511) true).map Grid.toRows)
def box27919_6_gram0_right : Option (Grid 12) := box27919_6_gram0_rightRows.map Grid.ofRows
theorem box27919_6_gram0_right_eq : splitChild? row27919Orientation.signs box27919_6_gram0_run0 0 0 1 7 (-113219021286511) true = box27919_6_gram0_right := by decide +kernel

theorem box27919_6_gram24_run : box27919_6_gram0_right.bind (run row27919Orientation.signs 0 0x0) = box27919_6_gram0_right :=
  run_from_zero row27919Orientation.signs 0 box27919_6_gram0_right

def box27919_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram0_right 0 0 3 7 (113219021286510) false).map Grid.toRows)
def box27919_6_gram24_left : Option (Grid 12) := box27919_6_gram24_leftRows.map Grid.ofRows
theorem box27919_6_gram24_left_eq : splitChild? row27919Orientation.signs box27919_6_gram0_right 0 0 3 7 (113219021286510) false = box27919_6_gram24_left := by decide +kernel

def box27919_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram0_right 0 0 3 7 (113219021286510) true).map Grid.toRows)
def box27919_6_gram24_right : Option (Grid 12) := box27919_6_gram24_rightRows.map Grid.ofRows
theorem box27919_6_gram24_right_eq : splitChild? row27919Orientation.signs box27919_6_gram0_right 0 0 3 7 (113219021286510) true = box27919_6_gram24_right := by decide +kernel

theorem box27919_6_gram25_run : box27919_6_gram24_left.bind (run row27919Orientation.signs 0 0x0) = box27919_6_gram24_left :=
  run_from_zero row27919Orientation.signs 0 box27919_6_gram24_left

def box27919_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram24_left 0 0 1 7 (-66641564686245) false).map Grid.toRows)
def box27919_6_gram25_left : Option (Grid 12) := box27919_6_gram25_leftRows.map Grid.ofRows
theorem box27919_6_gram25_left_eq : splitChild? row27919Orientation.signs box27919_6_gram24_left 0 0 1 7 (-66641564686245) false = box27919_6_gram25_left := by decide +kernel

def box27919_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram24_left 0 0 1 7 (-66641564686245) true).map Grid.toRows)
def box27919_6_gram25_right : Option (Grid 12) := box27919_6_gram25_rightRows.map Grid.ofRows
theorem box27919_6_gram25_right_eq : splitChild? row27919Orientation.signs box27919_6_gram24_left 0 0 1 7 (-66641564686245) true = box27919_6_gram25_right := by decide +kernel

def box27919_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_6_gram25_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
def box27919_6_gram26_run0 : Option (Grid 12) := box27919_6_gram26_run0Rows.map Grid.ofRows
theorem box27919_6_gram26_run0_eq : (box27919_6_gram25_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_6_gram26_run0 := by decide +kernel

theorem box27919_6_gram26_run : box27919_6_gram25_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_6_gram26_run0 :=
  box27919_6_gram26_run0_eq

def box27919_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram26_run0 0 0 3 7 (66641564686244) false).map Grid.toRows)
def box27919_6_gram26_left : Option (Grid 12) := box27919_6_gram26_leftRows.map Grid.ofRows
theorem box27919_6_gram26_left_eq : splitChild? row27919Orientation.signs box27919_6_gram26_run0 0 0 3 7 (66641564686244) false = box27919_6_gram26_left := by decide +kernel

def box27919_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram26_run0 0 0 3 7 (66641564686244) true).map Grid.toRows)
def box27919_6_gram26_right : Option (Grid 12) := box27919_6_gram26_rightRows.map Grid.ofRows
theorem box27919_6_gram26_right_eq : splitChild? row27919Orientation.signs box27919_6_gram26_run0 0 0 3 7 (66641564686244) true = box27919_6_gram26_right := by decide +kernel

theorem box27919_6_gram66_run : box27919_6_gram26_right.bind (run row27919Orientation.signs 0 0x0) = box27919_6_gram26_right :=
  run_from_zero row27919Orientation.signs 0 box27919_6_gram26_right

def box27919_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram26_right 0 0 1 7 (-89930292986378) false).map Grid.toRows)
def box27919_6_gram66_left : Option (Grid 12) := box27919_6_gram66_leftRows.map Grid.ofRows
theorem box27919_6_gram66_left_eq : splitChild? row27919Orientation.signs box27919_6_gram26_right 0 0 1 7 (-89930292986378) false = box27919_6_gram66_left := by decide +kernel

def box27919_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_6_gram26_right 0 0 1 7 (-89930292986378) true).map Grid.toRows)
def box27919_6_gram66_right : Option (Grid 12) := box27919_6_gram66_rightRows.map Grid.ofRows
theorem box27919_6_gram66_right_eq : splitChild? row27919Orientation.signs box27919_6_gram26_right 0 0 1 7 (-89930292986378) true = box27919_6_gram66_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
