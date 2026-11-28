module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27924 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27924_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27924Pattern row27924Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box27924_6_start : Option (Grid 12) := box27924_6_startRows.map Grid.ofRows
theorem box27924_6_start_eq : (some (angleStart row27924Pattern row27924Cuts (206004498580110, 206373934487043))) = box27924_6_start := by decide +kernel

def box27924_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_start.bind (run row27924Orientation.signs 4 0xa0417398a184b093))).map Grid.toRows)
def box27924_6_gram0_run0 : Option (Grid 12) := box27924_6_gram0_run0Rows.map Grid.ofRows
theorem box27924_6_gram0_run0_eq : (box27924_6_start.bind (run row27924Orientation.signs 4 0xa0417398a184b093)) = box27924_6_gram0_run0 := by decide +kernel

theorem box27924_6_gram0_run : box27924_6_start.bind (run row27924Orientation.signs 4 0xa0417398a184b093) = box27924_6_gram0_run0 :=
  box27924_6_gram0_run0_eq

def box27924_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram0_run0 0 0 1 7 (-113219021286511) false).map Grid.toRows)
def box27924_6_gram0_left : Option (Grid 12) := box27924_6_gram0_leftRows.map Grid.ofRows
theorem box27924_6_gram0_left_eq : splitChild? row27924Orientation.signs box27924_6_gram0_run0 0 0 1 7 (-113219021286511) false = box27924_6_gram0_left := by decide +kernel

def box27924_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram0_run0 0 0 1 7 (-113219021286511) true).map Grid.toRows)
def box27924_6_gram0_right : Option (Grid 12) := box27924_6_gram0_rightRows.map Grid.ofRows
theorem box27924_6_gram0_right_eq : splitChild? row27924Orientation.signs box27924_6_gram0_run0 0 0 1 7 (-113219021286511) true = box27924_6_gram0_right := by decide +kernel

theorem box27924_6_gram16_run : box27924_6_gram0_right.bind (run row27924Orientation.signs 0 0x0) = box27924_6_gram0_right :=
  run_from_zero row27924Orientation.signs 0 box27924_6_gram0_right

def box27924_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram0_right 0 0 3 7 (97564173193809) false).map Grid.toRows)
def box27924_6_gram16_left : Option (Grid 12) := box27924_6_gram16_leftRows.map Grid.ofRows
theorem box27924_6_gram16_left_eq : splitChild? row27924Orientation.signs box27924_6_gram0_right 0 0 3 7 (97564173193809) false = box27924_6_gram16_left := by decide +kernel

def box27924_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram0_right 0 0 3 7 (97564173193809) true).map Grid.toRows)
def box27924_6_gram16_right : Option (Grid 12) := box27924_6_gram16_rightRows.map Grid.ofRows
theorem box27924_6_gram16_right_eq : splitChild? row27924Orientation.signs box27924_6_gram0_right 0 0 3 7 (97564173193809) true = box27924_6_gram16_right := by decide +kernel

theorem box27924_6_gram17_run : box27924_6_gram16_left.bind (run row27924Orientation.signs 0 0x0) = box27924_6_gram16_left :=
  run_from_zero row27924Orientation.signs 0 box27924_6_gram16_left

def box27924_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram16_left 0 0 1 7 (-66641564686245) false).map Grid.toRows)
def box27924_6_gram17_left : Option (Grid 12) := box27924_6_gram17_leftRows.map Grid.ofRows
theorem box27924_6_gram17_left_eq : splitChild? row27924Orientation.signs box27924_6_gram16_left 0 0 1 7 (-66641564686245) false = box27924_6_gram17_left := by decide +kernel

def box27924_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram16_left 0 0 1 7 (-66641564686245) true).map Grid.toRows)
def box27924_6_gram17_right : Option (Grid 12) := box27924_6_gram17_rightRows.map Grid.ofRows
theorem box27924_6_gram17_right_eq : splitChild? row27924Orientation.signs box27924_6_gram16_left 0 0 1 7 (-66641564686245) true = box27924_6_gram17_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
