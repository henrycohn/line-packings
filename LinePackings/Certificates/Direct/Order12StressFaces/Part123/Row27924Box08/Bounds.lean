module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27924 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27924_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27924Pattern row27924Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27924_8_start : Option (Grid 12) := box27924_8_startRows.map Grid.ofRows
theorem box27924_8_start_eq : (some (angleStart row27924Pattern row27924Cuts (206743370393976, 207112806300908))) = box27924_8_start := by decide +kernel

def box27924_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_start.bind (run row27924Orientation.signs 3 0x7398a184b093))).map Grid.toRows)
def box27924_8_gram0_run0 : Option (Grid 12) := box27924_8_gram0_run0Rows.map Grid.ofRows
theorem box27924_8_gram0_run0_eq : (box27924_8_start.bind (run row27924Orientation.signs 3 0x7398a184b093)) = box27924_8_gram0_run0 := by decide +kernel

theorem box27924_8_gram0_run : box27924_8_start.bind (run row27924Orientation.signs 3 0x7398a184b093) = box27924_8_gram0_run0 :=
  box27924_8_gram0_run0_eq

def box27924_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram0_run0 0 0 1 7 (-113612403001797) false).map Grid.toRows)
def box27924_8_gram0_left : Option (Grid 12) := box27924_8_gram0_leftRows.map Grid.ofRows
theorem box27924_8_gram0_left_eq : splitChild? row27924Orientation.signs box27924_8_gram0_run0 0 0 1 7 (-113612403001797) false = box27924_8_gram0_left := by decide +kernel

def box27924_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram0_run0 0 0 1 7 (-113612403001797) true).map Grid.toRows)
def box27924_8_gram0_right : Option (Grid 12) := box27924_8_gram0_rightRows.map Grid.ofRows
theorem box27924_8_gram0_right_eq : splitChild? row27924Orientation.signs box27924_8_gram0_run0 0 0 1 7 (-113612403001797) true = box27924_8_gram0_right := by decide +kernel

theorem box27924_8_gram16_run : box27924_8_gram0_right.bind (run row27924Orientation.signs 0 0x0) = box27924_8_gram0_right :=
  run_from_zero row27924Orientation.signs 0 box27924_8_gram0_right

def box27924_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram0_right 0 0 3 7 (99142224510928) false).map Grid.toRows)
def box27924_8_gram16_left : Option (Grid 12) := box27924_8_gram16_leftRows.map Grid.ofRows
theorem box27924_8_gram16_left_eq : splitChild? row27924Orientation.signs box27924_8_gram0_right 0 0 3 7 (99142224510928) false = box27924_8_gram16_left := by decide +kernel

def box27924_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram0_right 0 0 3 7 (99142224510928) true).map Grid.toRows)
def box27924_8_gram16_right : Option (Grid 12) := box27924_8_gram16_rightRows.map Grid.ofRows
theorem box27924_8_gram16_right_eq : splitChild? row27924Orientation.signs box27924_8_gram0_right 0 0 3 7 (99142224510928) true = box27924_8_gram16_right := by decide +kernel

theorem box27924_8_gram17_run : box27924_8_gram16_left.bind (run row27924Orientation.signs 0 0x0) = box27924_8_gram16_left :=
  run_from_zero row27924Orientation.signs 0 box27924_8_gram16_left

def box27924_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram16_left 0 0 1 7 (-67921718699945) false).map Grid.toRows)
def box27924_8_gram17_left : Option (Grid 12) := box27924_8_gram17_leftRows.map Grid.ofRows
theorem box27924_8_gram17_left_eq : splitChild? row27924Orientation.signs box27924_8_gram16_left 0 0 1 7 (-67921718699945) false = box27924_8_gram17_left := by decide +kernel

def box27924_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram16_left 0 0 1 7 (-67921718699945) true).map Grid.toRows)
def box27924_8_gram17_right : Option (Grid 12) := box27924_8_gram17_rightRows.map Grid.ofRows
theorem box27924_8_gram17_right_eq : splitChild? row27924Orientation.signs box27924_8_gram16_left 0 0 1 7 (-67921718699945) true = box27924_8_gram17_right := by decide +kernel

def box27924_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram17_left.bind (run row27924Orientation.signs 1 0x8271))).map Grid.toRows)
def box27924_8_gram18_run0 : Option (Grid 12) := box27924_8_gram18_run0Rows.map Grid.ofRows
theorem box27924_8_gram18_run0_eq : (box27924_8_gram17_left.bind (run row27924Orientation.signs 1 0x8271)) = box27924_8_gram18_run0 := by decide +kernel

theorem box27924_8_gram18_run : box27924_8_gram17_left.bind (run row27924Orientation.signs 1 0x8271) = box27924_8_gram18_run0 :=
  box27924_8_gram18_run0_eq

def box27924_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram18_run0 0 0 3 7 (60686629454510) false).map Grid.toRows)
def box27924_8_gram18_left : Option (Grid 12) := box27924_8_gram18_leftRows.map Grid.ofRows
theorem box27924_8_gram18_left_eq : splitChild? row27924Orientation.signs box27924_8_gram18_run0 0 0 3 7 (60686629454510) false = box27924_8_gram18_left := by decide +kernel

def box27924_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_8_gram18_run0 0 0 3 7 (60686629454510) true).map Grid.toRows)
def box27924_8_gram18_right : Option (Grid 12) := box27924_8_gram18_rightRows.map Grid.ofRows
theorem box27924_8_gram18_right_eq : splitChild? row27924Orientation.signs box27924_8_gram18_run0 0 0 3 7 (60686629454510) true = box27924_8_gram18_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
