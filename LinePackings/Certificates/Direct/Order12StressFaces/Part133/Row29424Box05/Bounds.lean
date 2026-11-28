module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box29424_5_start : Option (Grid 12) := box29424_5_startRows.map Grid.ofRows
theorem box29424_5_start_eq : (some (angleStart row29424Pattern row29424Cuts (205635062673177, 206004498580110))) = box29424_5_start := by decide +kernel

def box29424_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_start.bind (run row29424Orientation.signs 2 0x71407130))).map Grid.toRows)
def box29424_5_gram0_run0 : Option (Grid 12) := box29424_5_gram0_run0Rows.map Grid.ofRows
theorem box29424_5_gram0_run0_eq : (box29424_5_start.bind (run row29424Orientation.signs 2 0x71407130)) = box29424_5_gram0_run0 := by decide +kernel

theorem box29424_5_gram0_run : box29424_5_start.bind (run row29424Orientation.signs 2 0x71407130) = box29424_5_gram0_run0 :=
  box29424_5_gram0_run0_eq

def box29424_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram0_run0 0 0 0 8 (117626068454432) false).map Grid.toRows)
def box29424_5_gram0_left : Option (Grid 12) := box29424_5_gram0_leftRows.map Grid.ofRows
theorem box29424_5_gram0_left_eq : splitChild? row29424Orientation.signs box29424_5_gram0_run0 0 0 0 8 (117626068454432) false = box29424_5_gram0_left := by decide +kernel

def box29424_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram0_run0 0 0 0 8 (117626068454432) true).map Grid.toRows)
def box29424_5_gram0_right : Option (Grid 12) := box29424_5_gram0_rightRows.map Grid.ofRows
theorem box29424_5_gram0_right_eq : splitChild? row29424Orientation.signs box29424_5_gram0_run0 0 0 0 8 (117626068454432) true = box29424_5_gram0_right := by decide +kernel

theorem box29424_5_gram8_run : box29424_5_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_5_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_5_gram0_right

def box29424_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram0_right 0 0 2 4 (-101950244670196) false).map Grid.toRows)
def box29424_5_gram8_left : Option (Grid 12) := box29424_5_gram8_leftRows.map Grid.ofRows
theorem box29424_5_gram8_left_eq : splitChild? row29424Orientation.signs box29424_5_gram0_right 0 0 2 4 (-101950244670196) false = box29424_5_gram8_left := by decide +kernel

def box29424_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram0_right 0 0 2 4 (-101950244670196) true).map Grid.toRows)
def box29424_5_gram8_right : Option (Grid 12) := box29424_5_gram8_rightRows.map Grid.ofRows
theorem box29424_5_gram8_right_eq : splitChild? row29424Orientation.signs box29424_5_gram0_right 0 0 2 4 (-101950244670196) true = box29424_5_gram8_right := by decide +kernel

theorem box29424_5_gram9_run : box29424_5_gram8_left.bind (run row29424Orientation.signs 0 0x0) = box29424_5_gram8_left :=
  run_from_zero row29424Orientation.signs 0 box29424_5_gram8_left

def box29424_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram8_left 0 0 0 8 (161815283517271) false).map Grid.toRows)
def box29424_5_gram9_left : Option (Grid 12) := box29424_5_gram9_leftRows.map Grid.ofRows
theorem box29424_5_gram9_left_eq : splitChild? row29424Orientation.signs box29424_5_gram8_left 0 0 0 8 (161815283517271) false = box29424_5_gram9_left := by decide +kernel

def box29424_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram8_left 0 0 0 8 (161815283517271) true).map Grid.toRows)
def box29424_5_gram9_right : Option (Grid 12) := box29424_5_gram9_rightRows.map Grid.ofRows
theorem box29424_5_gram9_right_eq : splitChild? row29424Orientation.signs box29424_5_gram8_left 0 0 0 8 (161815283517271) true = box29424_5_gram9_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
