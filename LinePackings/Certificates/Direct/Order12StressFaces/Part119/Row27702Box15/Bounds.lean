module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27702_15_start : Option (Grid 12) := box27702_15_startRows.map Grid.ofRows
theorem box27702_15_start_eq : (some (angleStart row27702Pattern row27702Cuts (209329421742506, 209698857649439))) = box27702_15_start := by decide +kernel

def box27702_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_start.bind (run row27702Orientation.signs 12 0xb2962130321092b6b2962130321092b6b296a953b0412130))).map Grid.toRows)
def box27702_15_gram0_run0 : Option (Grid 12) := box27702_15_gram0_run0Rows.map Grid.ofRows
theorem box27702_15_gram0_run0_eq : (box27702_15_start.bind (run row27702Orientation.signs 12 0xb2962130321092b6b2962130321092b6b296a953b0412130)) = box27702_15_gram0_run0 := by decide +kernel

theorem box27702_15_gram0_run : box27702_15_start.bind (run row27702Orientation.signs 12 0xb2962130321092b6b2962130321092b6b296a953b0412130) = box27702_15_gram0_run0 :=
  box27702_15_gram0_run0_eq

def box27702_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram0_run0 0 0 3 11 (-130934955505240) false).map Grid.toRows)
def box27702_15_gram0_left : Option (Grid 12) := box27702_15_gram0_leftRows.map Grid.ofRows
theorem box27702_15_gram0_left_eq : splitChild? row27702Orientation.signs box27702_15_gram0_run0 0 0 3 11 (-130934955505240) false = box27702_15_gram0_left := by decide +kernel

def box27702_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram0_run0 0 0 3 11 (-130934955505240) true).map Grid.toRows)
def box27702_15_gram0_right : Option (Grid 12) := box27702_15_gram0_rightRows.map Grid.ofRows
theorem box27702_15_gram0_right_eq : splitChild? row27702Orientation.signs box27702_15_gram0_run0 0 0 3 11 (-130934955505240) true = box27702_15_gram0_right := by decide +kernel

theorem box27702_15_gram30_run : box27702_15_gram0_right.bind (run row27702Orientation.signs 0 0x0) = box27702_15_gram0_right :=
  run_from_zero row27702Orientation.signs 0 box27702_15_gram0_right

def box27702_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram0_right 0 0 1 11 (107157470436225) false).map Grid.toRows)
def box27702_15_gram30_left : Option (Grid 12) := box27702_15_gram30_leftRows.map Grid.ofRows
theorem box27702_15_gram30_left_eq : splitChild? row27702Orientation.signs box27702_15_gram0_right 0 0 1 11 (107157470436225) false = box27702_15_gram30_left := by decide +kernel

def box27702_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram0_right 0 0 1 11 (107157470436225) true).map Grid.toRows)
def box27702_15_gram30_right : Option (Grid 12) := box27702_15_gram30_rightRows.map Grid.ofRows
theorem box27702_15_gram30_right_eq : splitChild? row27702Orientation.signs box27702_15_gram0_right 0 0 1 11 (107157470436225) true = box27702_15_gram30_right := by decide +kernel

theorem box27702_15_gram31_run : box27702_15_gram30_left.bind (run row27702Orientation.signs 0 0x0) = box27702_15_gram30_left :=
  run_from_zero row27702Orientation.signs 0 box27702_15_gram30_left

def box27702_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram30_left 0 0 3 11 (-91553004433140) false).map Grid.toRows)
def box27702_15_gram31_left : Option (Grid 12) := box27702_15_gram31_leftRows.map Grid.ofRows
theorem box27702_15_gram31_left_eq : splitChild? row27702Orientation.signs box27702_15_gram30_left 0 0 3 11 (-91553004433140) false = box27702_15_gram31_left := by decide +kernel

def box27702_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram30_left 0 0 3 11 (-91553004433140) true).map Grid.toRows)
def box27702_15_gram31_right : Option (Grid 12) := box27702_15_gram31_rightRows.map Grid.ofRows
theorem box27702_15_gram31_right_eq : splitChild? row27702Orientation.signs box27702_15_gram30_left 0 0 3 11 (-91553004433140) true = box27702_15_gram31_right := by decide +kernel

def box27702_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram31_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
def box27702_15_gram32_run0 : Option (Grid 12) := box27702_15_gram32_run0Rows.map Grid.ofRows
theorem box27702_15_gram32_run0_eq : (box27702_15_gram31_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_15_gram32_run0 := by decide +kernel

theorem box27702_15_gram32_run : box27702_15_gram31_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_15_gram32_run0 :=
  box27702_15_gram32_run0_eq

def box27702_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram32_run0 0 0 1 11 (68516921194913) false).map Grid.toRows)
def box27702_15_gram32_left : Option (Grid 12) := box27702_15_gram32_leftRows.map Grid.ofRows
theorem box27702_15_gram32_left_eq : splitChild? row27702Orientation.signs box27702_15_gram32_run0 0 0 1 11 (68516921194913) false = box27702_15_gram32_left := by decide +kernel

def box27702_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram32_run0 0 0 1 11 (68516921194913) true).map Grid.toRows)
def box27702_15_gram32_right : Option (Grid 12) := box27702_15_gram32_rightRows.map Grid.ofRows
theorem box27702_15_gram32_right_eq : splitChild? row27702Orientation.signs box27702_15_gram32_run0 0 0 1 11 (68516921194913) true = box27702_15_gram32_right := by decide +kernel

def box27702_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_15_gram31_right.bind (run row27702Orientation.signs 5 0x43b963b898b386b3b093))).map Grid.toRows)
def box27702_15_gram83_run0 : Option (Grid 12) := box27702_15_gram83_run0Rows.map Grid.ofRows
theorem box27702_15_gram83_run0_eq : (box27702_15_gram31_right.bind (run row27702Orientation.signs 5 0x43b963b898b386b3b093)) = box27702_15_gram83_run0 := by decide +kernel

theorem box27702_15_gram83_run : box27702_15_gram31_right.bind (run row27702Orientation.signs 5 0x43b963b898b386b3b093) = box27702_15_gram83_run0 :=
  box27702_15_gram83_run0_eq

def box27702_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram83_run0 0 0 1 11 (68516921194913) false).map Grid.toRows)
def box27702_15_gram83_left : Option (Grid 12) := box27702_15_gram83_leftRows.map Grid.ofRows
theorem box27702_15_gram83_left_eq : splitChild? row27702Orientation.signs box27702_15_gram83_run0 0 0 1 11 (68516921194913) false = box27702_15_gram83_left := by decide +kernel

def box27702_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_15_gram83_run0 0 0 1 11 (68516921194913) true).map Grid.toRows)
def box27702_15_gram83_right : Option (Grid 12) := box27702_15_gram83_rightRows.map Grid.ofRows
theorem box27702_15_gram83_right_eq : splitChild? row27702Orientation.signs box27702_15_gram83_run0 0 0 1 11 (68516921194913) true = box27702_15_gram83_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
