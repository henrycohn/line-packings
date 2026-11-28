module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27702 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27702_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27702Pattern row27702Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27702_14_start : Option (Grid 12) := box27702_14_startRows.map Grid.ofRows
theorem box27702_14_start_eq : (some (angleStart row27702Pattern row27702Cuts (208959985835573, 209329421742506))) = box27702_14_start := by decide +kernel

def box27702_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_start.bind (run row27702Orientation.signs 8 0xb29692b6b29661b892b6b296a953b041))).map Grid.toRows)
def box27702_14_gram0_run0 : Option (Grid 12) := box27702_14_gram0_run0Rows.map Grid.ofRows
theorem box27702_14_gram0_run0_eq : (box27702_14_start.bind (run row27702Orientation.signs 8 0xb29692b6b29661b892b6b296a953b041)) = box27702_14_gram0_run0 := by decide +kernel

theorem box27702_14_gram0_run : box27702_14_start.bind (run row27702Orientation.signs 8 0xb29692b6b29661b892b6b296a953b041) = box27702_14_gram0_run0 :=
  box27702_14_gram0_run0_eq

def box27702_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram0_run0 0 0 3 11 (-130360724871544) false).map Grid.toRows)
def box27702_14_gram0_left : Option (Grid 12) := box27702_14_gram0_leftRows.map Grid.ofRows
theorem box27702_14_gram0_left_eq : splitChild? row27702Orientation.signs box27702_14_gram0_run0 0 0 3 11 (-130360724871544) false = box27702_14_gram0_left := by decide +kernel

def box27702_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram0_run0 0 0 3 11 (-130360724871544) true).map Grid.toRows)
def box27702_14_gram0_right : Option (Grid 12) := box27702_14_gram0_rightRows.map Grid.ofRows
theorem box27702_14_gram0_right_eq : splitChild? row27702Orientation.signs box27702_14_gram0_run0 0 0 3 11 (-130360724871544) true = box27702_14_gram0_right := by decide +kernel

theorem box27702_14_gram32_run : box27702_14_gram0_right.bind (run row27702Orientation.signs 0 0x0) = box27702_14_gram0_right :=
  run_from_zero row27702Orientation.signs 0 box27702_14_gram0_right

def box27702_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram0_right 0 0 1 11 (107029183785389) false).map Grid.toRows)
def box27702_14_gram32_left : Option (Grid 12) := box27702_14_gram32_leftRows.map Grid.ofRows
theorem box27702_14_gram32_left_eq : splitChild? row27702Orientation.signs box27702_14_gram0_right 0 0 1 11 (107029183785389) false = box27702_14_gram32_left := by decide +kernel

def box27702_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram0_right 0 0 1 11 (107029183785389) true).map Grid.toRows)
def box27702_14_gram32_right : Option (Grid 12) := box27702_14_gram32_rightRows.map Grid.ofRows
theorem box27702_14_gram32_right_eq : splitChild? row27702Orientation.signs box27702_14_gram0_right 0 0 1 11 (107029183785389) true = box27702_14_gram32_right := by decide +kernel

theorem box27702_14_gram33_run : box27702_14_gram32_left.bind (run row27702Orientation.signs 0 0x0) = box27702_14_gram32_left :=
  run_from_zero row27702Orientation.signs 0 box27702_14_gram32_left

def box27702_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram32_left 0 0 3 11 (-90876376436063) false).map Grid.toRows)
def box27702_14_gram33_left : Option (Grid 12) := box27702_14_gram33_leftRows.map Grid.ofRows
theorem box27702_14_gram33_left_eq : splitChild? row27702Orientation.signs box27702_14_gram32_left 0 0 3 11 (-90876376436063) false = box27702_14_gram33_left := by decide +kernel

def box27702_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram32_left 0 0 3 11 (-90876376436063) true).map Grid.toRows)
def box27702_14_gram33_right : Option (Grid 12) := box27702_14_gram33_rightRows.map Grid.ofRows
theorem box27702_14_gram33_right_eq : splitChild? row27702Orientation.signs box27702_14_gram32_left 0 0 3 11 (-90876376436063) true = box27702_14_gram33_right := by decide +kernel

def box27702_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram33_left.bind (run row27702Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
def box27702_14_gram34_run0 : Option (Grid 12) := box27702_14_gram34_run0Rows.map Grid.ofRows
theorem box27702_14_gram34_run0_eq : (box27702_14_gram33_left.bind (run row27702Orientation.signs 2 0xa3b8ba53)) = box27702_14_gram34_run0 := by decide +kernel

theorem box27702_14_gram34_run : box27702_14_gram33_left.bind (run row27702Orientation.signs 2 0xa3b8ba53) = box27702_14_gram34_run0 :=
  box27702_14_gram34_run0_eq

def box27702_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram34_run0 0 0 1 11 (67903773022049) false).map Grid.toRows)
def box27702_14_gram34_left : Option (Grid 12) := box27702_14_gram34_leftRows.map Grid.ofRows
theorem box27702_14_gram34_left_eq : splitChild? row27702Orientation.signs box27702_14_gram34_run0 0 0 1 11 (67903773022049) false = box27702_14_gram34_left := by decide +kernel

def box27702_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram34_run0 0 0 1 11 (67903773022049) true).map Grid.toRows)
def box27702_14_gram34_right : Option (Grid 12) := box27702_14_gram34_rightRows.map Grid.ofRows
theorem box27702_14_gram34_right_eq : splitChild? row27702Orientation.signs box27702_14_gram34_run0 0 0 1 11 (67903773022049) true = box27702_14_gram34_right := by decide +kernel

def box27702_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram34_right.bind (run row27702Orientation.signs 2 0x43b1b041))).map Grid.toRows)
def box27702_14_gram56_run0 : Option (Grid 12) := box27702_14_gram56_run0Rows.map Grid.ofRows
theorem box27702_14_gram56_run0_eq : (box27702_14_gram34_right.bind (run row27702Orientation.signs 2 0x43b1b041)) = box27702_14_gram56_run0 := by decide +kernel

theorem box27702_14_gram56_run : box27702_14_gram34_right.bind (run row27702Orientation.signs 2 0x43b1b041) = box27702_14_gram56_run0 :=
  box27702_14_gram56_run0_eq

def box27702_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram56_run0 0 0 3 11 (-110618550653804) false).map Grid.toRows)
def box27702_14_gram56_left : Option (Grid 12) := box27702_14_gram56_leftRows.map Grid.ofRows
theorem box27702_14_gram56_left_eq : splitChild? row27702Orientation.signs box27702_14_gram56_run0 0 0 3 11 (-110618550653804) false = box27702_14_gram56_left := by decide +kernel

def box27702_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram56_run0 0 0 3 11 (-110618550653804) true).map Grid.toRows)
def box27702_14_gram56_right : Option (Grid 12) := box27702_14_gram56_rightRows.map Grid.ofRows
theorem box27702_14_gram56_right_eq : splitChild? row27702Orientation.signs box27702_14_gram56_run0 0 0 3 11 (-110618550653804) true = box27702_14_gram56_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
