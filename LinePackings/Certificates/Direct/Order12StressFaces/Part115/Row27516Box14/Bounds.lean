module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27516 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27516_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27516Pattern row27516Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27516_14_start : Option (Grid 12) := box27516_14_startRows.map Grid.ofRows
theorem box27516_14_start_eq : (some (angleStart row27516Pattern row27516Cuts (208959985835573, 209329421742506))) = box27516_14_start := by decide +kernel

def box27516_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_14_start.bind (run row27516Orientation.signs 4 0x9184ba53b2615061))).map Grid.toRows)
def box27516_14_gram0_run0 : Option (Grid 12) := box27516_14_gram0_run0Rows.map Grid.ofRows
theorem box27516_14_gram0_run0_eq : (box27516_14_start.bind (run row27516Orientation.signs 4 0x9184ba53b2615061)) = box27516_14_gram0_run0 := by decide +kernel

theorem box27516_14_gram0_run : box27516_14_start.bind (run row27516Orientation.signs 4 0x9184ba53b2615061) = box27516_14_gram0_run0 :=
  box27516_14_gram0_run0_eq

def box27516_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram0_run0 0 0 5 9 (-104900962161510) false).map Grid.toRows)
def box27516_14_gram0_left : Option (Grid 12) := box27516_14_gram0_leftRows.map Grid.ofRows
theorem box27516_14_gram0_left_eq : splitChild? row27516Orientation.signs box27516_14_gram0_run0 0 0 5 9 (-104900962161510) false = box27516_14_gram0_left := by decide +kernel

def box27516_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram0_run0 0 0 5 9 (-104900962161510) true).map Grid.toRows)
def box27516_14_gram0_right : Option (Grid 12) := box27516_14_gram0_rightRows.map Grid.ofRows
theorem box27516_14_gram0_right_eq : splitChild? row27516Orientation.signs box27516_14_gram0_run0 0 0 5 9 (-104900962161510) true = box27516_14_gram0_right := by decide +kernel

theorem box27516_14_gram18_run : box27516_14_gram0_right.bind (run row27516Orientation.signs 0 0x0) = box27516_14_gram0_right :=
  run_from_zero row27516Orientation.signs 0 box27516_14_gram0_right

def box27516_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram0_right 0 0 1 9 (129428356423446) false).map Grid.toRows)
def box27516_14_gram18_left : Option (Grid 12) := box27516_14_gram18_leftRows.map Grid.ofRows
theorem box27516_14_gram18_left_eq : splitChild? row27516Orientation.signs box27516_14_gram0_right 0 0 1 9 (129428356423446) false = box27516_14_gram18_left := by decide +kernel

def box27516_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram0_right 0 0 1 9 (129428356423446) true).map Grid.toRows)
def box27516_14_gram18_right : Option (Grid 12) := box27516_14_gram18_rightRows.map Grid.ofRows
theorem box27516_14_gram18_right_eq : splitChild? row27516Orientation.signs box27516_14_gram0_right 0 0 1 9 (129428356423446) true = box27516_14_gram18_right := by decide +kernel

theorem box27516_14_gram19_run : box27516_14_gram18_left.bind (run row27516Orientation.signs 0 0x0) = box27516_14_gram18_left :=
  run_from_zero row27516Orientation.signs 0 box27516_14_gram18_left

def box27516_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram18_left 0 0 5 9 (-66839662210110) false).map Grid.toRows)
def box27516_14_gram19_left : Option (Grid 12) := box27516_14_gram19_leftRows.map Grid.ofRows
theorem box27516_14_gram19_left_eq : splitChild? row27516Orientation.signs box27516_14_gram18_left 0 0 5 9 (-66839662210110) false = box27516_14_gram19_left := by decide +kernel

def box27516_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram18_left 0 0 5 9 (-66839662210110) true).map Grid.toRows)
def box27516_14_gram19_right : Option (Grid 12) := box27516_14_gram19_rightRows.map Grid.ofRows
theorem box27516_14_gram19_right_eq : splitChild? row27516Orientation.signs box27516_14_gram18_left 0 0 5 9 (-66839662210110) true = box27516_14_gram19_right := by decide +kernel

theorem box27516_14_gram20_run : box27516_14_gram19_left.bind (run row27516Orientation.signs 0 0x0) = box27516_14_gram19_left :=
  run_from_zero row27516Orientation.signs 0 box27516_14_gram19_left

def box27516_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram19_left 0 0 1 9 (93251511405726) false).map Grid.toRows)
def box27516_14_gram20_left : Option (Grid 12) := box27516_14_gram20_leftRows.map Grid.ofRows
theorem box27516_14_gram20_left_eq : splitChild? row27516Orientation.signs box27516_14_gram19_left 0 0 1 9 (93251511405726) false = box27516_14_gram20_left := by decide +kernel

def box27516_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_14_gram19_left 0 0 1 9 (93251511405726) true).map Grid.toRows)
def box27516_14_gram20_right : Option (Grid 12) := box27516_14_gram20_rightRows.map Grid.ofRows
theorem box27516_14_gram20_right_eq : splitChild? row27516Orientation.signs box27516_14_gram19_left 0 0 1 9 (93251511405726) true = box27516_14_gram20_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
