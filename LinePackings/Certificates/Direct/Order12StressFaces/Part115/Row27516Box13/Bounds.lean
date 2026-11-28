module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27516 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27516_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27516Pattern row27516Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27516_13_start : Option (Grid 12) := box27516_13_startRows.map Grid.ofRows
theorem box27516_13_start_eq : (some (angleStart row27516Pattern row27516Cuts (208590549928640, 208959985835573))) = box27516_13_start := by decide +kernel

def box27516_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_13_start.bind (run row27516Orientation.signs 2 0x9184b261))).map Grid.toRows)
def box27516_13_gram0_run0 : Option (Grid 12) := box27516_13_gram0_run0Rows.map Grid.ofRows
theorem box27516_13_gram0_run0_eq : (box27516_13_start.bind (run row27516Orientation.signs 2 0x9184b261)) = box27516_13_gram0_run0 := by decide +kernel

theorem box27516_13_gram0_run : box27516_13_start.bind (run row27516Orientation.signs 2 0x9184b261) = box27516_13_gram0_run0 :=
  box27516_13_gram0_run0_eq

def box27516_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram0_run0 0 0 5 9 (-104844571845380) false).map Grid.toRows)
def box27516_13_gram0_left : Option (Grid 12) := box27516_13_gram0_leftRows.map Grid.ofRows
theorem box27516_13_gram0_left_eq : splitChild? row27516Orientation.signs box27516_13_gram0_run0 0 0 5 9 (-104844571845380) false = box27516_13_gram0_left := by decide +kernel

def box27516_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram0_run0 0 0 5 9 (-104844571845380) true).map Grid.toRows)
def box27516_13_gram0_right : Option (Grid 12) := box27516_13_gram0_rightRows.map Grid.ofRows
theorem box27516_13_gram0_right_eq : splitChild? row27516Orientation.signs box27516_13_gram0_run0 0 0 5 9 (-104844571845380) true = box27516_13_gram0_right := by decide +kernel

theorem box27516_13_gram16_run : box27516_13_gram0_right.bind (run row27516Orientation.signs 0 0x0) = box27516_13_gram0_right :=
  run_from_zero row27516Orientation.signs 0 box27516_13_gram0_right

def box27516_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram0_right 0 0 1 9 (129449587584145) false).map Grid.toRows)
def box27516_13_gram16_left : Option (Grid 12) := box27516_13_gram16_leftRows.map Grid.ofRows
theorem box27516_13_gram16_left_eq : splitChild? row27516Orientation.signs box27516_13_gram0_right 0 0 1 9 (129449587584145) false = box27516_13_gram16_left := by decide +kernel

def box27516_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram0_right 0 0 1 9 (129449587584145) true).map Grid.toRows)
def box27516_13_gram16_right : Option (Grid 12) := box27516_13_gram16_rightRows.map Grid.ofRows
theorem box27516_13_gram16_right_eq : splitChild? row27516Orientation.signs box27516_13_gram0_right 0 0 1 9 (129449587584145) true = box27516_13_gram16_right := by decide +kernel

theorem box27516_13_gram17_run : box27516_13_gram16_left.bind (run row27516Orientation.signs 0 0x0) = box27516_13_gram16_left :=
  run_from_zero row27516Orientation.signs 0 box27516_13_gram16_left

def box27516_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram16_left 0 0 5 9 (-66263431973854) false).map Grid.toRows)
def box27516_13_gram17_left : Option (Grid 12) := box27516_13_gram17_leftRows.map Grid.ofRows
theorem box27516_13_gram17_left_eq : splitChild? row27516Orientation.signs box27516_13_gram16_left 0 0 5 9 (-66263431973854) false = box27516_13_gram17_left := by decide +kernel

def box27516_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram16_left 0 0 5 9 (-66263431973854) true).map Grid.toRows)
def box27516_13_gram17_right : Option (Grid 12) := box27516_13_gram17_rightRows.map Grid.ofRows
theorem box27516_13_gram17_right_eq : splitChild? row27516Orientation.signs box27516_13_gram16_left 0 0 5 9 (-66263431973854) true = box27516_13_gram17_right := by decide +kernel

theorem box27516_13_gram18_run : box27516_13_gram17_left.bind (run row27516Orientation.signs 0 0x0) = box27516_13_gram17_left :=
  run_from_zero row27516Orientation.signs 0 box27516_13_gram17_left

def box27516_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram17_left 0 0 1 9 (92805343770032) false).map Grid.toRows)
def box27516_13_gram18_left : Option (Grid 12) := box27516_13_gram18_leftRows.map Grid.ofRows
theorem box27516_13_gram18_left_eq : splitChild? row27516Orientation.signs box27516_13_gram17_left 0 0 1 9 (92805343770032) false = box27516_13_gram18_left := by decide +kernel

def box27516_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_13_gram17_left 0 0 1 9 (92805343770032) true).map Grid.toRows)
def box27516_13_gram18_right : Option (Grid 12) := box27516_13_gram18_rightRows.map Grid.ofRows
theorem box27516_13_gram18_right_eq : splitChild? row27516Orientation.signs box27516_13_gram17_left 0 0 1 9 (92805343770032) true = box27516_13_gram18_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
