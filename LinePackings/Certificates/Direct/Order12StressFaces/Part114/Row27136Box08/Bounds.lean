module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27136_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27136_8_start : Option (Grid 12) := box27136_8_startRows.map Grid.ofRows
theorem box27136_8_start_eq : (some (angleStart row27136Pattern row27136Cuts (206743370393976, 207112806300908))) = box27136_8_start := by decide +kernel

def box27136_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_start.bind (run row27136Orientation.signs 14 0x3210927676922130321092762130a697719454a3ba53a04376929041))).map Grid.toRows)
def box27136_8_gram0_run0 : Option (Grid 12) := box27136_8_gram0_run0Rows.map Grid.ofRows
theorem box27136_8_gram0_run0_eq : (box27136_8_start.bind (run row27136Orientation.signs 14 0x3210927676922130321092762130a697719454a3ba53a04376929041)) = box27136_8_gram0_run0 := by decide +kernel

theorem box27136_8_gram0_run : box27136_8_start.bind (run row27136Orientation.signs 14 0x3210927676922130321092762130a697719454a3ba53a04376929041) = box27136_8_gram0_run0 :=
  box27136_8_gram0_run0_eq

def box27136_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram0_run0 0 0 4 7 (-112896127136645) false).map Grid.toRows)
def box27136_8_gram0_left : Option (Grid 12) := box27136_8_gram0_leftRows.map Grid.ofRows
theorem box27136_8_gram0_left_eq : splitChild? row27136Orientation.signs box27136_8_gram0_run0 0 0 4 7 (-112896127136645) false = box27136_8_gram0_left := by decide +kernel

def box27136_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram0_run0 0 0 4 7 (-112896127136645) true).map Grid.toRows)
def box27136_8_gram0_right : Option (Grid 12) := box27136_8_gram0_rightRows.map Grid.ofRows
theorem box27136_8_gram0_right_eq : splitChild? row27136Orientation.signs box27136_8_gram0_run0 0 0 4 7 (-112896127136645) true = box27136_8_gram0_right := by decide +kernel

def box27136_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram0_right.bind (run row27136Orientation.signs 3 0xb198b9a3a974))).map Grid.toRows)
def box27136_8_gram2_run0 : Option (Grid 12) := box27136_8_gram2_run0Rows.map Grid.ofRows
theorem box27136_8_gram2_run0_eq : (box27136_8_gram0_right.bind (run row27136Orientation.signs 3 0xb198b9a3a974)) = box27136_8_gram2_run0 := by decide +kernel

theorem box27136_8_gram2_run : box27136_8_gram0_right.bind (run row27136Orientation.signs 3 0xb198b9a3a974) = box27136_8_gram2_run0 :=
  box27136_8_gram2_run0_eq

def box27136_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram2_run0 0 0 3 7 (116833522949415) false).map Grid.toRows)
def box27136_8_gram2_left : Option (Grid 12) := box27136_8_gram2_leftRows.map Grid.ofRows
theorem box27136_8_gram2_left_eq : splitChild? row27136Orientation.signs box27136_8_gram2_run0 0 0 3 7 (116833522949415) false = box27136_8_gram2_left := by decide +kernel

def box27136_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram2_run0 0 0 3 7 (116833522949415) true).map Grid.toRows)
def box27136_8_gram2_right : Option (Grid 12) := box27136_8_gram2_rightRows.map Grid.ofRows
theorem box27136_8_gram2_right_eq : splitChild? row27136Orientation.signs box27136_8_gram2_run0 0 0 3 7 (116833522949415) true = box27136_8_gram2_right := by decide +kernel

def box27136_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_8_gram2_right.bind (run row27136Orientation.signs 1 0xb051))).map Grid.toRows)
def box27136_8_gram18_run0 : Option (Grid 12) := box27136_8_gram18_run0Rows.map Grid.ofRows
theorem box27136_8_gram18_run0_eq : (box27136_8_gram2_right.bind (run row27136Orientation.signs 1 0xb051)) = box27136_8_gram18_run0 := by decide +kernel

theorem box27136_8_gram18_run : box27136_8_gram2_right.bind (run row27136Orientation.signs 1 0xb051) = box27136_8_gram18_run0 :=
  box27136_8_gram18_run0_eq

def box27136_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram18_run0 0 0 4 7 (-67563580767369) false).map Grid.toRows)
def box27136_8_gram18_left : Option (Grid 12) := box27136_8_gram18_leftRows.map Grid.ofRows
theorem box27136_8_gram18_left_eq : splitChild? row27136Orientation.signs box27136_8_gram18_run0 0 0 4 7 (-67563580767369) false = box27136_8_gram18_left := by decide +kernel

def box27136_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram18_run0 0 0 4 7 (-67563580767369) true).map Grid.toRows)
def box27136_8_gram18_right : Option (Grid 12) := box27136_8_gram18_rightRows.map Grid.ofRows
theorem box27136_8_gram18_right_eq : splitChild? row27136Orientation.signs box27136_8_gram18_run0 0 0 4 7 (-67563580767369) true = box27136_8_gram18_right := by decide +kernel

theorem box27136_8_gram28_run : box27136_8_gram18_right.bind (run row27136Orientation.signs 0 0x0) = box27136_8_gram18_right :=
  run_from_zero row27136Orientation.signs 0 box27136_8_gram18_right

def box27136_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram18_right 0 0 3 7 (161973164625161) false).map Grid.toRows)
def box27136_8_gram28_left : Option (Grid 12) := box27136_8_gram28_leftRows.map Grid.ofRows
theorem box27136_8_gram28_left_eq : splitChild? row27136Orientation.signs box27136_8_gram18_right 0 0 3 7 (161973164625161) false = box27136_8_gram28_left := by decide +kernel

def box27136_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram18_right 0 0 3 7 (161973164625161) true).map Grid.toRows)
def box27136_8_gram28_right : Option (Grid 12) := box27136_8_gram28_rightRows.map Grid.ofRows
theorem box27136_8_gram28_right_eq : splitChild? row27136Orientation.signs box27136_8_gram18_right 0 0 3 7 (161973164625161) true = box27136_8_gram28_right := by decide +kernel

theorem box27136_8_gram29_run : box27136_8_gram28_left.bind (run row27136Orientation.signs 0 0x0) = box27136_8_gram28_left :=
  run_from_zero row27136Orientation.signs 0 box27136_8_gram28_left

def box27136_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram28_left 0 0 4 7 (-44897307582731) false).map Grid.toRows)
def box27136_8_gram29_left : Option (Grid 12) := box27136_8_gram29_leftRows.map Grid.ofRows
theorem box27136_8_gram29_left_eq : splitChild? row27136Orientation.signs box27136_8_gram28_left 0 0 4 7 (-44897307582731) false = box27136_8_gram29_left := by decide +kernel

def box27136_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_8_gram28_left 0 0 4 7 (-44897307582731) true).map Grid.toRows)
def box27136_8_gram29_right : Option (Grid 12) := box27136_8_gram29_rightRows.map Grid.ofRows
theorem box27136_8_gram29_right_eq : splitChild? row27136Orientation.signs box27136_8_gram28_left 0 0 4 7 (-44897307582731) true = box27136_8_gram29_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
