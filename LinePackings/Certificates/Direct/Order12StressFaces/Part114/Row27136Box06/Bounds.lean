module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27136Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27136 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27136_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27136Pattern row27136Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box27136_6_start : Option (Grid 12) := box27136_6_startRows.map Grid.ofRows
theorem box27136_6_start_eq : (some (angleStart row27136Pattern row27136Cuts (206004498580110, 206373934487043))) = box27136_6_start := by decide +kernel

def box27136_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_start.bind (run row27136Orientation.signs 11 0x32109276769221303210927654a3ba53a04376929041))).map Grid.toRows)
def box27136_6_gram0_run0 : Option (Grid 12) := box27136_6_gram0_run0Rows.map Grid.ofRows
theorem box27136_6_gram0_run0_eq : (box27136_6_start.bind (run row27136Orientation.signs 11 0x32109276769221303210927654a3ba53a04376929041)) = box27136_6_gram0_run0 := by decide +kernel

theorem box27136_6_gram0_run : box27136_6_start.bind (run row27136Orientation.signs 11 0x32109276769221303210927654a3ba53a04376929041) = box27136_6_gram0_run0 :=
  box27136_6_gram0_run0_eq

def box27136_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram0_run0 0 0 4 7 (-112182478822456) false).map Grid.toRows)
def box27136_6_gram0_left : Option (Grid 12) := box27136_6_gram0_leftRows.map Grid.ofRows
theorem box27136_6_gram0_left_eq : splitChild? row27136Orientation.signs box27136_6_gram0_run0 0 0 4 7 (-112182478822456) false = box27136_6_gram0_left := by decide +kernel

def box27136_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram0_run0 0 0 4 7 (-112182478822456) true).map Grid.toRows)
def box27136_6_gram0_right : Option (Grid 12) := box27136_6_gram0_rightRows.map Grid.ofRows
theorem box27136_6_gram0_right_eq : splitChild? row27136Orientation.signs box27136_6_gram0_run0 0 0 4 7 (-112182478822456) true = box27136_6_gram0_right := by decide +kernel

def box27136_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974))).map Grid.toRows)
def box27136_6_gram2_run0 : Option (Grid 12) := box27136_6_gram2_run0Rows.map Grid.ofRows
theorem box27136_6_gram2_run0_eq : (box27136_6_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974)) = box27136_6_gram2_run0 := by decide +kernel

theorem box27136_6_gram2_run : box27136_6_gram0_right.bind (run row27136Orientation.signs 4 0xb051b198b9a3a974) = box27136_6_gram2_run0 :=
  box27136_6_gram2_run0_eq

def box27136_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram2_run0 0 0 3 7 (115447380884958) false).map Grid.toRows)
def box27136_6_gram2_left : Option (Grid 12) := box27136_6_gram2_leftRows.map Grid.ofRows
theorem box27136_6_gram2_left_eq : splitChild? row27136Orientation.signs box27136_6_gram2_run0 0 0 3 7 (115447380884958) false = box27136_6_gram2_left := by decide +kernel

def box27136_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram2_run0 0 0 3 7 (115447380884958) true).map Grid.toRows)
def box27136_6_gram2_right : Option (Grid 12) := box27136_6_gram2_rightRows.map Grid.ofRows
theorem box27136_6_gram2_right_eq : splitChild? row27136Orientation.signs box27136_6_gram2_run0 0 0 3 7 (115447380884958) true = box27136_6_gram2_right := by decide +kernel

def box27136_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27136_6_gram2_right.bind (run row27136Orientation.signs 1 0x7043))).map Grid.toRows)
def box27136_6_gram18_run0 : Option (Grid 12) := box27136_6_gram18_run0Rows.map Grid.ofRows
theorem box27136_6_gram18_run0_eq : (box27136_6_gram2_right.bind (run row27136Orientation.signs 1 0x7043)) = box27136_6_gram18_run0 := by decide +kernel

theorem box27136_6_gram18_run : box27136_6_gram2_right.bind (run row27136Orientation.signs 1 0x7043) = box27136_6_gram18_run0 :=
  box27136_6_gram18_run0_eq

def box27136_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram18_run0 0 0 4 7 (-66123293454217) false).map Grid.toRows)
def box27136_6_gram18_left : Option (Grid 12) := box27136_6_gram18_leftRows.map Grid.ofRows
theorem box27136_6_gram18_left_eq : splitChild? row27136Orientation.signs box27136_6_gram18_run0 0 0 4 7 (-66123293454217) false = box27136_6_gram18_left := by decide +kernel

def box27136_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram18_run0 0 0 4 7 (-66123293454217) true).map Grid.toRows)
def box27136_6_gram18_right : Option (Grid 12) := box27136_6_gram18_rightRows.map Grid.ofRows
theorem box27136_6_gram18_right_eq : splitChild? row27136Orientation.signs box27136_6_gram18_run0 0 0 4 7 (-66123293454217) true = box27136_6_gram18_right := by decide +kernel

theorem box27136_6_gram28_run : box27136_6_gram18_right.bind (run row27136Orientation.signs 0 0x0) = box27136_6_gram18_right :=
  run_from_zero row27136Orientation.signs 0 box27136_6_gram18_right

def box27136_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram18_right 0 0 3 7 (160910657686000) false).map Grid.toRows)
def box27136_6_gram28_left : Option (Grid 12) := box27136_6_gram28_leftRows.map Grid.ofRows
theorem box27136_6_gram28_left_eq : splitChild? row27136Orientation.signs box27136_6_gram18_right 0 0 3 7 (160910657686000) false = box27136_6_gram28_left := by decide +kernel

def box27136_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram18_right 0 0 3 7 (160910657686000) true).map Grid.toRows)
def box27136_6_gram28_right : Option (Grid 12) := box27136_6_gram28_rightRows.map Grid.ofRows
theorem box27136_6_gram28_right_eq : splitChild? row27136Orientation.signs box27136_6_gram18_right 0 0 3 7 (160910657686000) true = box27136_6_gram28_right := by decide +kernel

theorem box27136_6_gram29_run : box27136_6_gram28_left.bind (run row27136Orientation.signs 0 0x0) = box27136_6_gram28_left :=
  run_from_zero row27136Orientation.signs 0 box27136_6_gram28_left

def box27136_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram28_left 0 0 4 7 (-43093700770098) false).map Grid.toRows)
def box27136_6_gram29_left : Option (Grid 12) := box27136_6_gram29_leftRows.map Grid.ofRows
theorem box27136_6_gram29_left_eq : splitChild? row27136Orientation.signs box27136_6_gram28_left 0 0 4 7 (-43093700770098) false = box27136_6_gram29_left := by decide +kernel

def box27136_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27136Orientation.signs box27136_6_gram28_left 0 0 4 7 (-43093700770098) true).map Grid.toRows)
def box27136_6_gram29_right : Option (Grid 12) := box27136_6_gram29_rightRows.map Grid.ofRows
theorem box27136_6_gram29_right_eq : splitChild? row27136Orientation.signs box27136_6_gram28_left 0 0 4 7 (-43093700770098) true = box27136_6_gram29_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
