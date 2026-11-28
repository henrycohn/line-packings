module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box27919_2_start : Option (Grid 12) := box27919_2_startRows.map Grid.ofRows
theorem box27919_2_start_eq : (some (angleStart row27919Pattern row27919Cuts (204526754952379, 204896190859312))) = box27919_2_start := by decide +kernel

def box27919_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_start.bind (run row27919Orientation.signs 3 0x92b5b1525021))).map Grid.toRows)
def box27919_2_gram0_run0 : Option (Grid 12) := box27919_2_gram0_run0Rows.map Grid.ofRows
theorem box27919_2_gram0_run0_eq : (box27919_2_start.bind (run row27919Orientation.signs 3 0x92b5b1525021)) = box27919_2_gram0_run0 := by decide +kernel

theorem box27919_2_gram0_run : box27919_2_start.bind (run row27919Orientation.signs 3 0x92b5b1525021) = box27919_2_gram0_run0 :=
  box27919_2_gram0_run0_eq

def box27919_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram0_run0 0 0 1 7 (-110324860391599) false).map Grid.toRows)
def box27919_2_gram0_left : Option (Grid 12) := box27919_2_gram0_leftRows.map Grid.ofRows
theorem box27919_2_gram0_left_eq : splitChild? row27919Orientation.signs box27919_2_gram0_run0 0 0 1 7 (-110324860391599) false = box27919_2_gram0_left := by decide +kernel

def box27919_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram0_run0 0 0 1 7 (-110324860391599) true).map Grid.toRows)
def box27919_2_gram0_right : Option (Grid 12) := box27919_2_gram0_rightRows.map Grid.ofRows
theorem box27919_2_gram0_right_eq : splitChild? row27919Orientation.signs box27919_2_gram0_run0 0 0 1 7 (-110324860391599) true = box27919_2_gram0_right := by decide +kernel

theorem box27919_2_gram26_run : box27919_2_gram0_right.bind (run row27919Orientation.signs 0 0x0) = box27919_2_gram0_right :=
  run_from_zero row27919Orientation.signs 0 box27919_2_gram0_right

def box27919_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram0_right 0 0 3 7 (110324860391599) false).map Grid.toRows)
def box27919_2_gram26_left : Option (Grid 12) := box27919_2_gram26_leftRows.map Grid.ofRows
theorem box27919_2_gram26_left_eq : splitChild? row27919Orientation.signs box27919_2_gram0_right 0 0 3 7 (110324860391599) false = box27919_2_gram26_left := by decide +kernel

def box27919_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram0_right 0 0 3 7 (110324860391599) true).map Grid.toRows)
def box27919_2_gram26_right : Option (Grid 12) := box27919_2_gram26_rightRows.map Grid.ofRows
theorem box27919_2_gram26_right_eq : splitChild? row27919Orientation.signs box27919_2_gram0_right 0 0 3 7 (110324860391599) true = box27919_2_gram26_right := by decide +kernel

theorem box27919_2_gram27_run : box27919_2_gram26_left.bind (run row27919Orientation.signs 0 0x0) = box27919_2_gram26_left :=
  run_from_zero row27919Orientation.signs 0 box27919_2_gram26_left

def box27919_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram26_left 0 0 1 7 (-63039195157743) false).map Grid.toRows)
def box27919_2_gram27_left : Option (Grid 12) := box27919_2_gram27_leftRows.map Grid.ofRows
theorem box27919_2_gram27_left_eq : splitChild? row27919Orientation.signs box27919_2_gram26_left 0 0 1 7 (-63039195157743) false = box27919_2_gram27_left := by decide +kernel

def box27919_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram26_left 0 0 1 7 (-63039195157743) true).map Grid.toRows)
def box27919_2_gram27_right : Option (Grid 12) := box27919_2_gram27_rightRows.map Grid.ofRows
theorem box27919_2_gram27_right_eq : splitChild? row27919Orientation.signs box27919_2_gram26_left 0 0 1 7 (-63039195157743) true = box27919_2_gram27_right := by decide +kernel

def box27919_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram27_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
def box27919_2_gram28_run0 : Option (Grid 12) := box27919_2_gram28_run0Rows.map Grid.ofRows
theorem box27919_2_gram28_run0_eq : (box27919_2_gram27_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_2_gram28_run0 := by decide +kernel

theorem box27919_2_gram28_run : box27919_2_gram27_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_2_gram28_run0 :=
  box27919_2_gram28_run0_eq

def box27919_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram28_run0 0 0 3 7 (63039195157742) false).map Grid.toRows)
def box27919_2_gram28_left : Option (Grid 12) := box27919_2_gram28_leftRows.map Grid.ofRows
theorem box27919_2_gram28_left_eq : splitChild? row27919Orientation.signs box27919_2_gram28_run0 0 0 3 7 (63039195157742) false = box27919_2_gram28_left := by decide +kernel

def box27919_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram28_run0 0 0 3 7 (63039195157742) true).map Grid.toRows)
def box27919_2_gram28_right : Option (Grid 12) := box27919_2_gram28_rightRows.map Grid.ofRows
theorem box27919_2_gram28_right_eq : splitChild? row27919Orientation.signs box27919_2_gram28_run0 0 0 3 7 (63039195157742) true = box27919_2_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
