module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27688_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27688_12_start : Option (Grid 12) := box27688_12_startRows.map Grid.ofRows
theorem box27688_12_start_eq : (some (angleStart row27688Pattern row27688Cuts (208221114021707, 208590549928640))) = box27688_12_start := by decide +kernel

def box27688_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_start.bind (run row27688Orientation.signs 10 0x3210b27697b476b24351213073a8a4b7b2765481))).map Grid.toRows)
def box27688_12_gram0_run0 : Option (Grid 12) := box27688_12_gram0_run0Rows.map Grid.ofRows
theorem box27688_12_gram0_run0_eq : (box27688_12_start.bind (run row27688Orientation.signs 10 0x3210b27697b476b24351213073a8a4b7b2765481)) = box27688_12_gram0_run0 := by decide +kernel

theorem box27688_12_gram0_run : box27688_12_start.bind (run row27688Orientation.signs 10 0x3210b27697b476b24351213073a8a4b7b2765481) = box27688_12_gram0_run0 :=
  box27688_12_gram0_run0_eq

def box27688_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram0_run0 0 0 1 7 (-115134239152676) false).map Grid.toRows)
def box27688_12_gram0_left : Option (Grid 12) := box27688_12_gram0_leftRows.map Grid.ofRows
theorem box27688_12_gram0_left_eq : splitChild? row27688Orientation.signs box27688_12_gram0_run0 0 0 1 7 (-115134239152676) false = box27688_12_gram0_left := by decide +kernel

def box27688_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram0_run0 0 0 1 7 (-115134239152676) true).map Grid.toRows)
def box27688_12_gram0_right : Option (Grid 12) := box27688_12_gram0_rightRows.map Grid.ofRows
theorem box27688_12_gram0_right_eq : splitChild? row27688Orientation.signs box27688_12_gram0_run0 0 0 1 7 (-115134239152676) true = box27688_12_gram0_right := by decide +kernel

def box27688_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_12_gram0_right.bind (run row27688Orientation.signs 1 0x7541))).map Grid.toRows)
def box27688_12_gram14_run0 : Option (Grid 12) := box27688_12_gram14_run0Rows.map Grid.ofRows
theorem box27688_12_gram14_run0_eq : (box27688_12_gram0_right.bind (run row27688Orientation.signs 1 0x7541)) = box27688_12_gram14_run0 := by decide +kernel

theorem box27688_12_gram14_run : box27688_12_gram0_right.bind (run row27688Orientation.signs 1 0x7541) = box27688_12_gram14_run0 :=
  box27688_12_gram14_run0_eq

def box27688_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram14_run0 0 0 3 7 (102312193020560) false).map Grid.toRows)
def box27688_12_gram14_left : Option (Grid 12) := box27688_12_gram14_leftRows.map Grid.ofRows
theorem box27688_12_gram14_left_eq : splitChild? row27688Orientation.signs box27688_12_gram14_run0 0 0 3 7 (102312193020560) false = box27688_12_gram14_left := by decide +kernel

def box27688_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram14_run0 0 0 3 7 (102312193020560) true).map Grid.toRows)
def box27688_12_gram14_right : Option (Grid 12) := box27688_12_gram14_rightRows.map Grid.ofRows
theorem box27688_12_gram14_right_eq : splitChild? row27688Orientation.signs box27688_12_gram14_run0 0 0 3 7 (102312193020560) true = box27688_12_gram14_right := by decide +kernel

theorem box27688_12_gram15_run : box27688_12_gram14_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram14_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram14_left

def box27688_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram14_left 0 0 1 7 (-70861200318567) false).map Grid.toRows)
def box27688_12_gram15_left : Option (Grid 12) := box27688_12_gram15_leftRows.map Grid.ofRows
theorem box27688_12_gram15_left_eq : splitChild? row27688Orientation.signs box27688_12_gram14_left 0 0 1 7 (-70861200318567) false = box27688_12_gram15_left := by decide +kernel

def box27688_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram14_left 0 0 1 7 (-70861200318567) true).map Grid.toRows)
def box27688_12_gram15_right : Option (Grid 12) := box27688_12_gram15_rightRows.map Grid.ofRows
theorem box27688_12_gram15_right_eq : splitChild? row27688Orientation.signs box27688_12_gram14_left 0 0 1 7 (-70861200318567) true = box27688_12_gram15_right := by decide +kernel

theorem box27688_12_gram16_run : box27688_12_gram15_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram15_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram15_left

def box27688_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram15_left 0 0 3 7 (64450177252509) false).map Grid.toRows)
def box27688_12_gram16_left : Option (Grid 12) := box27688_12_gram16_leftRows.map Grid.ofRows
theorem box27688_12_gram16_left_eq : splitChild? row27688Orientation.signs box27688_12_gram15_left 0 0 3 7 (64450177252509) false = box27688_12_gram16_left := by decide +kernel

def box27688_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram15_left 0 0 3 7 (64450177252509) true).map Grid.toRows)
def box27688_12_gram16_right : Option (Grid 12) := box27688_12_gram16_rightRows.map Grid.ofRows
theorem box27688_12_gram16_right_eq : splitChild? row27688Orientation.signs box27688_12_gram15_left 0 0 3 7 (64450177252509) true = box27688_12_gram16_right := by decide +kernel

theorem box27688_12_gram17_run : box27688_12_gram16_left.bind (run row27688Orientation.signs 0 0x0) = box27688_12_gram16_left :=
  run_from_zero row27688Orientation.signs 0 box27688_12_gram16_left

def box27688_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram16_left 0 0 1 7 (-92997719735622) false).map Grid.toRows)
def box27688_12_gram17_left : Option (Grid 12) := box27688_12_gram17_leftRows.map Grid.ofRows
theorem box27688_12_gram17_left_eq : splitChild? row27688Orientation.signs box27688_12_gram16_left 0 0 1 7 (-92997719735622) false = box27688_12_gram17_left := by decide +kernel

def box27688_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_12_gram16_left 0 0 1 7 (-92997719735622) true).map Grid.toRows)
def box27688_12_gram17_right : Option (Grid 12) := box27688_12_gram17_rightRows.map Grid.ofRows
theorem box27688_12_gram17_right_eq : splitChild? row27688Orientation.signs box27688_12_gram16_left 0 0 1 7 (-92997719735622) true = box27688_12_gram17_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
