module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27688_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27688_13_start : Option (Grid 12) := box27688_13_startRows.map Grid.ofRows
theorem box27688_13_start_eq : (some (angleStart row27688Pattern row27688Cuts (208590549928640, 208959985835573))) = box27688_13_start := by decide +kernel

def box27688_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_start.bind (run row27688Orientation.signs 11 0x321097b476b243512130321073a8a4b792b7b2765481))).map Grid.toRows)
def box27688_13_gram0_run0 : Option (Grid 12) := box27688_13_gram0_run0Rows.map Grid.ofRows
theorem box27688_13_gram0_run0_eq : (box27688_13_start.bind (run row27688Orientation.signs 11 0x321097b476b243512130321073a8a4b792b7b2765481)) = box27688_13_gram0_run0 := by decide +kernel

theorem box27688_13_gram0_run : box27688_13_start.bind (run row27688Orientation.signs 11 0x321097b476b243512130321073a8a4b792b7b2765481) = box27688_13_gram0_run0 :=
  box27688_13_gram0_run0_eq

def box27688_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram0_run0 0 0 1 7 (-115210183657350) false).map Grid.toRows)
def box27688_13_gram0_left : Option (Grid 12) := box27688_13_gram0_leftRows.map Grid.ofRows
theorem box27688_13_gram0_left_eq : splitChild? row27688Orientation.signs box27688_13_gram0_run0 0 0 1 7 (-115210183657350) false = box27688_13_gram0_left := by decide +kernel

def box27688_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram0_run0 0 0 1 7 (-115210183657350) true).map Grid.toRows)
def box27688_13_gram0_right : Option (Grid 12) := box27688_13_gram0_rightRows.map Grid.ofRows
theorem box27688_13_gram0_right_eq : splitChild? row27688Orientation.signs box27688_13_gram0_run0 0 0 1 7 (-115210183657350) true = box27688_13_gram0_right := by decide +kernel

theorem box27688_13_gram14_run : box27688_13_gram0_right.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram0_right :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram0_right

def box27688_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram0_right 0 0 3 7 (103107571433114) false).map Grid.toRows)
def box27688_13_gram14_left : Option (Grid 12) := box27688_13_gram14_leftRows.map Grid.ofRows
theorem box27688_13_gram14_left_eq : splitChild? row27688Orientation.signs box27688_13_gram0_right 0 0 3 7 (103107571433114) false = box27688_13_gram14_left := by decide +kernel

def box27688_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram0_right 0 0 3 7 (103107571433114) true).map Grid.toRows)
def box27688_13_gram14_right : Option (Grid 12) := box27688_13_gram14_rightRows.map Grid.ofRows
theorem box27688_13_gram14_right_eq : splitChild? row27688Orientation.signs box27688_13_gram0_right 0 0 3 7 (103107571433114) true = box27688_13_gram14_right := by decide +kernel

theorem box27688_13_gram15_run : box27688_13_gram14_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram14_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram14_left

def box27688_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram14_left 0 0 1 7 (-71446237879839) false).map Grid.toRows)
def box27688_13_gram15_left : Option (Grid 12) := box27688_13_gram15_leftRows.map Grid.ofRows
theorem box27688_13_gram15_left_eq : splitChild? row27688Orientation.signs box27688_13_gram14_left 0 0 1 7 (-71446237879839) false = box27688_13_gram15_left := by decide +kernel

def box27688_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram14_left 0 0 1 7 (-71446237879839) true).map Grid.toRows)
def box27688_13_gram15_right : Option (Grid 12) := box27688_13_gram15_rightRows.map Grid.ofRows
theorem box27688_13_gram15_right_eq : splitChild? row27688Orientation.signs box27688_13_gram14_left 0 0 1 7 (-71446237879839) true = box27688_13_gram15_right := by decide +kernel

theorem box27688_13_gram16_run : box27688_13_gram15_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram15_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram15_left

def box27688_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram15_left 0 0 3 7 (65394931767721) false).map Grid.toRows)
def box27688_13_gram16_left : Option (Grid 12) := box27688_13_gram16_leftRows.map Grid.ofRows
theorem box27688_13_gram16_left_eq : splitChild? row27688Orientation.signs box27688_13_gram15_left 0 0 3 7 (65394931767721) false = box27688_13_gram16_left := by decide +kernel

def box27688_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram15_left 0 0 3 7 (65394931767721) true).map Grid.toRows)
def box27688_13_gram16_right : Option (Grid 12) := box27688_13_gram16_rightRows.map Grid.ofRows
theorem box27688_13_gram16_right_eq : splitChild? row27688Orientation.signs box27688_13_gram15_left 0 0 3 7 (65394931767721) true = box27688_13_gram16_right := by decide +kernel

theorem box27688_13_gram17_run : box27688_13_gram16_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram16_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram16_left

def box27688_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram16_left 0 0 1 7 (-93328210768595) false).map Grid.toRows)
def box27688_13_gram17_left : Option (Grid 12) := box27688_13_gram17_leftRows.map Grid.ofRows
theorem box27688_13_gram17_left_eq : splitChild? row27688Orientation.signs box27688_13_gram16_left 0 0 1 7 (-93328210768595) false = box27688_13_gram17_left := by decide +kernel

def box27688_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram16_left 0 0 1 7 (-93328210768595) true).map Grid.toRows)
def box27688_13_gram17_right : Option (Grid 12) := box27688_13_gram17_rightRows.map Grid.ofRows
theorem box27688_13_gram17_right_eq : splitChild? row27688Orientation.signs box27688_13_gram16_left 0 0 1 7 (-93328210768595) true = box27688_13_gram17_right := by decide +kernel

theorem box27688_13_gram37_run : box27688_13_gram17_right.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram17_right :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram17_right

def box27688_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram17_right 0 0 3 7 (46538611935024) false).map Grid.toRows)
def box27688_13_gram37_left : Option (Grid 12) := box27688_13_gram37_leftRows.map Grid.ofRows
theorem box27688_13_gram37_left_eq : splitChild? row27688Orientation.signs box27688_13_gram17_right 0 0 3 7 (46538611935024) false = box27688_13_gram37_left := by decide +kernel

def box27688_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram17_right 0 0 3 7 (46538611935024) true).map Grid.toRows)
def box27688_13_gram37_right : Option (Grid 12) := box27688_13_gram37_rightRows.map Grid.ofRows
theorem box27688_13_gram37_right_eq : splitChild? row27688Orientation.signs box27688_13_gram17_right 0 0 3 7 (46538611935024) true = box27688_13_gram37_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
