module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box30493_2_start : Option (Grid 12) := box30493_2_startRows.map Grid.ofRows
theorem box30493_2_start_eq : (some (angleStart row30493Pattern row30493Cuts (204526754952379, 204896190859312))) = box30493_2_start := by decide +kernel

def box30493_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_2_gram0_run0 : Option (Grid 12) := box30493_2_gram0_run0Rows.map Grid.ofRows
theorem box30493_2_gram0_run0_eq : (box30493_2_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_2_gram0_run0 := by decide +kernel

theorem box30493_2_gram0_run : box30493_2_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_2_gram0_run0 :=
  box30493_2_gram0_run0_eq

def box30493_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram0_run0 0 0 2 3 (110324860391599) false).map Grid.toRows)
def box30493_2_gram0_left : Option (Grid 12) := box30493_2_gram0_leftRows.map Grid.ofRows
theorem box30493_2_gram0_left_eq : splitChild? row30493Orientation.signs box30493_2_gram0_run0 0 0 2 3 (110324860391599) false = box30493_2_gram0_left := by decide +kernel

def box30493_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram0_run0 0 0 2 3 (110324860391599) true).map Grid.toRows)
def box30493_2_gram0_right : Option (Grid 12) := box30493_2_gram0_rightRows.map Grid.ofRows
theorem box30493_2_gram0_right_eq : splitChild? row30493Orientation.signs box30493_2_gram0_run0 0 0 2 3 (110324860391599) true = box30493_2_gram0_right := by decide +kernel

theorem box30493_2_gram1_run : box30493_2_gram0_left.bind (run row30493Orientation.signs 0 0x0) = box30493_2_gram0_left :=
  run_from_zero row30493Orientation.signs 0 box30493_2_gram0_left

def box30493_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram0_left 0 0 3 5 (-110324860391599) false).map Grid.toRows)
def box30493_2_gram1_left : Option (Grid 12) := box30493_2_gram1_leftRows.map Grid.ofRows
theorem box30493_2_gram1_left_eq : splitChild? row30493Orientation.signs box30493_2_gram0_left 0 0 3 5 (-110324860391599) false = box30493_2_gram1_left := by decide +kernel

def box30493_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram0_left 0 0 3 5 (-110324860391599) true).map Grid.toRows)
def box30493_2_gram1_right : Option (Grid 12) := box30493_2_gram1_rightRows.map Grid.ofRows
theorem box30493_2_gram1_right_eq : splitChild? row30493Orientation.signs box30493_2_gram0_left 0 0 3 5 (-110324860391599) true = box30493_2_gram1_right := by decide +kernel

theorem box30493_2_gram33_run : box30493_2_gram1_right.bind (run row30493Orientation.signs 0 0x0) = box30493_2_gram1_right :=
  run_from_zero row30493Orientation.signs 0 box30493_2_gram1_right

def box30493_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram1_right 0 0 2 3 (63039195157742) false).map Grid.toRows)
def box30493_2_gram33_left : Option (Grid 12) := box30493_2_gram33_leftRows.map Grid.ofRows
theorem box30493_2_gram33_left_eq : splitChild? row30493Orientation.signs box30493_2_gram1_right 0 0 2 3 (63039195157742) false = box30493_2_gram33_left := by decide +kernel

def box30493_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram1_right 0 0 2 3 (63039195157742) true).map Grid.toRows)
def box30493_2_gram33_right : Option (Grid 12) := box30493_2_gram33_rightRows.map Grid.ofRows
theorem box30493_2_gram33_right_eq : splitChild? row30493Orientation.signs box30493_2_gram1_right 0 0 2 3 (63039195157742) true = box30493_2_gram33_right := by decide +kernel

def box30493_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram33_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_2_gram41_run0 : Option (Grid 12) := box30493_2_gram41_run0Rows.map Grid.ofRows
theorem box30493_2_gram41_run0_eq : (box30493_2_gram33_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_2_gram41_run0 := by decide +kernel

theorem box30493_2_gram41_run : box30493_2_gram33_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_2_gram41_run0 :=
  box30493_2_gram41_run0_eq

def box30493_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram41_run0 0 0 3 5 (-63039195157743) false).map Grid.toRows)
def box30493_2_gram41_left : Option (Grid 12) := box30493_2_gram41_leftRows.map Grid.ofRows
theorem box30493_2_gram41_left_eq : splitChild? row30493Orientation.signs box30493_2_gram41_run0 0 0 3 5 (-63039195157743) false = box30493_2_gram41_left := by decide +kernel

def box30493_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram41_run0 0 0 3 5 (-63039195157743) true).map Grid.toRows)
def box30493_2_gram41_right : Option (Grid 12) := box30493_2_gram41_rightRows.map Grid.ofRows
theorem box30493_2_gram41_right_eq : splitChild? row30493Orientation.signs box30493_2_gram41_run0 0 0 3 5 (-63039195157743) true = box30493_2_gram41_right := by decide +kernel

def box30493_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram41_left.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
def box30493_2_gram42_run0 : Option (Grid 12) := box30493_2_gram42_run0Rows.map Grid.ofRows
theorem box30493_2_gram42_run0_eq : (box30493_2_gram41_left.bind (run row30493Orientation.signs 1 0x2153)) = box30493_2_gram42_run0 := by decide +kernel

theorem box30493_2_gram42_run : box30493_2_gram41_left.bind (run row30493Orientation.signs 1 0x2153) = box30493_2_gram42_run0 :=
  box30493_2_gram42_run0_eq

def box30493_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram42_run0 0 0 2 3 (86682027774670) false).map Grid.toRows)
def box30493_2_gram42_left : Option (Grid 12) := box30493_2_gram42_leftRows.map Grid.ofRows
theorem box30493_2_gram42_left_eq : splitChild? row30493Orientation.signs box30493_2_gram42_run0 0 0 2 3 (86682027774670) false = box30493_2_gram42_left := by decide +kernel

def box30493_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram42_run0 0 0 2 3 (86682027774670) true).map Grid.toRows)
def box30493_2_gram42_right : Option (Grid 12) := box30493_2_gram42_rightRows.map Grid.ofRows
theorem box30493_2_gram42_right_eq : splitChild? row30493Orientation.signs box30493_2_gram42_run0 0 0 2 3 (86682027774670) true = box30493_2_gram42_right := by decide +kernel

def box30493_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_2_gram41_right.bind (run row30493Orientation.signs 3 0x63b5b3755073))).map Grid.toRows)
def box30493_2_gram85_run0 : Option (Grid 12) := box30493_2_gram85_run0Rows.map Grid.ofRows
theorem box30493_2_gram85_run0_eq : (box30493_2_gram41_right.bind (run row30493Orientation.signs 3 0x63b5b3755073)) = box30493_2_gram85_run0 := by decide +kernel

theorem box30493_2_gram85_run : box30493_2_gram41_right.bind (run row30493Orientation.signs 3 0x63b5b3755073) = box30493_2_gram85_run0 :=
  box30493_2_gram85_run0_eq

def box30493_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram85_run0 0 0 2 3 (86682027774670) false).map Grid.toRows)
def box30493_2_gram85_left : Option (Grid 12) := box30493_2_gram85_leftRows.map Grid.ofRows
theorem box30493_2_gram85_left_eq : splitChild? row30493Orientation.signs box30493_2_gram85_run0 0 0 2 3 (86682027774670) false = box30493_2_gram85_left := by decide +kernel

def box30493_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_2_gram85_run0 0 0 2 3 (86682027774670) true).map Grid.toRows)
def box30493_2_gram85_right : Option (Grid 12) := box30493_2_gram85_rightRows.map Grid.ofRows
theorem box30493_2_gram85_right_eq : splitChild? row30493Orientation.signs box30493_2_gram85_run0 0 0 2 3 (86682027774670) true = box30493_2_gram85_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
