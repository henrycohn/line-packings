module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21997_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box21997_10_start : Option (Grid 12) := box21997_10_startRows.map Grid.ofRows
theorem box21997_10_start_eq : (some (angleStart row21997Pattern row21997Cuts (208959985835573, 209329421742506))) = box21997_10_start := by decide +kernel

def box21997_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_start.bind (run row21997Orientation.signs 22 0x2153b13221303210b2532153213071203210215321303210b2959283215321303210218595b385b3b0939583))).map Grid.toRows)
def box21997_10_gram0_run0 : Option (Grid 12) := box21997_10_gram0_run0Rows.map Grid.ofRows
theorem box21997_10_gram0_run0_eq : (box21997_10_start.bind (run row21997Orientation.signs 22 0x2153b13221303210b2532153213071203210215321303210b2959283215321303210218595b385b3b0939583)) = box21997_10_gram0_run0 := by decide +kernel

theorem box21997_10_gram0_run : box21997_10_start.bind (run row21997Orientation.signs 22 0x2153b13221303210b2532153213071203210215321303210b2959283215321303210218595b385b3b0939583) = box21997_10_gram0_run0 :=
  box21997_10_gram0_run0_eq

def box21997_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram0_run0 0 0 1 11 (107045242469692) false).map Grid.toRows)
def box21997_10_gram0_left : Option (Grid 12) := box21997_10_gram0_leftRows.map Grid.ofRows
theorem box21997_10_gram0_left_eq : splitChild? row21997Orientation.signs box21997_10_gram0_run0 0 0 1 11 (107045242469692) false = box21997_10_gram0_left := by decide +kernel

def box21997_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram0_run0 0 0 1 11 (107045242469692) true).map Grid.toRows)
def box21997_10_gram0_right : Option (Grid 12) := box21997_10_gram0_rightRows.map Grid.ofRows
theorem box21997_10_gram0_right_eq : splitChild? row21997Orientation.signs box21997_10_gram0_run0 0 0 1 11 (107045242469692) true = box21997_10_gram0_right := by decide +kernel

def box21997_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram0_right.bind (run row21997Orientation.signs 2 0x809191b5))).map Grid.toRows)
def box21997_10_gram2_run0 : Option (Grid 12) := box21997_10_gram2_run0Rows.map Grid.ofRows
theorem box21997_10_gram2_run0_eq : (box21997_10_gram0_right.bind (run row21997Orientation.signs 2 0x809191b5)) = box21997_10_gram2_run0 := by decide +kernel

theorem box21997_10_gram2_run : box21997_10_gram0_right.bind (run row21997Orientation.signs 2 0x809191b5) = box21997_10_gram2_run0 :=
  box21997_10_gram2_run0_eq

def box21997_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram2_run0 0 0 1 11 (133198999915575) false).map Grid.toRows)
def box21997_10_gram2_left : Option (Grid 12) := box21997_10_gram2_leftRows.map Grid.ofRows
theorem box21997_10_gram2_left_eq : splitChild? row21997Orientation.signs box21997_10_gram2_run0 0 0 1 11 (133198999915575) false = box21997_10_gram2_left := by decide +kernel

def box21997_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram2_run0 0 0 1 11 (133198999915575) true).map Grid.toRows)
def box21997_10_gram2_right : Option (Grid 12) := box21997_10_gram2_rightRows.map Grid.ofRows
theorem box21997_10_gram2_right_eq : splitChild? row21997Orientation.signs box21997_10_gram2_run0 0 0 1 11 (133198999915575) true = box21997_10_gram2_right := by decide +kernel

def box21997_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram2_left.bind (run row21997Orientation.signs 5 0x21b5b2532130321021b5))).map Grid.toRows)
def box21997_10_gram3_run0 : Option (Grid 12) := box21997_10_gram3_run0Rows.map Grid.ofRows
theorem box21997_10_gram3_run0_eq : (box21997_10_gram2_left.bind (run row21997Orientation.signs 5 0x21b5b2532130321021b5)) = box21997_10_gram3_run0 := by decide +kernel

theorem box21997_10_gram3_run : box21997_10_gram2_left.bind (run row21997Orientation.signs 5 0x21b5b2532130321021b5) = box21997_10_gram3_run0 :=
  box21997_10_gram3_run0_eq

def box21997_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram3_run0 0 0 1 11 (120122121192633) false).map Grid.toRows)
def box21997_10_gram3_left : Option (Grid 12) := box21997_10_gram3_leftRows.map Grid.ofRows
theorem box21997_10_gram3_left_eq : splitChild? row21997Orientation.signs box21997_10_gram3_run0 0 0 1 11 (120122121192633) false = box21997_10_gram3_left := by decide +kernel

def box21997_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram3_run0 0 0 1 11 (120122121192633) true).map Grid.toRows)
def box21997_10_gram3_right : Option (Grid 12) := box21997_10_gram3_rightRows.map Grid.ofRows
theorem box21997_10_gram3_right_eq : splitChild? row21997Orientation.signs box21997_10_gram3_run0 0 0 1 11 (120122121192633) true = box21997_10_gram3_right := by decide +kernel

def box21997_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram3_right.bind (run row21997Orientation.signs 1 0x5021))).map Grid.toRows)
def box21997_10_gram5_run0 : Option (Grid 12) := box21997_10_gram5_run0Rows.map Grid.ofRows
theorem box21997_10_gram5_run0_eq : (box21997_10_gram3_right.bind (run row21997Orientation.signs 1 0x5021)) = box21997_10_gram5_run0 := by decide +kernel

theorem box21997_10_gram5_run : box21997_10_gram3_right.bind (run row21997Orientation.signs 1 0x5021) = box21997_10_gram5_run0 :=
  box21997_10_gram5_run0_eq

def box21997_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram5_run0 0 0 1 11 (126660560554104) false).map Grid.toRows)
def box21997_10_gram5_left : Option (Grid 12) := box21997_10_gram5_leftRows.map Grid.ofRows
theorem box21997_10_gram5_left_eq : splitChild? row21997Orientation.signs box21997_10_gram5_run0 0 0 1 11 (126660560554104) false = box21997_10_gram5_left := by decide +kernel

def box21997_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram5_run0 0 0 1 11 (126660560554104) true).map Grid.toRows)
def box21997_10_gram5_right : Option (Grid 12) := box21997_10_gram5_rightRows.map Grid.ofRows
theorem box21997_10_gram5_right_eq : splitChild? row21997Orientation.signs box21997_10_gram5_run0 0 0 1 11 (126660560554104) true = box21997_10_gram5_right := by decide +kernel

def box21997_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_10_gram5_left.bind (run row21997Orientation.signs 17 0x71902130321021b59083b253709121308410321021b5718580b3b25353b1b051b031))).map Grid.toRows)
def box21997_10_gram6_run0 : Option (Grid 12) := box21997_10_gram6_run0Rows.map Grid.ofRows
theorem box21997_10_gram6_run0_eq : (box21997_10_gram5_left.bind (run row21997Orientation.signs 17 0x71902130321021b59083b253709121308410321021b5718580b3b25353b1b051b031)) = box21997_10_gram6_run0 := by decide +kernel

theorem box21997_10_gram6_run : box21997_10_gram5_left.bind (run row21997Orientation.signs 17 0x71902130321021b59083b253709121308410321021b5718580b3b25353b1b051b031) = box21997_10_gram6_run0 :=
  box21997_10_gram6_run0_eq

def box21997_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram6_run0 0 0 1 11 (123391340873368) false).map Grid.toRows)
def box21997_10_gram6_left : Option (Grid 12) := box21997_10_gram6_leftRows.map Grid.ofRows
theorem box21997_10_gram6_left_eq : splitChild? row21997Orientation.signs box21997_10_gram6_run0 0 0 1 11 (123391340873368) false = box21997_10_gram6_left := by decide +kernel

def box21997_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_10_gram6_run0 0 0 1 11 (123391340873368) true).map Grid.toRows)
def box21997_10_gram6_right : Option (Grid 12) := box21997_10_gram6_rightRows.map Grid.ofRows
theorem box21997_10_gram6_right_eq : splitChild? row21997Orientation.signs box21997_10_gram6_run0 0 0 1 11 (123391340873368) true = box21997_10_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
