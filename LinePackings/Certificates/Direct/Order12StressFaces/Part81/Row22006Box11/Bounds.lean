module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22006_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box22006_11_start : Option (Grid 12) := box22006_11_startRows.map Grid.ofRows
theorem box22006_11_start_eq : (some (angleStart row22006Pattern row22006Cuts (208590549928640, 208959985835573))) = box22006_11_start := by decide +kernel

def box22006_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_start.bind (run row22006Orientation.signs 14 0x21303210805150212130321021303210a397b1867385718561852185))).map Grid.toRows)
def box22006_11_gram0_run0 : Option (Grid 12) := box22006_11_gram0_run0Rows.map Grid.ofRows
theorem box22006_11_gram0_run0_eq : (box22006_11_start.bind (run row22006Orientation.signs 14 0x21303210805150212130321021303210a397b1867385718561852185)) = box22006_11_gram0_run0 := by decide +kernel

theorem box22006_11_gram0_run : box22006_11_start.bind (run row22006Orientation.signs 14 0x21303210805150212130321021303210a397b1867385718561852185) = box22006_11_gram0_run0 :=
  box22006_11_gram0_run0_eq

def box22006_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram0_run0 0 0 7 11 (-115222726326348) false).map Grid.toRows)
def box22006_11_gram0_left : Option (Grid 12) := box22006_11_gram0_leftRows.map Grid.ofRows
theorem box22006_11_gram0_left_eq : splitChild? row22006Orientation.signs box22006_11_gram0_run0 0 0 7 11 (-115222726326348) false = box22006_11_gram0_left := by decide +kernel

def box22006_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram0_run0 0 0 7 11 (-115222726326348) true).map Grid.toRows)
def box22006_11_gram0_right : Option (Grid 12) := box22006_11_gram0_rightRows.map Grid.ofRows
theorem box22006_11_gram0_right_eq : splitChild? row22006Orientation.signs box22006_11_gram0_run0 0 0 7 11 (-115222726326348) true = box22006_11_gram0_right := by decide +kernel

def box22006_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram0_right.bind (run row22006Orientation.signs 15 0x2130712032108253215321303210215321303210215321303210a8b72153))).map Grid.toRows)
def box22006_11_gram2_run0 : Option (Grid 12) := box22006_11_gram2_run0Rows.map Grid.ofRows
theorem box22006_11_gram2_run0_eq : (box22006_11_gram0_right.bind (run row22006Orientation.signs 15 0x2130712032108253215321303210215321303210215321303210a8b72153)) = box22006_11_gram2_run0 := by decide +kernel

theorem box22006_11_gram2_run : box22006_11_gram0_right.bind (run row22006Orientation.signs 15 0x2130712032108253215321303210215321303210215321303210a8b72153) = box22006_11_gram2_run0 :=
  box22006_11_gram2_run0_eq

def box22006_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram2_run0 0 0 6 11 (96455493595634) false).map Grid.toRows)
def box22006_11_gram2_left : Option (Grid 12) := box22006_11_gram2_leftRows.map Grid.ofRows
theorem box22006_11_gram2_left_eq : splitChild? row22006Orientation.signs box22006_11_gram2_run0 0 0 6 11 (96455493595634) false = box22006_11_gram2_left := by decide +kernel

def box22006_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram2_run0 0 0 6 11 (96455493595634) true).map Grid.toRows)
def box22006_11_gram2_right : Option (Grid 12) := box22006_11_gram2_rightRows.map Grid.ofRows
theorem box22006_11_gram2_right_eq : splitChild? row22006Orientation.signs box22006_11_gram2_run0 0 0 6 11 (96455493595634) true = box22006_11_gram2_right := by decide +kernel

theorem box22006_11_gram3_run : box22006_11_gram2_left.bind (run row22006Orientation.signs 0 0x0) = box22006_11_gram2_left :=
  run_from_zero row22006Orientation.signs 0 box22006_11_gram2_left

def box22006_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram2_left 0 0 7 11 (-71452509214338) false).map Grid.toRows)
def box22006_11_gram3_left : Option (Grid 12) := box22006_11_gram3_leftRows.map Grid.ofRows
theorem box22006_11_gram3_left_eq : splitChild? row22006Orientation.signs box22006_11_gram2_left 0 0 7 11 (-71452509214338) false = box22006_11_gram3_left := by decide +kernel

def box22006_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram2_left 0 0 7 11 (-71452509214338) true).map Grid.toRows)
def box22006_11_gram3_right : Option (Grid 12) := box22006_11_gram3_rightRows.map Grid.ofRows
theorem box22006_11_gram3_right_eq : splitChild? row22006Orientation.signs box22006_11_gram2_left 0 0 7 11 (-71452509214338) true = box22006_11_gram3_right := by decide +kernel

def box22006_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram3_left.bind (run row22006Orientation.signs 1 0xb397))).map Grid.toRows)
def box22006_11_gram4_run0 : Option (Grid 12) := box22006_11_gram4_run0Rows.map Grid.ofRows
theorem box22006_11_gram4_run0_eq : (box22006_11_gram3_left.bind (run row22006Orientation.signs 1 0xb397)) = box22006_11_gram4_run0 := by decide +kernel

theorem box22006_11_gram4_run : box22006_11_gram3_left.bind (run row22006Orientation.signs 1 0xb397) = box22006_11_gram4_run0 :=
  box22006_11_gram4_run0_eq

def box22006_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram4_run0 0 0 6 11 (62068892848981) false).map Grid.toRows)
def box22006_11_gram4_left : Option (Grid 12) := box22006_11_gram4_leftRows.map Grid.ofRows
theorem box22006_11_gram4_left_eq : splitChild? row22006Orientation.signs box22006_11_gram4_run0 0 0 6 11 (62068892848981) false = box22006_11_gram4_left := by decide +kernel

def box22006_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_11_gram4_run0 0 0 6 11 (62068892848981) true).map Grid.toRows)
def box22006_11_gram4_right : Option (Grid 12) := box22006_11_gram4_rightRows.map Grid.ofRows
theorem box22006_11_gram4_right_eq : splitChild? row22006Orientation.signs box22006_11_gram4_run0 0 0 6 11 (62068892848981) true = box22006_11_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
