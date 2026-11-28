module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box12184_11_start : Option (Grid 12) := box12184_11_startRows.map Grid.ofRows
theorem box12184_11_start_eq : (some (angleStart row12184Pattern row12184Cuts (207851678114774, 208221114021707))) = box12184_11_start := by decide +kernel

def box12184_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_start.bind (run row12184Orientation.signs 12 0x2130321021303210213065b272ba86b953a7a2b582b587a3))).map Grid.toRows)
def box12184_11_gram0_run0 : Option (Grid 12) := box12184_11_gram0_run0Rows.map Grid.ofRows
theorem box12184_11_gram0_run0_eq : (box12184_11_start.bind (run row12184Orientation.signs 12 0x2130321021303210213065b272ba86b953a7a2b582b587a3)) = box12184_11_gram0_run0 := by decide +kernel

theorem box12184_11_gram0_run : box12184_11_start.bind (run row12184Orientation.signs 12 0x2130321021303210213065b272ba86b953a7a2b582b587a3) = box12184_11_gram0_run0 :=
  box12184_11_gram0_run0_eq

def box12184_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram0_run0 0 0 0 5 (116858542213402) false).map Grid.toRows)
def box12184_11_gram0_left : Option (Grid 12) := box12184_11_gram0_leftRows.map Grid.ofRows
theorem box12184_11_gram0_left_eq : splitChild? row12184Orientation.signs box12184_11_gram0_run0 0 0 0 5 (116858542213402) false = box12184_11_gram0_left := by decide +kernel

def box12184_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram0_run0 0 0 0 5 (116858542213402) true).map Grid.toRows)
def box12184_11_gram0_right : Option (Grid 12) := box12184_11_gram0_rightRows.map Grid.ofRows
theorem box12184_11_gram0_right_eq : splitChild? row12184Orientation.signs box12184_11_gram0_run0 0 0 0 5 (116858542213402) true = box12184_11_gram0_right := by decide +kernel

def box12184_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052))).map Grid.toRows)
def box12184_11_gram14_run0 : Option (Grid 12) := box12184_11_gram14_run0Rows.map Grid.ofRows
theorem box12184_11_gram14_run0_eq : (box12184_11_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052)) = box12184_11_gram14_run0 := by decide +kernel

theorem box12184_11_gram14_run : box12184_11_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052) = box12184_11_gram14_run0 :=
  box12184_11_gram14_run0_eq

def box12184_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram14_run0 0 0 0 7 (118922601472234) false).map Grid.toRows)
def box12184_11_gram14_left : Option (Grid 12) := box12184_11_gram14_leftRows.map Grid.ofRows
theorem box12184_11_gram14_left_eq : splitChild? row12184Orientation.signs box12184_11_gram14_run0 0 0 0 7 (118922601472234) false = box12184_11_gram14_left := by decide +kernel

def box12184_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram14_run0 0 0 0 7 (118922601472234) true).map Grid.toRows)
def box12184_11_gram14_right : Option (Grid 12) := box12184_11_gram14_rightRows.map Grid.ofRows
theorem box12184_11_gram14_right_eq : splitChild? row12184Orientation.signs box12184_11_gram14_run0 0 0 0 7 (118922601472234) true = box12184_11_gram14_right := by decide +kernel

theorem box12184_11_gram42_run : box12184_11_gram14_right.bind (run row12184Orientation.signs 0 0x0) = box12184_11_gram14_right :=
  run_from_zero row12184Orientation.signs 0 box12184_11_gram14_right

def box12184_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram14_right 0 0 0 5 (162539828117554) false).map Grid.toRows)
def box12184_11_gram42_left : Option (Grid 12) := box12184_11_gram42_leftRows.map Grid.ofRows
theorem box12184_11_gram42_left_eq : splitChild? row12184Orientation.signs box12184_11_gram14_right 0 0 0 5 (162539828117554) false = box12184_11_gram42_left := by decide +kernel

def box12184_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram14_right 0 0 0 5 (162539828117554) true).map Grid.toRows)
def box12184_11_gram42_right : Option (Grid 12) := box12184_11_gram42_rightRows.map Grid.ofRows
theorem box12184_11_gram42_right_eq : splitChild? row12184Orientation.signs box12184_11_gram14_right 0 0 0 5 (162539828117554) true = box12184_11_gram42_right := by decide +kernel

theorem box12184_11_gram43_run : box12184_11_gram42_left.bind (run row12184Orientation.signs 0 0x0) = box12184_11_gram42_left :=
  run_from_zero row12184Orientation.signs 0 box12184_11_gram42_left

def box12184_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram42_left 0 0 0 7 (163571857746970) false).map Grid.toRows)
def box12184_11_gram43_left : Option (Grid 12) := box12184_11_gram43_leftRows.map Grid.ofRows
theorem box12184_11_gram43_left_eq : splitChild? row12184Orientation.signs box12184_11_gram42_left 0 0 0 7 (163571857746970) false = box12184_11_gram43_left := by decide +kernel

def box12184_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram42_left 0 0 0 7 (163571857746970) true).map Grid.toRows)
def box12184_11_gram43_right : Option (Grid 12) := box12184_11_gram43_rightRows.map Grid.ofRows
theorem box12184_11_gram43_right_eq : splitChild? row12184Orientation.signs box12184_11_gram42_left 0 0 0 7 (163571857746970) true = box12184_11_gram43_right := by decide +kernel

def box12184_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_11_gram42_right.bind (run row12184Orientation.signs 1 0x6052))).map Grid.toRows)
def box12184_11_gram64_run0 : Option (Grid 12) := box12184_11_gram64_run0Rows.map Grid.ofRows
theorem box12184_11_gram64_run0_eq : (box12184_11_gram42_right.bind (run row12184Orientation.signs 1 0x6052)) = box12184_11_gram64_run0 := by decide +kernel

theorem box12184_11_gram64_run : box12184_11_gram42_right.bind (run row12184Orientation.signs 1 0x6052) = box12184_11_gram64_run0 :=
  box12184_11_gram64_run0_eq

def box12184_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram64_run0 0 0 0 7 (161796123975441) false).map Grid.toRows)
def box12184_11_gram64_left : Option (Grid 12) := box12184_11_gram64_leftRows.map Grid.ofRows
theorem box12184_11_gram64_left_eq : splitChild? row12184Orientation.signs box12184_11_gram64_run0 0 0 0 7 (161796123975441) false = box12184_11_gram64_left := by decide +kernel

def box12184_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_11_gram64_run0 0 0 0 7 (161796123975441) true).map Grid.toRows)
def box12184_11_gram64_right : Option (Grid 12) := box12184_11_gram64_rightRows.map Grid.ofRows
theorem box12184_11_gram64_right_eq : splitChild? row12184Orientation.signs box12184_11_gram64_run0 0 0 0 7 (161796123975441) true = box12184_11_gram64_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
