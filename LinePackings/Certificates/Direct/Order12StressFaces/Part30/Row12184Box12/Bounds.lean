module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box12184_12_start : Option (Grid 12) := box12184_12_startRows.map Grid.ofRows
theorem box12184_12_start_eq : (some (angleStart row12184Pattern row12184Cuts (208221114021707, 208590549928640))) = box12184_12_start := by decide +kernel

def box12184_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_start.bind (run row12184Orientation.signs 12 0x321021303210213072ba86b953a7a2b582b5b26587a365b2))).map Grid.toRows)
def box12184_12_gram0_run0 : Option (Grid 12) := box12184_12_gram0_run0Rows.map Grid.ofRows
theorem box12184_12_gram0_run0_eq : (box12184_12_start.bind (run row12184Orientation.signs 12 0x321021303210213072ba86b953a7a2b582b5b26587a365b2)) = box12184_12_gram0_run0 := by decide +kernel

theorem box12184_12_gram0_run : box12184_12_start.bind (run row12184Orientation.signs 12 0x321021303210213072ba86b953a7a2b582b5b26587a365b2) = box12184_12_gram0_run0 :=
  box12184_12_gram0_run0_eq

def box12184_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram0_run0 0 0 0 5 (117589355706549) false).map Grid.toRows)
def box12184_12_gram0_left : Option (Grid 12) := box12184_12_gram0_leftRows.map Grid.ofRows
theorem box12184_12_gram0_left_eq : splitChild? row12184Orientation.signs box12184_12_gram0_run0 0 0 0 5 (117589355706549) false = box12184_12_gram0_left := by decide +kernel

def box12184_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram0_run0 0 0 0 5 (117589355706549) true).map Grid.toRows)
def box12184_12_gram0_right : Option (Grid 12) := box12184_12_gram0_rightRows.map Grid.ofRows
theorem box12184_12_gram0_right_eq : splitChild? row12184Orientation.signs box12184_12_gram0_run0 0 0 0 5 (117589355706549) true = box12184_12_gram0_right := by decide +kernel

def box12184_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052))).map Grid.toRows)
def box12184_12_gram14_run0 : Option (Grid 12) := box12184_12_gram14_run0Rows.map Grid.ofRows
theorem box12184_12_gram14_run0_eq : (box12184_12_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052)) = box12184_12_gram14_run0 := by decide +kernel

theorem box12184_12_gram14_run : box12184_12_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052) = box12184_12_gram14_run0 :=
  box12184_12_gram14_run0_eq

def box12184_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram14_run0 0 0 0 7 (119621583717204) false).map Grid.toRows)
def box12184_12_gram14_left : Option (Grid 12) := box12184_12_gram14_leftRows.map Grid.ofRows
theorem box12184_12_gram14_left_eq : splitChild? row12184Orientation.signs box12184_12_gram14_run0 0 0 0 7 (119621583717204) false = box12184_12_gram14_left := by decide +kernel

def box12184_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram14_run0 0 0 0 7 (119621583717204) true).map Grid.toRows)
def box12184_12_gram14_right : Option (Grid 12) := box12184_12_gram14_rightRows.map Grid.ofRows
theorem box12184_12_gram14_right_eq : splitChild? row12184Orientation.signs box12184_12_gram14_run0 0 0 0 7 (119621583717204) true = box12184_12_gram14_right := by decide +kernel

theorem box12184_12_gram42_run : box12184_12_gram14_right.bind (run row12184Orientation.signs 0 0x0) = box12184_12_gram14_right :=
  run_from_zero row12184Orientation.signs 0 box12184_12_gram14_right

def box12184_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram14_right 0 0 0 5 (163089952817594) false).map Grid.toRows)
def box12184_12_gram42_left : Option (Grid 12) := box12184_12_gram42_leftRows.map Grid.ofRows
theorem box12184_12_gram42_left_eq : splitChild? row12184Orientation.signs box12184_12_gram14_right 0 0 0 5 (163089952817594) false = box12184_12_gram42_left := by decide +kernel

def box12184_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram14_right 0 0 0 5 (163089952817594) true).map Grid.toRows)
def box12184_12_gram42_right : Option (Grid 12) := box12184_12_gram42_rightRows.map Grid.ofRows
theorem box12184_12_gram42_right_eq : splitChild? row12184Orientation.signs box12184_12_gram14_right 0 0 0 5 (163089952817594) true = box12184_12_gram42_right := by decide +kernel

theorem box12184_12_gram43_run : box12184_12_gram42_left.bind (run row12184Orientation.signs 0 0x0) = box12184_12_gram42_left :=
  run_from_zero row12184Orientation.signs 0 box12184_12_gram42_left

def box12184_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram42_left 0 0 0 7 (164106066822922) false).map Grid.toRows)
def box12184_12_gram43_left : Option (Grid 12) := box12184_12_gram43_leftRows.map Grid.ofRows
theorem box12184_12_gram43_left_eq : splitChild? row12184Orientation.signs box12184_12_gram42_left 0 0 0 7 (164106066822922) false = box12184_12_gram43_left := by decide +kernel

def box12184_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram42_left 0 0 0 7 (164106066822922) true).map Grid.toRows)
def box12184_12_gram43_right : Option (Grid 12) := box12184_12_gram43_rightRows.map Grid.ofRows
theorem box12184_12_gram43_right_eq : splitChild? row12184Orientation.signs box12184_12_gram42_left 0 0 0 7 (164106066822922) true = box12184_12_gram43_right := by decide +kernel

def box12184_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_12_gram42_right.bind (run row12184Orientation.signs 1 0x6075))).map Grid.toRows)
def box12184_12_gram70_run0 : Option (Grid 12) := box12184_12_gram70_run0Rows.map Grid.ofRows
theorem box12184_12_gram70_run0_eq : (box12184_12_gram42_right.bind (run row12184Orientation.signs 1 0x6075)) = box12184_12_gram70_run0 := by decide +kernel

theorem box12184_12_gram70_run : box12184_12_gram42_right.bind (run row12184Orientation.signs 1 0x6075) = box12184_12_gram70_run0 :=
  box12184_12_gram70_run0_eq

def box12184_12_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram70_run0 0 0 0 7 (161756826562011) false).map Grid.toRows)
def box12184_12_gram70_left : Option (Grid 12) := box12184_12_gram70_leftRows.map Grid.ofRows
theorem box12184_12_gram70_left_eq : splitChild? row12184Orientation.signs box12184_12_gram70_run0 0 0 0 7 (161756826562011) false = box12184_12_gram70_left := by decide +kernel

def box12184_12_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram70_run0 0 0 0 7 (161756826562011) true).map Grid.toRows)
def box12184_12_gram70_right : Option (Grid 12) := box12184_12_gram70_rightRows.map Grid.ofRows
theorem box12184_12_gram70_right_eq : splitChild? row12184Orientation.signs box12184_12_gram70_run0 0 0 0 7 (161756826562011) true = box12184_12_gram70_right := by decide +kernel

theorem box12184_12_gram71_run : box12184_12_gram70_left.bind (run row12184Orientation.signs 0 0x0) = box12184_12_gram70_left :=
  run_from_zero row12184Orientation.signs 0 box12184_12_gram70_left

def box12184_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram70_left 0 0 0 5 (185840251373117) false).map Grid.toRows)
def box12184_12_gram71_left : Option (Grid 12) := box12184_12_gram71_leftRows.map Grid.ofRows
theorem box12184_12_gram71_left_eq : splitChild? row12184Orientation.signs box12184_12_gram70_left 0 0 0 5 (185840251373117) false = box12184_12_gram71_left := by decide +kernel

def box12184_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_12_gram70_left 0 0 0 5 (185840251373117) true).map Grid.toRows)
def box12184_12_gram71_right : Option (Grid 12) := box12184_12_gram71_rightRows.map Grid.ofRows
theorem box12184_12_gram71_right_eq : splitChild? row12184Orientation.signs box12184_12_gram70_left 0 0 0 5 (185840251373117) true = box12184_12_gram71_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
