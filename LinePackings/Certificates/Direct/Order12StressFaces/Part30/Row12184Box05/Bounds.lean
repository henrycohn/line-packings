module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box12184_5_start : Option (Grid 12) := box12184_5_startRows.map Grid.ofRows
theorem box12184_5_start_eq : (some (angleStart row12184Pattern row12184Cuts (205635062673177, 206004498580110))) = box12184_5_start := by decide +kernel

def box12184_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_start.bind (run row12184Orientation.signs 9 0x321021303210a2b5b26565b2213053a782b6))).map Grid.toRows)
def box12184_5_gram0_run0 : Option (Grid 12) := box12184_5_gram0_run0Rows.map Grid.ofRows
theorem box12184_5_gram0_run0_eq : (box12184_5_start.bind (run row12184Orientation.signs 9 0x321021303210a2b5b26565b2213053a782b6)) = box12184_5_gram0_run0 := by decide +kernel

theorem box12184_5_gram0_run : box12184_5_start.bind (run row12184Orientation.signs 9 0x321021303210a2b5b26565b2213053a782b6) = box12184_5_gram0_run0 :=
  box12184_5_gram0_run0_eq

def box12184_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram0_run0 0 0 0 5 (112494026408898) false).map Grid.toRows)
def box12184_5_gram0_left : Option (Grid 12) := box12184_5_gram0_leftRows.map Grid.ofRows
theorem box12184_5_gram0_left_eq : splitChild? row12184Orientation.signs box12184_5_gram0_run0 0 0 0 5 (112494026408898) false = box12184_5_gram0_left := by decide +kernel

def box12184_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram0_run0 0 0 0 5 (112494026408898) true).map Grid.toRows)
def box12184_5_gram0_right : Option (Grid 12) := box12184_5_gram0_rightRows.map Grid.ofRows
theorem box12184_5_gram0_right_eq : splitChild? row12184Orientation.signs box12184_5_gram0_run0 0 0 0 5 (112494026408898) true = box12184_5_gram0_right := by decide +kernel

def box12184_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_5_gram0_right.bind (run row12184Orientation.signs 3 0xa05260525120))).map Grid.toRows)
def box12184_5_gram8_run0 : Option (Grid 12) := box12184_5_gram8_run0Rows.map Grid.ofRows
theorem box12184_5_gram8_run0_eq : (box12184_5_gram0_right.bind (run row12184Orientation.signs 3 0xa05260525120)) = box12184_5_gram8_run0 := by decide +kernel

theorem box12184_5_gram8_run : box12184_5_gram0_right.bind (run row12184Orientation.signs 3 0xa05260525120) = box12184_5_gram8_run0 :=
  box12184_5_gram8_run0_eq

def box12184_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram8_run0 0 0 0 7 (114756288986714) false).map Grid.toRows)
def box12184_5_gram8_left : Option (Grid 12) := box12184_5_gram8_leftRows.map Grid.ofRows
theorem box12184_5_gram8_left_eq : splitChild? row12184Orientation.signs box12184_5_gram8_run0 0 0 0 7 (114756288986714) false = box12184_5_gram8_left := by decide +kernel

def box12184_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram8_run0 0 0 0 7 (114756288986714) true).map Grid.toRows)
def box12184_5_gram8_right : Option (Grid 12) := box12184_5_gram8_rightRows.map Grid.ofRows
theorem box12184_5_gram8_right_eq : splitChild? row12184Orientation.signs box12184_5_gram8_run0 0 0 0 7 (114756288986714) true = box12184_5_gram8_right := by decide +kernel

theorem box12184_5_gram24_run : box12184_5_gram8_right.bind (run row12184Orientation.signs 0 0x0) = box12184_5_gram8_right :=
  run_from_zero row12184Orientation.signs 0 box12184_5_gram8_right

def box12184_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram8_right 0 0 0 5 (159249262494504) false).map Grid.toRows)
def box12184_5_gram24_left : Option (Grid 12) := box12184_5_gram24_leftRows.map Grid.ofRows
theorem box12184_5_gram24_left_eq : splitChild? row12184Orientation.signs box12184_5_gram8_right 0 0 0 5 (159249262494504) false = box12184_5_gram24_left := by decide +kernel

def box12184_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_5_gram8_right 0 0 0 5 (159249262494504) true).map Grid.toRows)
def box12184_5_gram24_right : Option (Grid 12) := box12184_5_gram24_rightRows.map Grid.ofRows
theorem box12184_5_gram24_right_eq : splitChild? row12184Orientation.signs box12184_5_gram8_right 0 0 0 5 (159249262494504) true = box12184_5_gram24_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
