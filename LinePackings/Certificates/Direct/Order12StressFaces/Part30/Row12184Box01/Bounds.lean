module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box12184_1_start : Option (Grid 12) := box12184_1_startRows.map Grid.ofRows
theorem box12184_1_start_eq : (some (angleStart row12184Pattern row12184Cuts (204157319045446, 204526754952379))) = box12184_1_start := by decide +kernel

def box12184_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_start.bind (run row12184Orientation.signs 12 0x321065b22130321086b953a782b6a2b5b26587a321303210))).map Grid.toRows)
def box12184_1_gram0_run0 : Option (Grid 12) := box12184_1_gram0_run0Rows.map Grid.ofRows
theorem box12184_1_gram0_run0_eq : (box12184_1_start.bind (run row12184Orientation.signs 12 0x321065b22130321086b953a782b6a2b5b26587a321303210)) = box12184_1_gram0_run0 := by decide +kernel

theorem box12184_1_gram0_run : box12184_1_start.bind (run row12184Orientation.signs 12 0x321065b22130321086b953a782b6a2b5b26587a321303210) = box12184_1_gram0_run0 :=
  box12184_1_gram0_run0_eq

def box12184_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram0_run0 0 0 0 5 (109603744591009) false).map Grid.toRows)
def box12184_1_gram0_left : Option (Grid 12) := box12184_1_gram0_leftRows.map Grid.ofRows
theorem box12184_1_gram0_left_eq : splitChild? row12184Orientation.signs box12184_1_gram0_run0 0 0 0 5 (109603744591009) false = box12184_1_gram0_left := by decide +kernel

def box12184_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram0_run0 0 0 0 5 (109603744591009) true).map Grid.toRows)
def box12184_1_gram0_right : Option (Grid 12) := box12184_1_gram0_rightRows.map Grid.ofRows
theorem box12184_1_gram0_right_eq : splitChild? row12184Orientation.signs box12184_1_gram0_run0 0 0 0 5 (109603744591009) true = box12184_1_gram0_right := by decide +kernel

def box12184_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_1_gram0_right.bind (run row12184Orientation.signs 3 0xa05260525120))).map Grid.toRows)
def box12184_1_gram6_run0 : Option (Grid 12) := box12184_1_gram6_run0Rows.map Grid.ofRows
theorem box12184_1_gram6_run0_eq : (box12184_1_gram0_right.bind (run row12184Orientation.signs 3 0xa05260525120)) = box12184_1_gram6_run0 := by decide +kernel

theorem box12184_1_gram6_run : box12184_1_gram0_right.bind (run row12184Orientation.signs 3 0xa05260525120) = box12184_1_gram6_run0 :=
  box12184_1_gram6_run0_eq

def box12184_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram6_run0 0 0 0 7 (112005162850217) false).map Grid.toRows)
def box12184_1_gram6_left : Option (Grid 12) := box12184_1_gram6_leftRows.map Grid.ofRows
theorem box12184_1_gram6_left_eq : splitChild? row12184Orientation.signs box12184_1_gram6_run0 0 0 0 7 (112005162850217) false = box12184_1_gram6_left := by decide +kernel

def box12184_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_1_gram6_run0 0 0 0 7 (112005162850217) true).map Grid.toRows)
def box12184_1_gram6_right : Option (Grid 12) := box12184_1_gram6_rightRows.map Grid.ofRows
theorem box12184_1_gram6_right_eq : splitChild? row12184Orientation.signs box12184_1_gram6_run0 0 0 0 7 (112005162850217) true = box12184_1_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
