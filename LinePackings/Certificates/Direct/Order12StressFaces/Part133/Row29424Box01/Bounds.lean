module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box29424_1_start : Option (Grid 12) := box29424_1_startRows.map Grid.ofRows
theorem box29424_1_start_eq : (some (angleStart row29424Pattern row29424Cuts (204157319045446, 204526754952379))) = box29424_1_start := by decide +kernel

def box29424_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_1_start.bind (run row29424Orientation.signs 3 0x762171407130))).map Grid.toRows)
def box29424_1_gram0_run0 : Option (Grid 12) := box29424_1_gram0_run0Rows.map Grid.ofRows
theorem box29424_1_gram0_run0_eq : (box29424_1_start.bind (run row29424Orientation.signs 3 0x762171407130)) = box29424_1_gram0_run0 := by decide +kernel

theorem box29424_1_gram0_run : box29424_1_start.bind (run row29424Orientation.signs 3 0x762171407130) = box29424_1_gram0_run0 :=
  box29424_1_gram0_run0_eq

def box29424_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram0_run0 0 0 0 8 (112005162850217) false).map Grid.toRows)
def box29424_1_gram0_left : Option (Grid 12) := box29424_1_gram0_leftRows.map Grid.ofRows
theorem box29424_1_gram0_left_eq : splitChild? row29424Orientation.signs box29424_1_gram0_run0 0 0 0 8 (112005162850217) false = box29424_1_gram0_left := by decide +kernel

def box29424_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_1_gram0_run0 0 0 0 8 (112005162850217) true).map Grid.toRows)
def box29424_1_gram0_right : Option (Grid 12) := box29424_1_gram0_rightRows.map Grid.ofRows
theorem box29424_1_gram0_right_eq : splitChild? row29424Orientation.signs box29424_1_gram0_run0 0 0 0 8 (112005162850217) true = box29424_1_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
