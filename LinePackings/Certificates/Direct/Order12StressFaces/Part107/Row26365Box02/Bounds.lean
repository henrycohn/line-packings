module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26365 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26365_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26365Pattern row26365Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box26365_2_start : Option (Grid 12) := box26365_2_startRows.map Grid.ofRows
theorem box26365_2_start_eq : (some (angleStart row26365Pattern row26365Cuts (204526754952379, 204896190859312))) = box26365_2_start := by decide +kernel

def box26365_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_start.bind (run row26365Orientation.signs 7 0x9043b38260815261806185312160))).map Grid.toRows)
def box26365_2_gram0_run0 : Option (Grid 12) := box26365_2_gram0_run0Rows.map Grid.ofRows
theorem box26365_2_gram0_run0_eq : (box26365_2_start.bind (run row26365Orientation.signs 7 0x9043b38260815261806185312160)) = box26365_2_gram0_run0 := by decide +kernel

theorem box26365_2_gram0_run : box26365_2_start.bind (run row26365Orientation.signs 7 0x9043b38260815261806185312160) = box26365_2_gram0_run0 :=
  box26365_2_gram0_run0_eq

def box26365_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram0_run0 0 0 2 9 (-110324860391599) false).map Grid.toRows)
def box26365_2_gram0_left : Option (Grid 12) := box26365_2_gram0_leftRows.map Grid.ofRows
theorem box26365_2_gram0_left_eq : splitChild? row26365Orientation.signs box26365_2_gram0_run0 0 0 2 9 (-110324860391599) false = box26365_2_gram0_left := by decide +kernel

def box26365_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram0_run0 0 0 2 9 (-110324860391599) true).map Grid.toRows)
def box26365_2_gram0_right : Option (Grid 12) := box26365_2_gram0_rightRows.map Grid.ofRows
theorem box26365_2_gram0_right_eq : splitChild? row26365Orientation.signs box26365_2_gram0_run0 0 0 2 9 (-110324860391599) true = box26365_2_gram0_right := by decide +kernel

theorem box26365_2_gram1_run : box26365_2_gram0_left.bind (run row26365Orientation.signs 0 0x0) = box26365_2_gram0_left :=
  run_from_zero row26365Orientation.signs 0 box26365_2_gram0_left

def box26365_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram0_left 0 0 2 4 (-110917998122334) false).map Grid.toRows)
def box26365_2_gram1_left : Option (Grid 12) := box26365_2_gram1_leftRows.map Grid.ofRows
theorem box26365_2_gram1_left_eq : splitChild? row26365Orientation.signs box26365_2_gram0_left 0 0 2 4 (-110917998122334) false = box26365_2_gram1_left := by decide +kernel

def box26365_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram0_left 0 0 2 4 (-110917998122334) true).map Grid.toRows)
def box26365_2_gram1_right : Option (Grid 12) := box26365_2_gram1_rightRows.map Grid.ofRows
theorem box26365_2_gram1_right_eq : splitChild? row26365Orientation.signs box26365_2_gram0_left 0 0 2 4 (-110917998122334) true = box26365_2_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
