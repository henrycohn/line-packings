module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13231 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13231_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13231Pattern row13231Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box13231_1_start : Option (Grid 12) := box13231_1_startRows.map Grid.ofRows
theorem box13231_1_start_eq : (some (angleStart row13231Pattern row13231Cuts (204157319045446, 204526754952379))) = box13231_1_start := by decide +kernel

def box13231_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_1_start.bind (run row13231Orientation.signs 11 0x2130321021303210213032102130321021303210b697))).map Grid.toRows)
def box13231_1_gram0_run0 : Option (Grid 12) := box13231_1_gram0_run0Rows.map Grid.ofRows
theorem box13231_1_gram0_run0_eq : (box13231_1_start.bind (run row13231Orientation.signs 11 0x2130321021303210213032102130321021303210b697)) = box13231_1_gram0_run0 := by decide +kernel

theorem box13231_1_gram0_run : box13231_1_start.bind (run row13231Orientation.signs 11 0x2130321021303210213032102130321021303210b697) = box13231_1_gram0_run0 :=
  box13231_1_gram0_run0_eq

def box13231_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram0_run0 0 0 3 4 (109603744591009) false).map Grid.toRows)
def box13231_1_gram0_left : Option (Grid 12) := box13231_1_gram0_leftRows.map Grid.ofRows
theorem box13231_1_gram0_left_eq : splitChild? row13231Orientation.signs box13231_1_gram0_run0 0 0 3 4 (109603744591009) false = box13231_1_gram0_left := by decide +kernel

def box13231_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram0_run0 0 0 3 4 (109603744591009) true).map Grid.toRows)
def box13231_1_gram0_right : Option (Grid 12) := box13231_1_gram0_rightRows.map Grid.ofRows
theorem box13231_1_gram0_right_eq : splitChild? row13231Orientation.signs box13231_1_gram0_run0 0 0 3 4 (109603744591009) true = box13231_1_gram0_right := by decide +kernel

theorem box13231_1_gram1_run : box13231_1_gram0_left.bind (run row13231Orientation.signs 0 0x0) = box13231_1_gram0_left :=
  run_from_zero row13231Orientation.signs 0 box13231_1_gram0_left

def box13231_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram0_left 0 0 4 7 (-104140002608186) false).map Grid.toRows)
def box13231_1_gram1_left : Option (Grid 12) := box13231_1_gram1_leftRows.map Grid.ofRows
theorem box13231_1_gram1_left_eq : splitChild? row13231Orientation.signs box13231_1_gram0_left 0 0 4 7 (-104140002608186) false = box13231_1_gram1_left := by decide +kernel

def box13231_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_1_gram0_left 0 0 4 7 (-104140002608186) true).map Grid.toRows)
def box13231_1_gram1_right : Option (Grid 12) := box13231_1_gram1_rightRows.map Grid.ofRows
theorem box13231_1_gram1_right_eq : splitChild? row13231Orientation.signs box13231_1_gram0_left 0 0 4 7 (-104140002608186) true = box13231_1_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
