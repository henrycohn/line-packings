module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21998_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box21998_10_start : Option (Grid 12) := box21998_10_startRows.map Grid.ofRows
theorem box21998_10_start_eq : (some (angleStart row21998Pattern row21998Cuts (207482242207841, 207851678114774))) = box21998_10_start := by decide +kernel

def box21998_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_start.bind (run row21998Orientation.signs 19 0x2130321021533210b253215321303210b275b7532153213032107398b0932153853121303210))).map Grid.toRows)
def box21998_10_gram0_run0 : Option (Grid 12) := box21998_10_gram0_run0Rows.map Grid.ofRows
theorem box21998_10_gram0_run0_eq : (box21998_10_start.bind (run row21998Orientation.signs 19 0x2130321021533210b253215321303210b275b7532153213032107398b0932153853121303210)) = box21998_10_gram0_run0 := by decide +kernel

theorem box21998_10_gram0_run : box21998_10_start.bind (run row21998Orientation.signs 19 0x2130321021533210b253215321303210b275b7532153213032107398b0932153853121303210) = box21998_10_gram0_run0 :=
  box21998_10_gram0_run0_eq

def box21998_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram0_run0 0 0 0 8 (118224929257558) false).map Grid.toRows)
def box21998_10_gram0_left : Option (Grid 12) := box21998_10_gram0_leftRows.map Grid.ofRows
theorem box21998_10_gram0_left_eq : splitChild? row21998Orientation.signs box21998_10_gram0_run0 0 0 0 8 (118224929257558) false = box21998_10_gram0_left := by decide +kernel

def box21998_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram0_run0 0 0 0 8 (118224929257558) true).map Grid.toRows)
def box21998_10_gram0_right : Option (Grid 12) := box21998_10_gram0_rightRows.map Grid.ofRows
theorem box21998_10_gram0_right_eq : splitChild? row21998Orientation.signs box21998_10_gram0_run0 0 0 0 8 (118224929257558) true = box21998_10_gram0_right := by decide +kernel

def box21998_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram0_right.bind (run row21998Orientation.signs 10 0xb132502121303210b25321532130321021533210))).map Grid.toRows)
def box21998_10_gram2_run0 : Option (Grid 12) := box21998_10_gram2_run0Rows.map Grid.ofRows
theorem box21998_10_gram2_run0_eq : (box21998_10_gram0_right.bind (run row21998Orientation.signs 10 0xb132502121303210b25321532130321021533210)) = box21998_10_gram2_run0 := by decide +kernel

theorem box21998_10_gram2_run : box21998_10_gram0_right.bind (run row21998Orientation.signs 10 0xb132502121303210b25321532130321021533210) = box21998_10_gram2_run0 :=
  box21998_10_gram2_run0_eq

def box21998_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram2_run0 0 0 2 8 (113717686323487) false).map Grid.toRows)
def box21998_10_gram2_left : Option (Grid 12) := box21998_10_gram2_leftRows.map Grid.ofRows
theorem box21998_10_gram2_left_eq : splitChild? row21998Orientation.signs box21998_10_gram2_run0 0 0 2 8 (113717686323487) false = box21998_10_gram2_left := by decide +kernel

def box21998_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram2_run0 0 0 2 8 (113717686323487) true).map Grid.toRows)
def box21998_10_gram2_right : Option (Grid 12) := box21998_10_gram2_rightRows.map Grid.ofRows
theorem box21998_10_gram2_right_eq : splitChild? row21998Orientation.signs box21998_10_gram2_run0 0 0 2 8 (113717686323487) true = box21998_10_gram2_right := by decide +kernel

theorem box21998_10_gram3_run : box21998_10_gram2_left.bind (run row21998Orientation.signs 0 0x0) = box21998_10_gram2_left :=
  run_from_zero row21998Orientation.signs 0 box21998_10_gram2_left

def box21998_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram2_left 0 0 0 8 (163038303686166) false).map Grid.toRows)
def box21998_10_gram3_left : Option (Grid 12) := box21998_10_gram3_leftRows.map Grid.ofRows
theorem box21998_10_gram3_left_eq : splitChild? row21998Orientation.signs box21998_10_gram2_left 0 0 0 8 (163038303686166) false = box21998_10_gram3_left := by decide +kernel

def box21998_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram2_left 0 0 0 8 (163038303686166) true).map Grid.toRows)
def box21998_10_gram3_right : Option (Grid 12) := box21998_10_gram3_rightRows.map Grid.ofRows
theorem box21998_10_gram3_right_eq : splitChild? row21998Orientation.signs box21998_10_gram2_left 0 0 0 8 (163038303686166) true = box21998_10_gram3_right := by decide +kernel

theorem box21998_10_gram42_run : box21998_10_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_10_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_10_gram2_right

def box21998_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram2_right 0 0 0 8 (163038303686166) false).map Grid.toRows)
def box21998_10_gram42_left : Option (Grid 12) := box21998_10_gram42_leftRows.map Grid.ofRows
theorem box21998_10_gram42_left_eq : splitChild? row21998Orientation.signs box21998_10_gram2_right 0 0 0 8 (163038303686166) false = box21998_10_gram42_left := by decide +kernel

def box21998_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram2_right 0 0 0 8 (163038303686166) true).map Grid.toRows)
def box21998_10_gram42_right : Option (Grid 12) := box21998_10_gram42_rightRows.map Grid.ofRows
theorem box21998_10_gram42_right_eq : splitChild? row21998Orientation.signs box21998_10_gram2_right 0 0 0 8 (163038303686166) true = box21998_10_gram42_right := by decide +kernel

def box21998_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram42_right.bind (run row21998Orientation.signs 1 0x9083))).map Grid.toRows)
def box21998_10_gram44_run0 : Option (Grid 12) := box21998_10_gram44_run0Rows.map Grid.ofRows
theorem box21998_10_gram44_run0_eq : (box21998_10_gram42_right.bind (run row21998Orientation.signs 1 0x9083)) = box21998_10_gram44_run0 := by decide +kernel

theorem box21998_10_gram44_run : box21998_10_gram42_right.bind (run row21998Orientation.signs 1 0x9083) = box21998_10_gram44_run0 :=
  box21998_10_gram44_run0_eq

def box21998_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram44_run0 0 0 2 8 (158373670053106) false).map Grid.toRows)
def box21998_10_gram44_left : Option (Grid 12) := box21998_10_gram44_leftRows.map Grid.ofRows
theorem box21998_10_gram44_left_eq : splitChild? row21998Orientation.signs box21998_10_gram44_run0 0 0 2 8 (158373670053106) false = box21998_10_gram44_left := by decide +kernel

def box21998_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram44_run0 0 0 2 8 (158373670053106) true).map Grid.toRows)
def box21998_10_gram44_right : Option (Grid 12) := box21998_10_gram44_rightRows.map Grid.ofRows
theorem box21998_10_gram44_right_eq : splitChild? row21998Orientation.signs box21998_10_gram44_run0 0 0 2 8 (158373670053106) true = box21998_10_gram44_right := by decide +kernel

def box21998_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_10_gram44_left.bind (run row21998Orientation.signs 1 0x7120))).map Grid.toRows)
def box21998_10_gram45_run0 : Option (Grid 12) := box21998_10_gram45_run0Rows.map Grid.ofRows
theorem box21998_10_gram45_run0_eq : (box21998_10_gram44_left.bind (run row21998Orientation.signs 1 0x7120)) = box21998_10_gram45_run0 := by decide +kernel

theorem box21998_10_gram45_run : box21998_10_gram44_left.bind (run row21998Orientation.signs 1 0x7120) = box21998_10_gram45_run0 :=
  box21998_10_gram45_run0_eq

def box21998_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram45_run0 0 0 0 8 (185444990900470) false).map Grid.toRows)
def box21998_10_gram45_left : Option (Grid 12) := box21998_10_gram45_leftRows.map Grid.ofRows
theorem box21998_10_gram45_left_eq : splitChild? row21998Orientation.signs box21998_10_gram45_run0 0 0 0 8 (185444990900470) false = box21998_10_gram45_left := by decide +kernel

def box21998_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_10_gram45_run0 0 0 0 8 (185444990900470) true).map Grid.toRows)
def box21998_10_gram45_right : Option (Grid 12) := box21998_10_gram45_rightRows.map Grid.ofRows
theorem box21998_10_gram45_right_eq : splitChild? row21998Orientation.signs box21998_10_gram45_run0 0 0 0 8 (185444990900470) true = box21998_10_gram45_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
