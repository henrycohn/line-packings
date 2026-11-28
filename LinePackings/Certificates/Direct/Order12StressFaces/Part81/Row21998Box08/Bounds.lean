module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21998_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box21998_8_start : Option (Grid 12) := box21998_8_startRows.map Grid.ofRows
theorem box21998_8_start_eq : (some (angleStart row21998Pattern row21998Cuts (206743370393976, 207112806300908))) = box21998_8_start := by decide +kernel

def box21998_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_start.bind (run row21998Orientation.signs 20 0x21303210215321303210b253215321303210215321303210215321303210b0932153853121303210))).map Grid.toRows)
def box21998_8_gram0_run0 : Option (Grid 12) := box21998_8_gram0_run0Rows.map Grid.ofRows
theorem box21998_8_gram0_run0_eq : (box21998_8_start.bind (run row21998Orientation.signs 20 0x21303210215321303210b253215321303210215321303210215321303210b0932153853121303210)) = box21998_8_gram0_run0 := by decide +kernel

theorem box21998_8_gram0_run : box21998_8_start.bind (run row21998Orientation.signs 20 0x21303210215321303210b253215321303210215321303210215321303210b0932153853121303210) = box21998_8_gram0_run0 :=
  box21998_8_gram0_run0_eq

def box21998_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram0_run0 0 0 0 8 (116833522949415) false).map Grid.toRows)
def box21998_8_gram0_left : Option (Grid 12) := box21998_8_gram0_leftRows.map Grid.ofRows
theorem box21998_8_gram0_left_eq : splitChild? row21998Orientation.signs box21998_8_gram0_run0 0 0 0 8 (116833522949415) false = box21998_8_gram0_left := by decide +kernel

def box21998_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram0_run0 0 0 0 8 (116833522949415) true).map Grid.toRows)
def box21998_8_gram0_right : Option (Grid 12) := box21998_8_gram0_rightRows.map Grid.ofRows
theorem box21998_8_gram0_right_eq : splitChild? row21998Orientation.signs box21998_8_gram0_run0 0 0 0 8 (116833522949415) true = box21998_8_gram0_right := by decide +kernel

def box21998_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_8_gram0_right.bind (run row21998Orientation.signs 21 0x71205021213032102153321021303210b253215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box21998_8_gram2_run0 : Option (Grid 12) := box21998_8_gram2_run0Rows.map Grid.ofRows
theorem box21998_8_gram2_run0_eq : (box21998_8_gram0_right.bind (run row21998Orientation.signs 21 0x71205021213032102153321021303210b253215321303210215321303210215321303210215321303210)) = box21998_8_gram2_run0 := by decide +kernel

theorem box21998_8_gram2_run : box21998_8_gram0_right.bind (run row21998Orientation.signs 21 0x71205021213032102153321021303210b253215321303210215321303210215321303210215321303210) = box21998_8_gram2_run0 :=
  box21998_8_gram2_run0_eq

def box21998_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram2_run0 0 0 2 8 (111787299014838) false).map Grid.toRows)
def box21998_8_gram2_left : Option (Grid 12) := box21998_8_gram2_leftRows.map Grid.ofRows
theorem box21998_8_gram2_left_eq : splitChild? row21998Orientation.signs box21998_8_gram2_run0 0 0 2 8 (111787299014838) false = box21998_8_gram2_left := by decide +kernel

def box21998_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram2_run0 0 0 2 8 (111787299014838) true).map Grid.toRows)
def box21998_8_gram2_right : Option (Grid 12) := box21998_8_gram2_rightRows.map Grid.ofRows
theorem box21998_8_gram2_right_eq : splitChild? row21998Orientation.signs box21998_8_gram2_run0 0 0 2 8 (111787299014838) true = box21998_8_gram2_right := by decide +kernel

theorem box21998_8_gram3_run : box21998_8_gram2_left.bind (run row21998Orientation.signs 0 0x0) = box21998_8_gram2_left :=
  run_from_zero row21998Orientation.signs 0 box21998_8_gram2_left

def box21998_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram2_left 0 0 0 8 (161973164625161) false).map Grid.toRows)
def box21998_8_gram3_left : Option (Grid 12) := box21998_8_gram3_leftRows.map Grid.ofRows
theorem box21998_8_gram3_left_eq : splitChild? row21998Orientation.signs box21998_8_gram2_left 0 0 0 8 (161973164625161) false = box21998_8_gram3_left := by decide +kernel

def box21998_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_8_gram2_left 0 0 0 8 (161973164625161) true).map Grid.toRows)
def box21998_8_gram3_right : Option (Grid 12) := box21998_8_gram3_rightRows.map Grid.ofRows
theorem box21998_8_gram3_right_eq : splitChild? row21998Orientation.signs box21998_8_gram2_left 0 0 0 8 (161973164625161) true = box21998_8_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
