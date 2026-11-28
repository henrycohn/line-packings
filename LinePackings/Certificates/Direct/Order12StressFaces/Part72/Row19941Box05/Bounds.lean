module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (204711472905845, 204896190859312)))).map Grid.toRows)
def box19941_5_start : Option (Grid 12) := box19941_5_startRows.map Grid.ofRows
theorem box19941_5_start_eq : (some (angleStart row19941Pattern row19941Cuts (204711472905845, 204896190859312))) = box19941_5_start := by decide +kernel

def box19941_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_start.bind (run row19941Orientation.signs 25 0x6571612060526032502121303210615321532130321021532130321021532130321021532130321021533251753121303210))).map Grid.toRows)
def box19941_5_gram0_run0 : Option (Grid 12) := box19941_5_gram0_run0Rows.map Grid.ofRows
theorem box19941_5_gram0_run0_eq : (box19941_5_start.bind (run row19941Orientation.signs 25 0x6571612060526032502121303210615321532130321021532130321021532130321021532130321021533251753121303210)) = box19941_5_gram0_run0 := by decide +kernel

theorem box19941_5_gram0_run : box19941_5_start.bind (run row19941Orientation.signs 25 0x6571612060526032502121303210615321532130321021532130321021532130321021532130321021533251753121303210) = box19941_5_gram0_run0 :=
  box19941_5_gram0_run0_eq

def box19941_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram0_run0 0 0 1 11 (110593422978630) false).map Grid.toRows)
def box19941_5_gram0_left : Option (Grid 12) := box19941_5_gram0_leftRows.map Grid.ofRows
theorem box19941_5_gram0_left_eq : splitChild? row19941Orientation.signs box19941_5_gram0_run0 0 0 1 11 (110593422978630) false = box19941_5_gram0_left := by decide +kernel

def box19941_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram0_run0 0 0 1 11 (110593422978630) true).map Grid.toRows)
def box19941_5_gram0_right : Option (Grid 12) := box19941_5_gram0_rightRows.map Grid.ofRows
theorem box19941_5_gram0_right_eq : splitChild? row19941Orientation.signs box19941_5_gram0_run0 0 0 1 11 (110593422978630) true = box19941_5_gram0_right := by decide +kernel

def box19941_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram0_left.bind (run row19941Orientation.signs 23 0x65326320605275326032502182302130321021532130421032107253215321303210215321303210215321303210))).map Grid.toRows)
def box19941_5_gram1_run0 : Option (Grid 12) := box19941_5_gram1_run0Rows.map Grid.ofRows
theorem box19941_5_gram1_run0_eq : (box19941_5_gram0_left.bind (run row19941Orientation.signs 23 0x65326320605275326032502182302130321021532130421032107253215321303210215321303210215321303210)) = box19941_5_gram1_run0 := by decide +kernel

theorem box19941_5_gram1_run : box19941_5_gram0_left.bind (run row19941Orientation.signs 23 0x65326320605275326032502182302130321021532130421032107253215321303210215321303210215321303210) = box19941_5_gram1_run0 :=
  box19941_5_gram1_run0_eq

def box19941_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram1_run0 0 0 3 11 (-110593422978630) false).map Grid.toRows)
def box19941_5_gram1_left : Option (Grid 12) := box19941_5_gram1_leftRows.map Grid.ofRows
theorem box19941_5_gram1_left_eq : splitChild? row19941Orientation.signs box19941_5_gram1_run0 0 0 3 11 (-110593422978630) false = box19941_5_gram1_left := by decide +kernel

def box19941_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram1_run0 0 0 3 11 (-110593422978630) true).map Grid.toRows)
def box19941_5_gram1_right : Option (Grid 12) := box19941_5_gram1_rightRows.map Grid.ofRows
theorem box19941_5_gram1_right_eq : splitChild? row19941Orientation.signs box19941_5_gram1_run0 0 0 3 11 (-110593422978630) true = box19941_5_gram1_right := by decide +kernel

def box19941_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_5_gram2_run0 : Option (Grid 12) := box19941_5_gram2_run0Rows.map Grid.ofRows
theorem box19941_5_gram2_run0_eq : (box19941_5_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_5_gram2_run0 := by decide +kernel

theorem box19941_5_gram2_run : box19941_5_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_5_gram2_run0 :=
  box19941_5_gram2_run0_eq

def box19941_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram2_run0 0 0 4 11 (110593422978630) false).map Grid.toRows)
def box19941_5_gram2_left : Option (Grid 12) := box19941_5_gram2_leftRows.map Grid.ofRows
theorem box19941_5_gram2_left_eq : splitChild? row19941Orientation.signs box19941_5_gram2_run0 0 0 4 11 (110593422978630) false = box19941_5_gram2_left := by decide +kernel

def box19941_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram2_run0 0 0 4 11 (110593422978630) true).map Grid.toRows)
def box19941_5_gram2_right : Option (Grid 12) := box19941_5_gram2_rightRows.map Grid.ofRows
theorem box19941_5_gram2_right_eq : splitChild? row19941Orientation.signs box19941_5_gram2_run0 0 0 4 11 (110593422978630) true = box19941_5_gram2_right := by decide +kernel

theorem box19941_5_gram3_run : box19941_5_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram2_left

def box19941_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram2_left 0 0 1 11 (63442039038289) false).map Grid.toRows)
def box19941_5_gram3_left : Option (Grid 12) := box19941_5_gram3_leftRows.map Grid.ofRows
theorem box19941_5_gram3_left_eq : splitChild? row19941Orientation.signs box19941_5_gram2_left 0 0 1 11 (63442039038289) false = box19941_5_gram3_left := by decide +kernel

def box19941_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram2_left 0 0 1 11 (63442039038289) true).map Grid.toRows)
def box19941_5_gram3_right : Option (Grid 12) := box19941_5_gram3_rightRows.map Grid.ofRows
theorem box19941_5_gram3_right_eq : splitChild? row19941Orientation.signs box19941_5_gram2_left 0 0 1 11 (63442039038289) true = box19941_5_gram3_right := by decide +kernel

theorem box19941_5_gram4_run : box19941_5_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram3_left

def box19941_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram3_left 0 0 3 11 (-157744806918971) false).map Grid.toRows)
def box19941_5_gram4_left : Option (Grid 12) := box19941_5_gram4_leftRows.map Grid.ofRows
theorem box19941_5_gram4_left_eq : splitChild? row19941Orientation.signs box19941_5_gram3_left 0 0 3 11 (-157744806918971) false = box19941_5_gram4_left := by decide +kernel

def box19941_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram3_left 0 0 3 11 (-157744806918971) true).map Grid.toRows)
def box19941_5_gram4_right : Option (Grid 12) := box19941_5_gram4_rightRows.map Grid.ofRows
theorem box19941_5_gram4_right_eq : splitChild? row19941Orientation.signs box19941_5_gram3_left 0 0 3 11 (-157744806918971) true = box19941_5_gram4_right := by decide +kernel

theorem box19941_5_gram18_run : box19941_5_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_5_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_5_gram4_right

def box19941_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram4_right 0 0 4 11 (63442039038289) false).map Grid.toRows)
def box19941_5_gram18_left : Option (Grid 12) := box19941_5_gram18_leftRows.map Grid.ofRows
theorem box19941_5_gram18_left_eq : splitChild? row19941Orientation.signs box19941_5_gram4_right 0 0 4 11 (63442039038289) false = box19941_5_gram18_left := by decide +kernel

def box19941_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram4_right 0 0 4 11 (63442039038289) true).map Grid.toRows)
def box19941_5_gram18_right : Option (Grid 12) := box19941_5_gram18_rightRows.map Grid.ofRows
theorem box19941_5_gram18_right_eq : splitChild? row19941Orientation.signs box19941_5_gram4_right 0 0 4 11 (63442039038289) true = box19941_5_gram18_right := by decide +kernel

def box19941_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_5_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_5_gram67_run0 : Option (Grid 12) := box19941_5_gram67_run0Rows.map Grid.ofRows
theorem box19941_5_gram67_run0_eq : (box19941_5_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_5_gram67_run0 := by decide +kernel

theorem box19941_5_gram67_run : box19941_5_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_5_gram67_run0 :=
  box19941_5_gram67_run0_eq

def box19941_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram67_run0 0 0 4 11 (63442039038289) false).map Grid.toRows)
def box19941_5_gram67_left : Option (Grid 12) := box19941_5_gram67_leftRows.map Grid.ofRows
theorem box19941_5_gram67_left_eq : splitChild? row19941Orientation.signs box19941_5_gram67_run0 0 0 4 11 (63442039038289) false = box19941_5_gram67_left := by decide +kernel

def box19941_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_5_gram67_run0 0 0 4 11 (63442039038289) true).map Grid.toRows)
def box19941_5_gram67_right : Option (Grid 12) := box19941_5_gram67_rightRows.map Grid.ofRows
theorem box19941_5_gram67_right_eq : splitChild? row19941Orientation.signs box19941_5_gram67_run0 0 0 4 11 (63442039038289) true = box19941_5_gram67_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
