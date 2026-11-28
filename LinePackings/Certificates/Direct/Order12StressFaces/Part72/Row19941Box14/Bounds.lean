module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (206373934487043, 206558652440509)))).map Grid.toRows)
def box19941_14_start : Option (Grid 12) := box19941_14_startRows.map Grid.ofRows
theorem box19941_14_start_eq : (some (angleStart row19941Pattern row19941Cuts (206373934487043, 206558652440509))) = box19941_14_start := by decide +kernel

def box19941_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_start.bind (run row19941Orientation.signs 29 0x21532130321021532130321021532130321021532130321021532130321021532130321021532130321021532130321021533251753121303210))).map Grid.toRows)
def box19941_14_gram0_run0 : Option (Grid 12) := box19941_14_gram0_run0Rows.map Grid.ofRows
theorem box19941_14_gram0_run0_eq : (box19941_14_start.bind (run row19941Orientation.signs 29 0x21532130321021532130321021532130321021532130321021532130321021532130321021532130321021532130321021533251753121303210)) = box19941_14_gram0_run0 := by decide +kernel

theorem box19941_14_gram0_run : box19941_14_start.bind (run row19941Orientation.signs 29 0x21532130321021532130321021532130321021532130321021532130321021532130321021532130321021532130321021533251753121303210) = box19941_14_gram0_run0 :=
  box19941_14_gram0_run0_eq

def box19941_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram0_run0 0 0 1 11 (113852626956644) false).map Grid.toRows)
def box19941_14_gram0_left : Option (Grid 12) := box19941_14_gram0_leftRows.map Grid.ofRows
theorem box19941_14_gram0_left_eq : splitChild? row19941Orientation.signs box19941_14_gram0_run0 0 0 1 11 (113852626956644) false = box19941_14_gram0_left := by decide +kernel

def box19941_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram0_run0 0 0 1 11 (113852626956644) true).map Grid.toRows)
def box19941_14_gram0_right : Option (Grid 12) := box19941_14_gram0_rightRows.map Grid.ofRows
theorem box19941_14_gram0_right_eq : splitChild? row19941Orientation.signs box19941_14_gram0_run0 0 0 1 11 (113852626956644) true = box19941_14_gram0_right := by decide +kernel

def box19941_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram0_left.bind (run row19941Orientation.signs 24 0x632082302130421032107253615321532130612032102153213032102153605275326032502121303210215321303210))).map Grid.toRows)
def box19941_14_gram1_run0 : Option (Grid 12) := box19941_14_gram1_run0Rows.map Grid.ofRows
theorem box19941_14_gram1_run0_eq : (box19941_14_gram0_left.bind (run row19941Orientation.signs 24 0x632082302130421032107253615321532130612032102153213032102153605275326032502121303210215321303210)) = box19941_14_gram1_run0 := by decide +kernel

theorem box19941_14_gram1_run : box19941_14_gram0_left.bind (run row19941Orientation.signs 24 0x632082302130421032107253615321532130612032102153213032102153605275326032502121303210215321303210) = box19941_14_gram1_run0 :=
  box19941_14_gram1_run0_eq

def box19941_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram1_run0 0 0 3 11 (-113852626956645) false).map Grid.toRows)
def box19941_14_gram1_left : Option (Grid 12) := box19941_14_gram1_leftRows.map Grid.ofRows
theorem box19941_14_gram1_left_eq : splitChild? row19941Orientation.signs box19941_14_gram1_run0 0 0 3 11 (-113852626956645) false = box19941_14_gram1_left := by decide +kernel

def box19941_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram1_run0 0 0 3 11 (-113852626956645) true).map Grid.toRows)
def box19941_14_gram1_right : Option (Grid 12) := box19941_14_gram1_rightRows.map Grid.ofRows
theorem box19941_14_gram1_right_eq : splitChild? row19941Orientation.signs box19941_14_gram1_run0 0 0 3 11 (-113852626956645) true = box19941_14_gram1_right := by decide +kernel

def box19941_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_14_gram2_run0 : Option (Grid 12) := box19941_14_gram2_run0Rows.map Grid.ofRows
theorem box19941_14_gram2_run0_eq : (box19941_14_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_14_gram2_run0 := by decide +kernel

theorem box19941_14_gram2_run : box19941_14_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_14_gram2_run0 :=
  box19941_14_gram2_run0_eq

def box19941_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram2_run0 0 0 4 11 (113852626956644) false).map Grid.toRows)
def box19941_14_gram2_left : Option (Grid 12) := box19941_14_gram2_leftRows.map Grid.ofRows
theorem box19941_14_gram2_left_eq : splitChild? row19941Orientation.signs box19941_14_gram2_run0 0 0 4 11 (113852626956644) false = box19941_14_gram2_left := by decide +kernel

def box19941_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram2_run0 0 0 4 11 (113852626956644) true).map Grid.toRows)
def box19941_14_gram2_right : Option (Grid 12) := box19941_14_gram2_rightRows.map Grid.ofRows
theorem box19941_14_gram2_right_eq : splitChild? row19941Orientation.signs box19941_14_gram2_run0 0 0 4 11 (113852626956644) true = box19941_14_gram2_right := by decide +kernel

theorem box19941_14_gram3_run : box19941_14_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram2_left

def box19941_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram2_left 0 0 1 11 (67499614214712) false).map Grid.toRows)
def box19941_14_gram3_left : Option (Grid 12) := box19941_14_gram3_leftRows.map Grid.ofRows
theorem box19941_14_gram3_left_eq : splitChild? row19941Orientation.signs box19941_14_gram2_left 0 0 1 11 (67499614214712) false = box19941_14_gram3_left := by decide +kernel

def box19941_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram2_left 0 0 1 11 (67499614214712) true).map Grid.toRows)
def box19941_14_gram3_right : Option (Grid 12) := box19941_14_gram3_rightRows.map Grid.ofRows
theorem box19941_14_gram3_right_eq : splitChild? row19941Orientation.signs box19941_14_gram2_left 0 0 1 11 (67499614214712) true = box19941_14_gram3_right := by decide +kernel

theorem box19941_14_gram4_run : box19941_14_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram3_left

def box19941_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram3_left 0 0 3 11 (-160205639698577) false).map Grid.toRows)
def box19941_14_gram4_left : Option (Grid 12) := box19941_14_gram4_leftRows.map Grid.ofRows
theorem box19941_14_gram4_left_eq : splitChild? row19941Orientation.signs box19941_14_gram3_left 0 0 3 11 (-160205639698577) false = box19941_14_gram4_left := by decide +kernel

def box19941_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram3_left 0 0 3 11 (-160205639698577) true).map Grid.toRows)
def box19941_14_gram4_right : Option (Grid 12) := box19941_14_gram4_rightRows.map Grid.ofRows
theorem box19941_14_gram4_right_eq : splitChild? row19941Orientation.signs box19941_14_gram3_left 0 0 3 11 (-160205639698577) true = box19941_14_gram4_right := by decide +kernel

theorem box19941_14_gram10_run : box19941_14_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram4_right

def box19941_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram4_right 0 0 4 11 (67499614214712) false).map Grid.toRows)
def box19941_14_gram10_left : Option (Grid 12) := box19941_14_gram10_leftRows.map Grid.ofRows
theorem box19941_14_gram10_left_eq : splitChild? row19941Orientation.signs box19941_14_gram4_right 0 0 4 11 (67499614214712) false = box19941_14_gram10_left := by decide +kernel

def box19941_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram4_right 0 0 4 11 (67499614214712) true).map Grid.toRows)
def box19941_14_gram10_right : Option (Grid 12) := box19941_14_gram10_rightRows.map Grid.ofRows
theorem box19941_14_gram10_right_eq : splitChild? row19941Orientation.signs box19941_14_gram4_right 0 0 4 11 (67499614214712) true = box19941_14_gram10_right := by decide +kernel

theorem box19941_14_gram11_run : box19941_14_gram10_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram10_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram10_left

def box19941_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram10_left 0 0 1 11 (44323107843746) false).map Grid.toRows)
def box19941_14_gram11_left : Option (Grid 12) := box19941_14_gram11_leftRows.map Grid.ofRows
theorem box19941_14_gram11_left_eq : splitChild? row19941Orientation.signs box19941_14_gram10_left 0 0 1 11 (44323107843746) false = box19941_14_gram11_left := by decide +kernel

def box19941_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram10_left 0 0 1 11 (44323107843746) true).map Grid.toRows)
def box19941_14_gram11_right : Option (Grid 12) := box19941_14_gram11_rightRows.map Grid.ofRows
theorem box19941_14_gram11_right_eq : splitChild? row19941Orientation.signs box19941_14_gram10_left 0 0 1 11 (44323107843746) true = box19941_14_gram11_right := by decide +kernel

def box19941_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_14_gram89_run0 : Option (Grid 12) := box19941_14_gram89_run0Rows.map Grid.ofRows
theorem box19941_14_gram89_run0_eq : (box19941_14_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_14_gram89_run0 := by decide +kernel

theorem box19941_14_gram89_run : box19941_14_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_14_gram89_run0 :=
  box19941_14_gram89_run0_eq

def box19941_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram89_run0 0 0 4 11 (67499614214712) false).map Grid.toRows)
def box19941_14_gram89_left : Option (Grid 12) := box19941_14_gram89_leftRows.map Grid.ofRows
theorem box19941_14_gram89_left_eq : splitChild? row19941Orientation.signs box19941_14_gram89_run0 0 0 4 11 (67499614214712) false = box19941_14_gram89_left := by decide +kernel

def box19941_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram89_run0 0 0 4 11 (67499614214712) true).map Grid.toRows)
def box19941_14_gram89_right : Option (Grid 12) := box19941_14_gram89_rightRows.map Grid.ofRows
theorem box19941_14_gram89_right_eq : splitChild? row19941Orientation.signs box19941_14_gram89_run0 0 0 4 11 (67499614214712) true = box19941_14_gram89_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
