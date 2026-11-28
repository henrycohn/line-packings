module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_16_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (206743370393976, 206928088347442)))).map Grid.toRows)
def box19941_16_start : Option (Grid 12) := box19941_16_startRows.map Grid.ofRows
theorem box19941_16_start_eq : (some (angleStart row19941Pattern row19941Cuts (206743370393976, 206928088347442))) = box19941_16_start := by decide +kernel

def box19941_16_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_start.bind (run row19941Orientation.signs 19 0x2130321021533210213032102153213032102153213032102153213032102153753121303210))).map Grid.toRows)
def box19941_16_gram0_run0 : Option (Grid 12) := box19941_16_gram0_run0Rows.map Grid.ofRows
theorem box19941_16_gram0_run0_eq : (box19941_16_start.bind (run row19941Orientation.signs 19 0x2130321021533210213032102153213032102153213032102153213032102153753121303210)) = box19941_16_gram0_run0 := by decide +kernel

theorem box19941_16_gram0_run : box19941_16_start.bind (run row19941Orientation.signs 19 0x2130321021533210213032102153213032102153213032102153213032102153753121303210) = box19941_16_gram0_run0 :=
  box19941_16_gram0_run0_eq

def box19941_16_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram0_run0 0 0 1 11 (114579561372767) false).map Grid.toRows)
def box19941_16_gram0_left : Option (Grid 12) := box19941_16_gram0_leftRows.map Grid.ofRows
theorem box19941_16_gram0_left_eq : splitChild? row19941Orientation.signs box19941_16_gram0_run0 0 0 1 11 (114579561372767) false = box19941_16_gram0_left := by decide +kernel

def box19941_16_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram0_run0 0 0 1 11 (114579561372767) true).map Grid.toRows)
def box19941_16_gram0_right : Option (Grid 12) := box19941_16_gram0_rightRows.map Grid.ofRows
theorem box19941_16_gram0_right_eq : splitChild? row19941Orientation.signs box19941_16_gram0_run0 0 0 1 11 (114579561372767) true = box19941_16_gram0_right := by decide +kernel

def box19941_16_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram0_left.bind (run row19941Orientation.signs 25 0x6120421072536153605260325021823021303210215321306320321021532130321021536052502121303210215321303210))).map Grid.toRows)
def box19941_16_gram1_run0 : Option (Grid 12) := box19941_16_gram1_run0Rows.map Grid.ofRows
theorem box19941_16_gram1_run0_eq : (box19941_16_gram0_left.bind (run row19941Orientation.signs 25 0x6120421072536153605260325021823021303210215321306320321021532130321021536052502121303210215321303210)) = box19941_16_gram1_run0 := by decide +kernel

theorem box19941_16_gram1_run : box19941_16_gram0_left.bind (run row19941Orientation.signs 25 0x6120421072536153605260325021823021303210215321306320321021532130321021536052502121303210215321303210) = box19941_16_gram1_run0 :=
  box19941_16_gram1_run0_eq

def box19941_16_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram1_run0 0 0 3 11 (-114579561372767) false).map Grid.toRows)
def box19941_16_gram1_left : Option (Grid 12) := box19941_16_gram1_leftRows.map Grid.ofRows
theorem box19941_16_gram1_left_eq : splitChild? row19941Orientation.signs box19941_16_gram1_run0 0 0 3 11 (-114579561372767) false = box19941_16_gram1_left := by decide +kernel

def box19941_16_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram1_run0 0 0 3 11 (-114579561372767) true).map Grid.toRows)
def box19941_16_gram1_right : Option (Grid 12) := box19941_16_gram1_rightRows.map Grid.ofRows
theorem box19941_16_gram1_right_eq : splitChild? row19941Orientation.signs box19941_16_gram1_run0 0 0 3 11 (-114579561372767) true = box19941_16_gram1_right := by decide +kernel

def box19941_16_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_16_gram2_run0 : Option (Grid 12) := box19941_16_gram2_run0Rows.map Grid.ofRows
theorem box19941_16_gram2_run0_eq : (box19941_16_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_16_gram2_run0 := by decide +kernel

theorem box19941_16_gram2_run : box19941_16_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_16_gram2_run0 :=
  box19941_16_gram2_run0_eq

def box19941_16_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram2_run0 0 0 4 11 (114579561372767) false).map Grid.toRows)
def box19941_16_gram2_left : Option (Grid 12) := box19941_16_gram2_leftRows.map Grid.ofRows
theorem box19941_16_gram2_left_eq : splitChild? row19941Orientation.signs box19941_16_gram2_run0 0 0 4 11 (114579561372767) false = box19941_16_gram2_left := by decide +kernel

def box19941_16_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram2_run0 0 0 4 11 (114579561372767) true).map Grid.toRows)
def box19941_16_gram2_right : Option (Grid 12) := box19941_16_gram2_rightRows.map Grid.ofRows
theorem box19941_16_gram2_right_eq : splitChild? row19941Orientation.signs box19941_16_gram2_run0 0 0 4 11 (114579561372767) true = box19941_16_gram2_right := by decide +kernel

theorem box19941_16_gram3_run : box19941_16_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram2_left

def box19941_16_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram2_left 0 0 1 11 (68405297885429) false).map Grid.toRows)
def box19941_16_gram3_left : Option (Grid 12) := box19941_16_gram3_leftRows.map Grid.ofRows
theorem box19941_16_gram3_left_eq : splitChild? row19941Orientation.signs box19941_16_gram2_left 0 0 1 11 (68405297885429) false = box19941_16_gram3_left := by decide +kernel

def box19941_16_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram2_left 0 0 1 11 (68405297885429) true).map Grid.toRows)
def box19941_16_gram3_right : Option (Grid 12) := box19941_16_gram3_rightRows.map Grid.ofRows
theorem box19941_16_gram3_right_eq : splitChild? row19941Orientation.signs box19941_16_gram2_left 0 0 1 11 (68405297885429) true = box19941_16_gram3_right := by decide +kernel

def box19941_16_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram3_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_16_gram4_run0 : Option (Grid 12) := box19941_16_gram4_run0Rows.map Grid.ofRows
theorem box19941_16_gram4_run0_eq : (box19941_16_gram3_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_16_gram4_run0 := by decide +kernel

theorem box19941_16_gram4_run : box19941_16_gram3_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_16_gram4_run0 :=
  box19941_16_gram4_run0_eq

def box19941_16_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram4_run0 0 0 3 11 (-160753824860105) false).map Grid.toRows)
def box19941_16_gram4_left : Option (Grid 12) := box19941_16_gram4_leftRows.map Grid.ofRows
theorem box19941_16_gram4_left_eq : splitChild? row19941Orientation.signs box19941_16_gram4_run0 0 0 3 11 (-160753824860105) false = box19941_16_gram4_left := by decide +kernel

def box19941_16_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram4_run0 0 0 3 11 (-160753824860105) true).map Grid.toRows)
def box19941_16_gram4_right : Option (Grid 12) := box19941_16_gram4_rightRows.map Grid.ofRows
theorem box19941_16_gram4_right_eq : splitChild? row19941Orientation.signs box19941_16_gram4_run0 0 0 3 11 (-160753824860105) true = box19941_16_gram4_right := by decide +kernel

theorem box19941_16_gram10_run : box19941_16_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram4_right

def box19941_16_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram4_right 0 0 4 11 (68405297885429) false).map Grid.toRows)
def box19941_16_gram10_left : Option (Grid 12) := box19941_16_gram10_leftRows.map Grid.ofRows
theorem box19941_16_gram10_left_eq : splitChild? row19941Orientation.signs box19941_16_gram4_right 0 0 4 11 (68405297885429) false = box19941_16_gram10_left := by decide +kernel

def box19941_16_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram4_right 0 0 4 11 (68405297885429) true).map Grid.toRows)
def box19941_16_gram10_right : Option (Grid 12) := box19941_16_gram10_rightRows.map Grid.ofRows
theorem box19941_16_gram10_right_eq : splitChild? row19941Orientation.signs box19941_16_gram4_right 0 0 4 11 (68405297885429) true = box19941_16_gram10_right := by decide +kernel

theorem box19941_16_gram11_run : box19941_16_gram10_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram10_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram10_left

def box19941_16_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram10_left 0 0 3 11 (-137666693116436) false).map Grid.toRows)
def box19941_16_gram11_left : Option (Grid 12) := box19941_16_gram11_leftRows.map Grid.ofRows
theorem box19941_16_gram11_left_eq : splitChild? row19941Orientation.signs box19941_16_gram10_left 0 0 3 11 (-137666693116436) false = box19941_16_gram11_left := by decide +kernel

def box19941_16_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram10_left 0 0 3 11 (-137666693116436) true).map Grid.toRows)
def box19941_16_gram11_right : Option (Grid 12) := box19941_16_gram11_rightRows.map Grid.ofRows
theorem box19941_16_gram11_right_eq : splitChild? row19941Orientation.signs box19941_16_gram10_left 0 0 3 11 (-137666693116436) true = box19941_16_gram11_right := by decide +kernel

theorem box19941_16_gram39_run : box19941_16_gram11_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram11_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram11_right

def box19941_16_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram11_right 0 0 1 11 (45318166141760) false).map Grid.toRows)
def box19941_16_gram39_left : Option (Grid 12) := box19941_16_gram39_leftRows.map Grid.ofRows
theorem box19941_16_gram39_left_eq : splitChild? row19941Orientation.signs box19941_16_gram11_right 0 0 1 11 (45318166141760) false = box19941_16_gram39_left := by decide +kernel

def box19941_16_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram11_right 0 0 1 11 (45318166141760) true).map Grid.toRows)
def box19941_16_gram39_right : Option (Grid 12) := box19941_16_gram39_rightRows.map Grid.ofRows
theorem box19941_16_gram39_right_eq : splitChild? row19941Orientation.signs box19941_16_gram11_right 0 0 1 11 (45318166141760) true = box19941_16_gram39_right := by decide +kernel

def box19941_16_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_16_gram157_run0 : Option (Grid 12) := box19941_16_gram157_run0Rows.map Grid.ofRows
theorem box19941_16_gram157_run0_eq : (box19941_16_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_16_gram157_run0 := by decide +kernel

theorem box19941_16_gram157_run : box19941_16_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_16_gram157_run0 :=
  box19941_16_gram157_run0_eq

def box19941_16_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram157_run0 0 0 4 11 (114579561372767) false).map Grid.toRows)
def box19941_16_gram157_left : Option (Grid 12) := box19941_16_gram157_leftRows.map Grid.ofRows
theorem box19941_16_gram157_left_eq : splitChild? row19941Orientation.signs box19941_16_gram157_run0 0 0 4 11 (114579561372767) false = box19941_16_gram157_left := by decide +kernel

def box19941_16_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram157_run0 0 0 4 11 (114579561372767) true).map Grid.toRows)
def box19941_16_gram157_right : Option (Grid 12) := box19941_16_gram157_rightRows.map Grid.ofRows
theorem box19941_16_gram157_right_eq : splitChild? row19941Orientation.signs box19941_16_gram157_run0 0 0 4 11 (114579561372767) true = box19941_16_gram157_right := by decide +kernel

theorem box19941_16_gram158_run : box19941_16_gram157_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram157_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram157_left

def box19941_16_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram157_left 0 0 1 11 (68405297885429) false).map Grid.toRows)
def box19941_16_gram158_left : Option (Grid 12) := box19941_16_gram158_leftRows.map Grid.ofRows
theorem box19941_16_gram158_left_eq : splitChild? row19941Orientation.signs box19941_16_gram157_left 0 0 1 11 (68405297885429) false = box19941_16_gram158_left := by decide +kernel

def box19941_16_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram157_left 0 0 1 11 (68405297885429) true).map Grid.toRows)
def box19941_16_gram158_right : Option (Grid 12) := box19941_16_gram158_rightRows.map Grid.ofRows
theorem box19941_16_gram158_right_eq : splitChild? row19941Orientation.signs box19941_16_gram157_left 0 0 1 11 (68405297885429) true = box19941_16_gram158_right := by decide +kernel

theorem box19941_16_gram182_run : box19941_16_gram158_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram158_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram158_right

def box19941_16_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram158_right 0 0 3 11 (-68405297885430) false).map Grid.toRows)
def box19941_16_gram182_left : Option (Grid 12) := box19941_16_gram182_leftRows.map Grid.ofRows
theorem box19941_16_gram182_left_eq : splitChild? row19941Orientation.signs box19941_16_gram158_right 0 0 3 11 (-68405297885430) false = box19941_16_gram182_left := by decide +kernel

def box19941_16_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram158_right 0 0 3 11 (-68405297885430) true).map Grid.toRows)
def box19941_16_gram182_right : Option (Grid 12) := box19941_16_gram182_rightRows.map Grid.ofRows
theorem box19941_16_gram182_right_eq : splitChild? row19941Orientation.signs box19941_16_gram158_right 0 0 3 11 (-68405297885430) true = box19941_16_gram182_right := by decide +kernel

theorem box19941_16_gram183_run : box19941_16_gram182_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram182_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram182_left

def box19941_16_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram182_left 0 0 4 11 (68405297885429) false).map Grid.toRows)
def box19941_16_gram183_left : Option (Grid 12) := box19941_16_gram183_leftRows.map Grid.ofRows
theorem box19941_16_gram183_left_eq : splitChild? row19941Orientation.signs box19941_16_gram182_left 0 0 4 11 (68405297885429) false = box19941_16_gram183_left := by decide +kernel

def box19941_16_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram182_left 0 0 4 11 (68405297885429) true).map Grid.toRows)
def box19941_16_gram183_right : Option (Grid 12) := box19941_16_gram183_rightRows.map Grid.ofRows
theorem box19941_16_gram183_right_eq : splitChild? row19941Orientation.signs box19941_16_gram182_left 0 0 4 11 (68405297885429) true = box19941_16_gram183_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
