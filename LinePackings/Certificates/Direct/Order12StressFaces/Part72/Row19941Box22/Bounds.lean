module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_22_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (207851678114774, 208036396068240)))).map Grid.toRows)
def box19941_22_start : Option (Grid 12) := box19941_22_startRows.map Grid.ofRows
theorem box19941_22_start_eq : (some (angleStart row19941Pattern row19941Cuts (207851678114774, 208036396068240))) = box19941_22_start := by decide +kernel

def box19941_22_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_start.bind (run row19941Orientation.signs 13 0x2130321021532130321021532130321021534371753121303210))).map Grid.toRows)
def box19941_22_gram0_run0 : Option (Grid 12) := box19941_22_gram0_run0Rows.map Grid.ofRows
theorem box19941_22_gram0_run0_eq : (box19941_22_start.bind (run row19941Orientation.signs 13 0x2130321021532130321021532130321021534371753121303210)) = box19941_22_gram0_run0 := by decide +kernel

theorem box19941_22_gram0_run : box19941_22_start.bind (run row19941Orientation.signs 13 0x2130321021532130321021532130321021534371753121303210) = box19941_22_gram0_run0 :=
  box19941_22_gram0_run0_eq

def box19941_22_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram0_run0 0 0 1 11 (116766183236669) false).map Grid.toRows)
def box19941_22_gram0_left : Option (Grid 12) := box19941_22_gram0_leftRows.map Grid.ofRows
theorem box19941_22_gram0_left_eq : splitChild? row19941Orientation.signs box19941_22_gram0_run0 0 0 1 11 (116766183236669) false = box19941_22_gram0_left := by decide +kernel

def box19941_22_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram0_run0 0 0 1 11 (116766183236669) true).map Grid.toRows)
def box19941_22_gram0_right : Option (Grid 12) := box19941_22_gram0_rightRows.map Grid.ofRows
theorem box19941_22_gram0_right_eq : splitChild? row19941Orientation.signs box19941_22_gram0_run0 0 0 1 11 (116766183236669) true = box19941_22_gram0_right := by decide +kernel

def box19941_22_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram0_left.bind (run row19941Orientation.signs 27 0x657121306320612032107253615321536052753260325021823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box19941_22_gram1_run0 : Option (Grid 12) := box19941_22_gram1_run0Rows.map Grid.ofRows
theorem box19941_22_gram1_run0_eq : (box19941_22_gram0_left.bind (run row19941Orientation.signs 27 0x657121306320612032107253615321536052753260325021823021303210215321303210215321303210215321303210215321303210)) = box19941_22_gram1_run0 := by decide +kernel

theorem box19941_22_gram1_run : box19941_22_gram0_left.bind (run row19941Orientation.signs 27 0x657121306320612032107253615321536052753260325021823021303210215321303210215321303210215321303210215321303210) = box19941_22_gram1_run0 :=
  box19941_22_gram1_run0_eq

def box19941_22_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram1_run0 0 0 3 11 (-116766183236669) false).map Grid.toRows)
def box19941_22_gram1_left : Option (Grid 12) := box19941_22_gram1_leftRows.map Grid.ofRows
theorem box19941_22_gram1_left_eq : splitChild? row19941Orientation.signs box19941_22_gram1_run0 0 0 3 11 (-116766183236669) false = box19941_22_gram1_left := by decide +kernel

def box19941_22_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram1_run0 0 0 3 11 (-116766183236669) true).map Grid.toRows)
def box19941_22_gram1_right : Option (Grid 12) := box19941_22_gram1_rightRows.map Grid.ofRows
theorem box19941_22_gram1_right_eq : splitChild? row19941Orientation.signs box19941_22_gram1_run0 0 0 3 11 (-116766183236669) true = box19941_22_gram1_right := by decide +kernel

def box19941_22_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_22_gram2_run0 : Option (Grid 12) := box19941_22_gram2_run0Rows.map Grid.ofRows
theorem box19941_22_gram2_run0_eq : (box19941_22_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_22_gram2_run0 := by decide +kernel

theorem box19941_22_gram2_run : box19941_22_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_22_gram2_run0 :=
  box19941_22_gram2_run0_eq

def box19941_22_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram2_run0 0 0 4 11 (116766183236669) false).map Grid.toRows)
def box19941_22_gram2_left : Option (Grid 12) := box19941_22_gram2_leftRows.map Grid.ofRows
theorem box19941_22_gram2_left_eq : splitChild? row19941Orientation.signs box19941_22_gram2_run0 0 0 4 11 (116766183236669) false = box19941_22_gram2_left := by decide +kernel

def box19941_22_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram2_run0 0 0 4 11 (116766183236669) true).map Grid.toRows)
def box19941_22_gram2_right : Option (Grid 12) := box19941_22_gram2_rightRows.map Grid.ofRows
theorem box19941_22_gram2_right_eq : splitChild? row19941Orientation.signs box19941_22_gram2_run0 0 0 4 11 (116766183236669) true = box19941_22_gram2_right := by decide +kernel

theorem box19941_22_gram3_run : box19941_22_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram2_left

def box19941_22_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram2_left 0 0 1 11 (71131076820883) false).map Grid.toRows)
def box19941_22_gram3_left : Option (Grid 12) := box19941_22_gram3_leftRows.map Grid.ofRows
theorem box19941_22_gram3_left_eq : splitChild? row19941Orientation.signs box19941_22_gram2_left 0 0 1 11 (71131076820883) false = box19941_22_gram3_left := by decide +kernel

def box19941_22_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram2_left 0 0 1 11 (71131076820883) true).map Grid.toRows)
def box19941_22_gram3_right : Option (Grid 12) := box19941_22_gram3_rightRows.map Grid.ofRows
theorem box19941_22_gram3_right_eq : splitChild? row19941Orientation.signs box19941_22_gram2_left 0 0 1 11 (71131076820883) true = box19941_22_gram3_right := by decide +kernel

theorem box19941_22_gram4_run : box19941_22_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram3_left

def box19941_22_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram3_left 0 0 3 11 (-162401289652455) false).map Grid.toRows)
def box19941_22_gram4_left : Option (Grid 12) := box19941_22_gram4_leftRows.map Grid.ofRows
theorem box19941_22_gram4_left_eq : splitChild? row19941Orientation.signs box19941_22_gram3_left 0 0 3 11 (-162401289652455) false = box19941_22_gram4_left := by decide +kernel

def box19941_22_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram3_left 0 0 3 11 (-162401289652455) true).map Grid.toRows)
def box19941_22_gram4_right : Option (Grid 12) := box19941_22_gram4_rightRows.map Grid.ofRows
theorem box19941_22_gram4_right_eq : splitChild? row19941Orientation.signs box19941_22_gram3_left 0 0 3 11 (-162401289652455) true = box19941_22_gram4_right := by decide +kernel

theorem box19941_22_gram10_run : box19941_22_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram4_right

def box19941_22_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram4_right 0 0 4 11 (71131076820883) false).map Grid.toRows)
def box19941_22_gram10_left : Option (Grid 12) := box19941_22_gram10_leftRows.map Grid.ofRows
theorem box19941_22_gram10_left_eq : splitChild? row19941Orientation.signs box19941_22_gram4_right 0 0 4 11 (71131076820883) false = box19941_22_gram10_left := by decide +kernel

def box19941_22_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram4_right 0 0 4 11 (71131076820883) true).map Grid.toRows)
def box19941_22_gram10_right : Option (Grid 12) := box19941_22_gram10_rightRows.map Grid.ofRows
theorem box19941_22_gram10_right_eq : splitChild? row19941Orientation.signs box19941_22_gram4_right 0 0 4 11 (71131076820883) true = box19941_22_gram10_right := by decide +kernel

def box19941_22_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram10_left.bind (run row19941Orientation.signs 1 0x4251))).map Grid.toRows)
def box19941_22_gram11_run0 : Option (Grid 12) := box19941_22_gram11_run0Rows.map Grid.ofRows
theorem box19941_22_gram11_run0_eq : (box19941_22_gram10_left.bind (run row19941Orientation.signs 1 0x4251)) = box19941_22_gram11_run0 := by decide +kernel

theorem box19941_22_gram11_run : box19941_22_gram10_left.bind (run row19941Orientation.signs 1 0x4251) = box19941_22_gram11_run0 :=
  box19941_22_gram11_run0_eq

def box19941_22_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram11_run0 0 0 3 11 (-139583736444562) false).map Grid.toRows)
def box19941_22_gram11_left : Option (Grid 12) := box19941_22_gram11_leftRows.map Grid.ofRows
theorem box19941_22_gram11_left_eq : splitChild? row19941Orientation.signs box19941_22_gram11_run0 0 0 3 11 (-139583736444562) false = box19941_22_gram11_left := by decide +kernel

def box19941_22_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram11_run0 0 0 3 11 (-139583736444562) true).map Grid.toRows)
def box19941_22_gram11_right : Option (Grid 12) := box19941_22_gram11_rightRows.map Grid.ofRows
theorem box19941_22_gram11_right_eq : splitChild? row19941Orientation.signs box19941_22_gram11_run0 0 0 3 11 (-139583736444562) true = box19941_22_gram11_right := by decide +kernel

def box19941_22_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram11_left.bind (run row19941Orientation.signs 3 0x817393b887b3))).map Grid.toRows)
def box19941_22_gram12_run0 : Option (Grid 12) := box19941_22_gram12_run0Rows.map Grid.ofRows
theorem box19941_22_gram12_run0_eq : (box19941_22_gram11_left.bind (run row19941Orientation.signs 3 0x817393b887b3)) = box19941_22_gram12_run0 := by decide +kernel

theorem box19941_22_gram12_run : box19941_22_gram11_left.bind (run row19941Orientation.signs 3 0x817393b887b3) = box19941_22_gram12_run0 :=
  box19941_22_gram12_run0_eq

def box19941_22_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram12_run0 0 0 1 11 (48313523612990) false).map Grid.toRows)
def box19941_22_gram12_left : Option (Grid 12) := box19941_22_gram12_leftRows.map Grid.ofRows
theorem box19941_22_gram12_left_eq : splitChild? row19941Orientation.signs box19941_22_gram12_run0 0 0 1 11 (48313523612990) false = box19941_22_gram12_left := by decide +kernel

def box19941_22_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram12_run0 0 0 1 11 (48313523612990) true).map Grid.toRows)
def box19941_22_gram12_right : Option (Grid 12) := box19941_22_gram12_rightRows.map Grid.ofRows
theorem box19941_22_gram12_right_eq : splitChild? row19941Orientation.signs box19941_22_gram12_run0 0 0 1 11 (48313523612990) true = box19941_22_gram12_right := by decide +kernel

theorem box19941_22_gram57_run : box19941_22_gram11_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram11_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram11_right

def box19941_22_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram11_right 0 0 1 11 (48313523612990) false).map Grid.toRows)
def box19941_22_gram57_left : Option (Grid 12) := box19941_22_gram57_leftRows.map Grid.ofRows
theorem box19941_22_gram57_left_eq : splitChild? row19941Orientation.signs box19941_22_gram11_right 0 0 1 11 (48313523612990) false = box19941_22_gram57_left := by decide +kernel

def box19941_22_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram11_right 0 0 1 11 (48313523612990) true).map Grid.toRows)
def box19941_22_gram57_right : Option (Grid 12) := box19941_22_gram57_rightRows.map Grid.ofRows
theorem box19941_22_gram57_right_eq : splitChild? row19941Orientation.signs box19941_22_gram11_right 0 0 1 11 (48313523612990) true = box19941_22_gram57_right := by decide +kernel

theorem box19941_22_gram85_run : box19941_22_gram57_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram57_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram57_right

def box19941_22_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram57_right 0 0 4 11 (48313523612990) false).map Grid.toRows)
def box19941_22_gram85_left : Option (Grid 12) := box19941_22_gram85_leftRows.map Grid.ofRows
theorem box19941_22_gram85_left_eq : splitChild? row19941Orientation.signs box19941_22_gram57_right 0 0 4 11 (48313523612990) false = box19941_22_gram85_left := by decide +kernel

def box19941_22_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram57_right 0 0 4 11 (48313523612990) true).map Grid.toRows)
def box19941_22_gram85_right : Option (Grid 12) := box19941_22_gram85_rightRows.map Grid.ofRows
theorem box19941_22_gram85_right_eq : splitChild? row19941Orientation.signs box19941_22_gram57_right 0 0 4 11 (48313523612990) true = box19941_22_gram85_right := by decide +kernel

def box19941_22_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram10_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
def box19941_22_gram122_run0 : Option (Grid 12) := box19941_22_gram122_run0Rows.map Grid.ofRows
theorem box19941_22_gram122_run0_eq : (box19941_22_gram10_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_22_gram122_run0 := by decide +kernel

theorem box19941_22_gram122_run : box19941_22_gram10_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_22_gram122_run0 :=
  box19941_22_gram122_run0_eq

def box19941_22_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram122_run0 0 0 3 11 (-139583736444562) false).map Grid.toRows)
def box19941_22_gram122_left : Option (Grid 12) := box19941_22_gram122_leftRows.map Grid.ofRows
theorem box19941_22_gram122_left_eq : splitChild? row19941Orientation.signs box19941_22_gram122_run0 0 0 3 11 (-139583736444562) false = box19941_22_gram122_left := by decide +kernel

def box19941_22_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram122_run0 0 0 3 11 (-139583736444562) true).map Grid.toRows)
def box19941_22_gram122_right : Option (Grid 12) := box19941_22_gram122_rightRows.map Grid.ofRows
theorem box19941_22_gram122_right_eq : splitChild? row19941Orientation.signs box19941_22_gram122_run0 0 0 3 11 (-139583736444562) true = box19941_22_gram122_right := by decide +kernel

theorem box19941_22_gram147_run : box19941_22_gram3_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram3_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram3_right

def box19941_22_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram3_right 0 0 4 11 (71131076820883) false).map Grid.toRows)
def box19941_22_gram147_left : Option (Grid 12) := box19941_22_gram147_leftRows.map Grid.ofRows
theorem box19941_22_gram147_left_eq : splitChild? row19941Orientation.signs box19941_22_gram3_right 0 0 4 11 (71131076820883) false = box19941_22_gram147_left := by decide +kernel

def box19941_22_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram3_right 0 0 4 11 (71131076820883) true).map Grid.toRows)
def box19941_22_gram147_right : Option (Grid 12) := box19941_22_gram147_rightRows.map Grid.ofRows
theorem box19941_22_gram147_right_eq : splitChild? row19941Orientation.signs box19941_22_gram3_right 0 0 4 11 (71131076820883) true = box19941_22_gram147_right := by decide +kernel

def box19941_22_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_22_gram193_run0 : Option (Grid 12) := box19941_22_gram193_run0Rows.map Grid.ofRows
theorem box19941_22_gram193_run0_eq : (box19941_22_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_22_gram193_run0 := by decide +kernel

theorem box19941_22_gram193_run : box19941_22_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_22_gram193_run0 :=
  box19941_22_gram193_run0_eq

def box19941_22_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram193_run0 0 0 4 11 (116766183236669) false).map Grid.toRows)
def box19941_22_gram193_left : Option (Grid 12) := box19941_22_gram193_leftRows.map Grid.ofRows
theorem box19941_22_gram193_left_eq : splitChild? row19941Orientation.signs box19941_22_gram193_run0 0 0 4 11 (116766183236669) false = box19941_22_gram193_left := by decide +kernel

def box19941_22_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram193_run0 0 0 4 11 (116766183236669) true).map Grid.toRows)
def box19941_22_gram193_right : Option (Grid 12) := box19941_22_gram193_rightRows.map Grid.ofRows
theorem box19941_22_gram193_right_eq : splitChild? row19941Orientation.signs box19941_22_gram193_run0 0 0 4 11 (116766183236669) true = box19941_22_gram193_right := by decide +kernel

theorem box19941_22_gram194_run : box19941_22_gram193_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram193_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram193_left

def box19941_22_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram193_left 0 0 1 11 (71131076820883) false).map Grid.toRows)
def box19941_22_gram194_left : Option (Grid 12) := box19941_22_gram194_leftRows.map Grid.ofRows
theorem box19941_22_gram194_left_eq : splitChild? row19941Orientation.signs box19941_22_gram193_left 0 0 1 11 (71131076820883) false = box19941_22_gram194_left := by decide +kernel

def box19941_22_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram193_left 0 0 1 11 (71131076820883) true).map Grid.toRows)
def box19941_22_gram194_right : Option (Grid 12) := box19941_22_gram194_rightRows.map Grid.ofRows
theorem box19941_22_gram194_right_eq : splitChild? row19941Orientation.signs box19941_22_gram193_left 0 0 1 11 (71131076820883) true = box19941_22_gram194_right := by decide +kernel

theorem box19941_22_gram254_run : box19941_22_gram194_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram194_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram194_right

def box19941_22_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram194_right 0 0 3 11 (-71131076820884) false).map Grid.toRows)
def box19941_22_gram254_left : Option (Grid 12) := box19941_22_gram254_leftRows.map Grid.ofRows
theorem box19941_22_gram254_left_eq : splitChild? row19941Orientation.signs box19941_22_gram194_right 0 0 3 11 (-71131076820884) false = box19941_22_gram254_left := by decide +kernel

def box19941_22_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram194_right 0 0 3 11 (-71131076820884) true).map Grid.toRows)
def box19941_22_gram254_right : Option (Grid 12) := box19941_22_gram254_rightRows.map Grid.ofRows
theorem box19941_22_gram254_right_eq : splitChild? row19941Orientation.signs box19941_22_gram194_right 0 0 3 11 (-71131076820884) true = box19941_22_gram254_right := by decide +kernel

theorem box19941_22_gram255_run : box19941_22_gram254_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram254_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram254_left

def box19941_22_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram254_left 0 0 4 11 (71131076820883) false).map Grid.toRows)
def box19941_22_gram255_left : Option (Grid 12) := box19941_22_gram255_leftRows.map Grid.ofRows
theorem box19941_22_gram255_left_eq : splitChild? row19941Orientation.signs box19941_22_gram254_left 0 0 4 11 (71131076820883) false = box19941_22_gram255_left := by decide +kernel

def box19941_22_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram254_left 0 0 4 11 (71131076820883) true).map Grid.toRows)
def box19941_22_gram255_right : Option (Grid 12) := box19941_22_gram255_rightRows.map Grid.ofRows
theorem box19941_22_gram255_right_eq : splitChild? row19941Orientation.signs box19941_22_gram254_left 0 0 4 11 (71131076820883) true = box19941_22_gram255_right := by decide +kernel

theorem box19941_22_gram256_run : box19941_22_gram255_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram255_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram255_left

def box19941_22_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram255_left 0 0 1 11 (93948630028776) false).map Grid.toRows)
def box19941_22_gram256_left : Option (Grid 12) := box19941_22_gram256_leftRows.map Grid.ofRows
theorem box19941_22_gram256_left_eq : splitChild? row19941Orientation.signs box19941_22_gram255_left 0 0 1 11 (93948630028776) false = box19941_22_gram256_left := by decide +kernel

def box19941_22_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram255_left 0 0 1 11 (93948630028776) true).map Grid.toRows)
def box19941_22_gram256_right : Option (Grid 12) := box19941_22_gram256_rightRows.map Grid.ofRows
theorem box19941_22_gram256_right_eq : splitChild? row19941Orientation.signs box19941_22_gram255_left 0 0 1 11 (93948630028776) true = box19941_22_gram256_right := by decide +kernel

def box19941_22_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram0_right.bind (run row19941Orientation.signs 28 0x6571612072536153605275326032b25150212130421032102153213032102153213032102153213032102153213032102153b35121303210))).map Grid.toRows)
def box19941_22_gram362_run0 : Option (Grid 12) := box19941_22_gram362_run0Rows.map Grid.ofRows
theorem box19941_22_gram362_run0_eq : (box19941_22_gram0_right.bind (run row19941Orientation.signs 28 0x6571612072536153605275326032b25150212130421032102153213032102153213032102153213032102153213032102153b35121303210)) = box19941_22_gram362_run0 := by decide +kernel

theorem box19941_22_gram362_run : box19941_22_gram0_right.bind (run row19941Orientation.signs 28 0x6571612072536153605275326032b25150212130421032102153213032102153213032102153213032102153213032102153b35121303210) = box19941_22_gram362_run0 :=
  box19941_22_gram362_run0_eq

def box19941_22_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram362_run0 0 0 4 11 (116766183236669) false).map Grid.toRows)
def box19941_22_gram362_left : Option (Grid 12) := box19941_22_gram362_leftRows.map Grid.ofRows
theorem box19941_22_gram362_left_eq : splitChild? row19941Orientation.signs box19941_22_gram362_run0 0 0 4 11 (116766183236669) false = box19941_22_gram362_left := by decide +kernel

def box19941_22_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram362_run0 0 0 4 11 (116766183236669) true).map Grid.toRows)
def box19941_22_gram362_right : Option (Grid 12) := box19941_22_gram362_rightRows.map Grid.ofRows
theorem box19941_22_gram362_right_eq : splitChild? row19941Orientation.signs box19941_22_gram362_run0 0 0 4 11 (116766183236669) true = box19941_22_gram362_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
