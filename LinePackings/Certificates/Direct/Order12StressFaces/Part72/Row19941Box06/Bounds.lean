module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (204896190859312, 205080908812778)))).map Grid.toRows)
def box19941_6_start : Option (Grid 12) := box19941_6_startRows.map Grid.ofRows
theorem box19941_6_start_eq : (some (angleStart row19941Pattern row19941Cuts (204896190859312, 205080908812778))) = box19941_6_start := by decide +kernel

def box19941_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_start.bind (run row19941Orientation.signs 32 0x65716120615360526032502121306320321021536052502121303210215321303210215321303210215321303210215321303210215321303210215321303210215375312130))).map Grid.toRows)
def box19941_6_gram0_run0 : Option (Grid 12) := box19941_6_gram0_run0Rows.map Grid.ofRows
theorem box19941_6_gram0_run0_eq : (box19941_6_start.bind (run row19941Orientation.signs 32 0x65716120615360526032502121306320321021536052502121303210215321303210215321303210215321303210215321303210215321303210215321303210215375312130)) = box19941_6_gram0_run0 := by decide +kernel

def box19941_6_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram0_run0.bind (run row19941Orientation.signs 3 0x657161206153))).map Grid.toRows)
def box19941_6_gram0_run32 : Option (Grid 12) := box19941_6_gram0_run32Rows.map Grid.ofRows
theorem box19941_6_gram0_run32_eq : (box19941_6_gram0_run0.bind (run row19941Orientation.signs 3 0x657161206153)) = box19941_6_gram0_run32 := by decide +kernel

theorem box19941_6_gram0_run : box19941_6_start.bind (run row19941Orientation.signs 35 0x65716120615360526032502121306320321021536052502121303210215321303210215321303210215321303210215321303210215321303210215321303210215375312130) = box19941_6_gram0_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x65716120615360526032502121306320321021536052502121303210215321303210215321303210215321303210215321303210215321303210215321303210215375312130 box19941_6_gram0_run0_eq (box19941_6_gram0_run32_eq)

def box19941_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram0_run32 0 0 1 11 (110954586984710) false).map Grid.toRows)
def box19941_6_gram0_left : Option (Grid 12) := box19941_6_gram0_leftRows.map Grid.ofRows
theorem box19941_6_gram0_left_eq : splitChild? row19941Orientation.signs box19941_6_gram0_run32 0 0 1 11 (110954586984710) false = box19941_6_gram0_left := by decide +kernel

def box19941_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram0_run32 0 0 1 11 (110954586984710) true).map Grid.toRows)
def box19941_6_gram0_right : Option (Grid 12) := box19941_6_gram0_rightRows.map Grid.ofRows
theorem box19941_6_gram0_right_eq : splitChild? row19941Orientation.signs box19941_6_gram0_run32 0 0 1 11 (110954586984710) true = box19941_6_gram0_right := by decide +kernel

def box19941_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram0_left.bind (run row19941Orientation.signs 19 0x6532632060527532502182302130321021532130321072532153213042103210215321303210))).map Grid.toRows)
def box19941_6_gram1_run0 : Option (Grid 12) := box19941_6_gram1_run0Rows.map Grid.ofRows
theorem box19941_6_gram1_run0_eq : (box19941_6_gram0_left.bind (run row19941Orientation.signs 19 0x6532632060527532502182302130321021532130321072532153213042103210215321303210)) = box19941_6_gram1_run0 := by decide +kernel

theorem box19941_6_gram1_run : box19941_6_gram0_left.bind (run row19941Orientation.signs 19 0x6532632060527532502182302130321021532130321072532153213042103210215321303210) = box19941_6_gram1_run0 :=
  box19941_6_gram1_run0_eq

def box19941_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram1_run0 0 0 3 11 (-110954586984710) false).map Grid.toRows)
def box19941_6_gram1_left : Option (Grid 12) := box19941_6_gram1_leftRows.map Grid.ofRows
theorem box19941_6_gram1_left_eq : splitChild? row19941Orientation.signs box19941_6_gram1_run0 0 0 3 11 (-110954586984710) false = box19941_6_gram1_left := by decide +kernel

def box19941_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram1_run0 0 0 3 11 (-110954586984710) true).map Grid.toRows)
def box19941_6_gram1_right : Option (Grid 12) := box19941_6_gram1_rightRows.map Grid.ofRows
theorem box19941_6_gram1_right_eq : splitChild? row19941Orientation.signs box19941_6_gram1_run0 0 0 3 11 (-110954586984710) true = box19941_6_gram1_right := by decide +kernel

def box19941_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_6_gram2_run0 : Option (Grid 12) := box19941_6_gram2_run0Rows.map Grid.ofRows
theorem box19941_6_gram2_run0_eq : (box19941_6_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_6_gram2_run0 := by decide +kernel

theorem box19941_6_gram2_run : box19941_6_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_6_gram2_run0 :=
  box19941_6_gram2_run0_eq

def box19941_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram2_run0 0 0 4 11 (110954586984710) false).map Grid.toRows)
def box19941_6_gram2_left : Option (Grid 12) := box19941_6_gram2_leftRows.map Grid.ofRows
theorem box19941_6_gram2_left_eq : splitChild? row19941Orientation.signs box19941_6_gram2_run0 0 0 4 11 (110954586984710) false = box19941_6_gram2_left := by decide +kernel

def box19941_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram2_run0 0 0 4 11 (110954586984710) true).map Grid.toRows)
def box19941_6_gram2_right : Option (Grid 12) := box19941_6_gram2_rightRows.map Grid.ofRows
theorem box19941_6_gram2_right_eq : splitChild? row19941Orientation.signs box19941_6_gram2_run0 0 0 4 11 (110954586984710) true = box19941_6_gram2_right := by decide +kernel

theorem box19941_6_gram3_run : box19941_6_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram2_left

def box19941_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram2_left 0 0 1 11 (63891426070676) false).map Grid.toRows)
def box19941_6_gram3_left : Option (Grid 12) := box19941_6_gram3_leftRows.map Grid.ofRows
theorem box19941_6_gram3_left_eq : splitChild? row19941Orientation.signs box19941_6_gram2_left 0 0 1 11 (63891426070676) false = box19941_6_gram3_left := by decide +kernel

def box19941_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram2_left 0 0 1 11 (63891426070676) true).map Grid.toRows)
def box19941_6_gram3_right : Option (Grid 12) := box19941_6_gram3_rightRows.map Grid.ofRows
theorem box19941_6_gram3_right_eq : splitChild? row19941Orientation.signs box19941_6_gram2_left 0 0 1 11 (63891426070676) true = box19941_6_gram3_right := by decide +kernel

theorem box19941_6_gram4_run : box19941_6_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram3_left

def box19941_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram3_left 0 0 3 11 (-158017747898744) false).map Grid.toRows)
def box19941_6_gram4_left : Option (Grid 12) := box19941_6_gram4_leftRows.map Grid.ofRows
theorem box19941_6_gram4_left_eq : splitChild? row19941Orientation.signs box19941_6_gram3_left 0 0 3 11 (-158017747898744) false = box19941_6_gram4_left := by decide +kernel

def box19941_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram3_left 0 0 3 11 (-158017747898744) true).map Grid.toRows)
def box19941_6_gram4_right : Option (Grid 12) := box19941_6_gram4_rightRows.map Grid.ofRows
theorem box19941_6_gram4_right_eq : splitChild? row19941Orientation.signs box19941_6_gram3_left 0 0 3 11 (-158017747898744) true = box19941_6_gram4_right := by decide +kernel

theorem box19941_6_gram16_run : box19941_6_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_6_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_6_gram4_right

def box19941_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram4_right 0 0 4 11 (63891426070676) false).map Grid.toRows)
def box19941_6_gram16_left : Option (Grid 12) := box19941_6_gram16_leftRows.map Grid.ofRows
theorem box19941_6_gram16_left_eq : splitChild? row19941Orientation.signs box19941_6_gram4_right 0 0 4 11 (63891426070676) false = box19941_6_gram16_left := by decide +kernel

def box19941_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram4_right 0 0 4 11 (63891426070676) true).map Grid.toRows)
def box19941_6_gram16_right : Option (Grid 12) := box19941_6_gram16_rightRows.map Grid.ofRows
theorem box19941_6_gram16_right_eq : splitChild? row19941Orientation.signs box19941_6_gram4_right 0 0 4 11 (63891426070676) true = box19941_6_gram16_right := by decide +kernel

def box19941_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_6_gram3_right.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
def box19941_6_gram65_run0 : Option (Grid 12) := box19941_6_gram65_run0Rows.map Grid.ofRows
theorem box19941_6_gram65_run0_eq : (box19941_6_gram3_right.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_6_gram65_run0 := by decide +kernel

theorem box19941_6_gram65_run : box19941_6_gram3_right.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_6_gram65_run0 :=
  box19941_6_gram65_run0_eq

def box19941_6_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram65_run0 0 0 4 11 (63891426070676) false).map Grid.toRows)
def box19941_6_gram65_left : Option (Grid 12) := box19941_6_gram65_leftRows.map Grid.ofRows
theorem box19941_6_gram65_left_eq : splitChild? row19941Orientation.signs box19941_6_gram65_run0 0 0 4 11 (63891426070676) false = box19941_6_gram65_left := by decide +kernel

def box19941_6_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_6_gram65_run0 0 0 4 11 (63891426070676) true).map Grid.toRows)
def box19941_6_gram65_right : Option (Grid 12) := box19941_6_gram65_rightRows.map Grid.ofRows
theorem box19941_6_gram65_right_eq : splitChild? row19941Orientation.signs box19941_6_gram65_run0 0 0 4 11 (63891426070676) true = box19941_6_gram65_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
