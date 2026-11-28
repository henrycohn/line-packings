module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_25_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (208405831975173, 208590549928640)))).map Grid.toRows)
def box19941_25_start : Option (Grid 12) := box19941_25_startRows.map Grid.ofRows
theorem box19941_25_start_eq : (some (angleStart row19941Pattern row19941Cuts (208405831975173, 208590549928640))) = box19941_25_start := by decide +kernel

def box19941_25_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_start.bind (run row19941Orientation.signs 21 0x213032102153321021532130321021532130321021532130321021532130321021534371753121303210))).map Grid.toRows)
def box19941_25_gram0_run0 : Option (Grid 12) := box19941_25_gram0_run0Rows.map Grid.ofRows
theorem box19941_25_gram0_run0_eq : (box19941_25_start.bind (run row19941Orientation.signs 21 0x213032102153321021532130321021532130321021532130321021532130321021534371753121303210)) = box19941_25_gram0_run0 := by decide +kernel

theorem box19941_25_gram0_run : box19941_25_start.bind (run row19941Orientation.signs 21 0x213032102153321021532130321021532130321021532130321021532130321021534371753121303210) = box19941_25_gram0_run0 :=
  box19941_25_gram0_run0_eq

def box19941_25_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram0_run0 0 0 1 11 (117862767139859) false).map Grid.toRows)
def box19941_25_gram0_left : Option (Grid 12) := box19941_25_gram0_leftRows.map Grid.ofRows
theorem box19941_25_gram0_left_eq : splitChild? row19941Orientation.signs box19941_25_gram0_run0 0 0 1 11 (117862767139859) false = box19941_25_gram0_left := by decide +kernel

def box19941_25_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram0_run0 0 0 1 11 (117862767139859) true).map Grid.toRows)
def box19941_25_gram0_right : Option (Grid 12) := box19941_25_gram0_rightRows.map Grid.ofRows
theorem box19941_25_gram0_right_eq : splitChild? row19941Orientation.signs box19941_25_gram0_run0 0 0 1 11 (117862767139859) true = box19941_25_gram0_right := by decide +kernel

def box19941_25_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram0_left.bind (run row19941Orientation.signs 21 0x605275326032657150218230213063206120321021536052502121303210215332102153603221303210))).map Grid.toRows)
def box19941_25_gram1_run0 : Option (Grid 12) := box19941_25_gram1_run0Rows.map Grid.ofRows
theorem box19941_25_gram1_run0_eq : (box19941_25_gram0_left.bind (run row19941Orientation.signs 21 0x605275326032657150218230213063206120321021536052502121303210215332102153603221303210)) = box19941_25_gram1_run0 := by decide +kernel

theorem box19941_25_gram1_run : box19941_25_gram0_left.bind (run row19941Orientation.signs 21 0x605275326032657150218230213063206120321021536052502121303210215332102153603221303210) = box19941_25_gram1_run0 :=
  box19941_25_gram1_run0_eq

def box19941_25_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram1_run0 0 0 3 11 (-117862767139859) false).map Grid.toRows)
def box19941_25_gram1_left : Option (Grid 12) := box19941_25_gram1_leftRows.map Grid.ofRows
theorem box19941_25_gram1_left_eq : splitChild? row19941Orientation.signs box19941_25_gram1_run0 0 0 3 11 (-117862767139859) false = box19941_25_gram1_left := by decide +kernel

def box19941_25_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram1_run0 0 0 3 11 (-117862767139859) true).map Grid.toRows)
def box19941_25_gram1_right : Option (Grid 12) := box19941_25_gram1_rightRows.map Grid.ofRows
theorem box19941_25_gram1_right_eq : splitChild? row19941Orientation.signs box19941_25_gram1_run0 0 0 3 11 (-117862767139859) true = box19941_25_gram1_right := by decide +kernel

theorem box19941_25_gram2_run : box19941_25_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram1_left

def box19941_25_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram1_left 0 0 4 11 (117862767139859) false).map Grid.toRows)
def box19941_25_gram2_left : Option (Grid 12) := box19941_25_gram2_leftRows.map Grid.ofRows
theorem box19941_25_gram2_left_eq : splitChild? row19941Orientation.signs box19941_25_gram1_left 0 0 4 11 (117862767139859) false = box19941_25_gram2_left := by decide +kernel

def box19941_25_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram1_left 0 0 4 11 (117862767139859) true).map Grid.toRows)
def box19941_25_gram2_right : Option (Grid 12) := box19941_25_gram2_rightRows.map Grid.ofRows
theorem box19941_25_gram2_right_eq : splitChild? row19941Orientation.signs box19941_25_gram1_left 0 0 4 11 (117862767139859) true = box19941_25_gram2_right := by decide +kernel

theorem box19941_25_gram3_run : box19941_25_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram2_left

def box19941_25_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram2_left 0 0 1 11 (72498875745468) false).map Grid.toRows)
def box19941_25_gram3_left : Option (Grid 12) := box19941_25_gram3_leftRows.map Grid.ofRows
theorem box19941_25_gram3_left_eq : splitChild? row19941Orientation.signs box19941_25_gram2_left 0 0 1 11 (72498875745468) false = box19941_25_gram3_left := by decide +kernel

def box19941_25_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram2_left 0 0 1 11 (72498875745468) true).map Grid.toRows)
def box19941_25_gram3_right : Option (Grid 12) := box19941_25_gram3_rightRows.map Grid.ofRows
theorem box19941_25_gram3_right_eq : splitChild? row19941Orientation.signs box19941_25_gram2_left 0 0 1 11 (72498875745468) true = box19941_25_gram3_right := by decide +kernel

theorem box19941_25_gram4_run : box19941_25_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram3_left

def box19941_25_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram3_left 0 0 3 11 (-163226658534250) false).map Grid.toRows)
def box19941_25_gram4_left : Option (Grid 12) := box19941_25_gram4_leftRows.map Grid.ofRows
theorem box19941_25_gram4_left_eq : splitChild? row19941Orientation.signs box19941_25_gram3_left 0 0 3 11 (-163226658534250) false = box19941_25_gram4_left := by decide +kernel

def box19941_25_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram3_left 0 0 3 11 (-163226658534250) true).map Grid.toRows)
def box19941_25_gram4_right : Option (Grid 12) := box19941_25_gram4_rightRows.map Grid.ofRows
theorem box19941_25_gram4_right_eq : splitChild? row19941Orientation.signs box19941_25_gram3_left 0 0 3 11 (-163226658534250) true = box19941_25_gram4_right := by decide +kernel

theorem box19941_25_gram6_run : box19941_25_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram4_right

def box19941_25_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram4_right 0 0 4 11 (72498875745468) false).map Grid.toRows)
def box19941_25_gram6_left : Option (Grid 12) := box19941_25_gram6_leftRows.map Grid.ofRows
theorem box19941_25_gram6_left_eq : splitChild? row19941Orientation.signs box19941_25_gram4_right 0 0 4 11 (72498875745468) false = box19941_25_gram6_left := by decide +kernel

def box19941_25_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram4_right 0 0 4 11 (72498875745468) true).map Grid.toRows)
def box19941_25_gram6_right : Option (Grid 12) := box19941_25_gram6_rightRows.map Grid.ofRows
theorem box19941_25_gram6_right_eq : splitChild? row19941Orientation.signs box19941_25_gram4_right 0 0 4 11 (72498875745468) true = box19941_25_gram6_right := by decide +kernel

def box19941_25_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram6_left.bind (run row19941Orientation.signs 1 0x4251))).map Grid.toRows)
def box19941_25_gram7_run0 : Option (Grid 12) := box19941_25_gram7_run0Rows.map Grid.ofRows
theorem box19941_25_gram7_run0_eq : (box19941_25_gram6_left.bind (run row19941Orientation.signs 1 0x4251)) = box19941_25_gram7_run0 := by decide +kernel

theorem box19941_25_gram7_run : box19941_25_gram6_left.bind (run row19941Orientation.signs 1 0x4251) = box19941_25_gram7_run0 :=
  box19941_25_gram7_run0_eq

def box19941_25_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram7_run0 0 0 3 11 (-140544712837055) false).map Grid.toRows)
def box19941_25_gram7_left : Option (Grid 12) := box19941_25_gram7_leftRows.map Grid.ofRows
theorem box19941_25_gram7_left_eq : splitChild? row19941Orientation.signs box19941_25_gram7_run0 0 0 3 11 (-140544712837055) false = box19941_25_gram7_left := by decide +kernel

def box19941_25_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram7_run0 0 0 3 11 (-140544712837055) true).map Grid.toRows)
def box19941_25_gram7_right : Option (Grid 12) := box19941_25_gram7_rightRows.map Grid.ofRows
theorem box19941_25_gram7_right_eq : splitChild? row19941Orientation.signs box19941_25_gram7_run0 0 0 3 11 (-140544712837055) true = box19941_25_gram7_right := by decide +kernel

theorem box19941_25_gram43_run : box19941_25_gram7_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram7_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram7_right

def box19941_25_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram7_right 0 0 1 11 (49816930048273) false).map Grid.toRows)
def box19941_25_gram43_left : Option (Grid 12) := box19941_25_gram43_leftRows.map Grid.ofRows
theorem box19941_25_gram43_left_eq : splitChild? row19941Orientation.signs box19941_25_gram7_right 0 0 1 11 (49816930048273) false = box19941_25_gram43_left := by decide +kernel

def box19941_25_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram7_right 0 0 1 11 (49816930048273) true).map Grid.toRows)
def box19941_25_gram43_right : Option (Grid 12) := box19941_25_gram43_rightRows.map Grid.ofRows
theorem box19941_25_gram43_right_eq : splitChild? row19941Orientation.signs box19941_25_gram7_right 0 0 1 11 (49816930048273) true = box19941_25_gram43_right := by decide +kernel

def box19941_25_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram43_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
def box19941_25_gram44_run0 : Option (Grid 12) := box19941_25_gram44_run0Rows.map Grid.ofRows
theorem box19941_25_gram44_run0_eq : (box19941_25_gram43_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_25_gram44_run0 := by decide +kernel

theorem box19941_25_gram44_run : box19941_25_gram43_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_25_gram44_run0 :=
  box19941_25_gram44_run0_eq

def box19941_25_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram44_run0 0 0 4 11 (49816930048273) false).map Grid.toRows)
def box19941_25_gram44_left : Option (Grid 12) := box19941_25_gram44_leftRows.map Grid.ofRows
theorem box19941_25_gram44_left_eq : splitChild? row19941Orientation.signs box19941_25_gram44_run0 0 0 4 11 (49816930048273) false = box19941_25_gram44_left := by decide +kernel

def box19941_25_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram44_run0 0 0 4 11 (49816930048273) true).map Grid.toRows)
def box19941_25_gram44_right : Option (Grid 12) := box19941_25_gram44_rightRows.map Grid.ofRows
theorem box19941_25_gram44_right_eq : splitChild? row19941Orientation.signs box19941_25_gram44_run0 0 0 4 11 (49816930048273) true = box19941_25_gram44_right := by decide +kernel

theorem box19941_25_gram73_run : box19941_25_gram43_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram43_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram43_right

def box19941_25_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram43_right 0 0 4 11 (49816930048273) false).map Grid.toRows)
def box19941_25_gram73_left : Option (Grid 12) := box19941_25_gram73_leftRows.map Grid.ofRows
theorem box19941_25_gram73_left_eq : splitChild? row19941Orientation.signs box19941_25_gram43_right 0 0 4 11 (49816930048273) false = box19941_25_gram73_left := by decide +kernel

def box19941_25_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram43_right 0 0 4 11 (49816930048273) true).map Grid.toRows)
def box19941_25_gram73_right : Option (Grid 12) := box19941_25_gram73_rightRows.map Grid.ofRows
theorem box19941_25_gram73_right_eq : splitChild? row19941Orientation.signs box19941_25_gram43_right 0 0 4 11 (49816930048273) true = box19941_25_gram73_right := by decide +kernel

theorem box19941_25_gram74_run : box19941_25_gram73_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram73_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram73_left

def box19941_25_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram73_left 0 0 3 11 (-129203739988457) false).map Grid.toRows)
def box19941_25_gram74_left : Option (Grid 12) := box19941_25_gram74_leftRows.map Grid.ofRows
theorem box19941_25_gram74_left_eq : splitChild? row19941Orientation.signs box19941_25_gram73_left 0 0 3 11 (-129203739988457) false = box19941_25_gram74_left := by decide +kernel

def box19941_25_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram73_left 0 0 3 11 (-129203739988457) true).map Grid.toRows)
def box19941_25_gram74_right : Option (Grid 12) := box19941_25_gram74_rightRows.map Grid.ofRows
theorem box19941_25_gram74_right_eq : splitChild? row19941Orientation.signs box19941_25_gram73_left 0 0 3 11 (-129203739988457) true = box19941_25_gram74_right := by decide +kernel

theorem box19941_25_gram163_run : box19941_25_gram3_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram3_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram3_right

def box19941_25_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram3_right 0 0 4 11 (72498875745468) false).map Grid.toRows)
def box19941_25_gram163_left : Option (Grid 12) := box19941_25_gram163_leftRows.map Grid.ofRows
theorem box19941_25_gram163_left_eq : splitChild? row19941Orientation.signs box19941_25_gram3_right 0 0 4 11 (72498875745468) false = box19941_25_gram163_left := by decide +kernel

def box19941_25_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram3_right 0 0 4 11 (72498875745468) true).map Grid.toRows)
def box19941_25_gram163_right : Option (Grid 12) := box19941_25_gram163_rightRows.map Grid.ofRows
theorem box19941_25_gram163_right_eq : splitChild? row19941Orientation.signs box19941_25_gram3_right 0 0 4 11 (72498875745468) true = box19941_25_gram163_right := by decide +kernel

theorem box19941_25_gram213_run : box19941_25_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram1_right

def box19941_25_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram1_right 0 0 4 11 (117862767139859) false).map Grid.toRows)
def box19941_25_gram213_left : Option (Grid 12) := box19941_25_gram213_leftRows.map Grid.ofRows
theorem box19941_25_gram213_left_eq : splitChild? row19941Orientation.signs box19941_25_gram1_right 0 0 4 11 (117862767139859) false = box19941_25_gram213_left := by decide +kernel

def box19941_25_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram1_right 0 0 4 11 (117862767139859) true).map Grid.toRows)
def box19941_25_gram213_right : Option (Grid 12) := box19941_25_gram213_rightRows.map Grid.ofRows
theorem box19941_25_gram213_right_eq : splitChild? row19941Orientation.signs box19941_25_gram1_right 0 0 4 11 (117862767139859) true = box19941_25_gram213_right := by decide +kernel

theorem box19941_25_gram214_run : box19941_25_gram213_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram213_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram213_left

def box19941_25_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram213_left 0 0 1 11 (72498875745468) false).map Grid.toRows)
def box19941_25_gram214_left : Option (Grid 12) := box19941_25_gram214_leftRows.map Grid.ofRows
theorem box19941_25_gram214_left_eq : splitChild? row19941Orientation.signs box19941_25_gram213_left 0 0 1 11 (72498875745468) false = box19941_25_gram214_left := by decide +kernel

def box19941_25_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram213_left 0 0 1 11 (72498875745468) true).map Grid.toRows)
def box19941_25_gram214_right : Option (Grid 12) := box19941_25_gram214_rightRows.map Grid.ofRows
theorem box19941_25_gram214_right_eq : splitChild? row19941Orientation.signs box19941_25_gram213_left 0 0 1 11 (72498875745468) true = box19941_25_gram214_right := by decide +kernel

def box19941_25_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram214_right.bind (run row19941Orientation.signs 2 0x4251b251))).map Grid.toRows)
def box19941_25_gram270_run0 : Option (Grid 12) := box19941_25_gram270_run0Rows.map Grid.ofRows
theorem box19941_25_gram270_run0_eq : (box19941_25_gram214_right.bind (run row19941Orientation.signs 2 0x4251b251)) = box19941_25_gram270_run0 := by decide +kernel

theorem box19941_25_gram270_run : box19941_25_gram214_right.bind (run row19941Orientation.signs 2 0x4251b251) = box19941_25_gram270_run0 :=
  box19941_25_gram270_run0_eq

def box19941_25_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram270_run0 0 0 3 11 (-72498875745469) false).map Grid.toRows)
def box19941_25_gram270_left : Option (Grid 12) := box19941_25_gram270_leftRows.map Grid.ofRows
theorem box19941_25_gram270_left_eq : splitChild? row19941Orientation.signs box19941_25_gram270_run0 0 0 3 11 (-72498875745469) false = box19941_25_gram270_left := by decide +kernel

def box19941_25_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram270_run0 0 0 3 11 (-72498875745469) true).map Grid.toRows)
def box19941_25_gram270_right : Option (Grid 12) := box19941_25_gram270_rightRows.map Grid.ofRows
theorem box19941_25_gram270_right_eq : splitChild? row19941Orientation.signs box19941_25_gram270_run0 0 0 3 11 (-72498875745469) true = box19941_25_gram270_right := by decide +kernel

theorem box19941_25_gram271_run : box19941_25_gram270_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram270_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram270_left

def box19941_25_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram270_left 0 0 4 11 (72498875745468) false).map Grid.toRows)
def box19941_25_gram271_left : Option (Grid 12) := box19941_25_gram271_leftRows.map Grid.ofRows
theorem box19941_25_gram271_left_eq : splitChild? row19941Orientation.signs box19941_25_gram270_left 0 0 4 11 (72498875745468) false = box19941_25_gram271_left := by decide +kernel

def box19941_25_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram270_left 0 0 4 11 (72498875745468) true).map Grid.toRows)
def box19941_25_gram271_right : Option (Grid 12) := box19941_25_gram271_rightRows.map Grid.ofRows
theorem box19941_25_gram271_right_eq : splitChild? row19941Orientation.signs box19941_25_gram270_left 0 0 4 11 (72498875745468) true = box19941_25_gram271_right := by decide +kernel

theorem box19941_25_gram272_run : box19941_25_gram271_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram271_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram271_left

def box19941_25_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram271_left 0 0 1 11 (95180821442663) false).map Grid.toRows)
def box19941_25_gram272_left : Option (Grid 12) := box19941_25_gram272_leftRows.map Grid.ofRows
theorem box19941_25_gram272_left_eq : splitChild? row19941Orientation.signs box19941_25_gram271_left 0 0 1 11 (95180821442663) false = box19941_25_gram272_left := by decide +kernel

def box19941_25_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram271_left 0 0 1 11 (95180821442663) true).map Grid.toRows)
def box19941_25_gram272_right : Option (Grid 12) := box19941_25_gram272_rightRows.map Grid.ofRows
theorem box19941_25_gram272_right_eq : splitChild? row19941Orientation.signs box19941_25_gram271_left 0 0 1 11 (95180821442663) true = box19941_25_gram272_right := by decide +kernel

theorem box19941_25_gram273_run : box19941_25_gram272_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram272_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram272_left

def box19941_25_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram272_left 0 0 3 11 (-95180821442664) false).map Grid.toRows)
def box19941_25_gram273_left : Option (Grid 12) := box19941_25_gram273_leftRows.map Grid.ofRows
theorem box19941_25_gram273_left_eq : splitChild? row19941Orientation.signs box19941_25_gram272_left 0 0 3 11 (-95180821442664) false = box19941_25_gram273_left := by decide +kernel

def box19941_25_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram272_left 0 0 3 11 (-95180821442664) true).map Grid.toRows)
def box19941_25_gram273_right : Option (Grid 12) := box19941_25_gram273_rightRows.map Grid.ofRows
theorem box19941_25_gram273_right_eq : splitChild? row19941Orientation.signs box19941_25_gram272_left 0 0 3 11 (-95180821442664) true = box19941_25_gram273_right := by decide +kernel

theorem box19941_25_gram274_run : box19941_25_gram273_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram273_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram273_left

def box19941_25_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram273_left 0 0 4 11 (49816930048273) false).map Grid.toRows)
def box19941_25_gram274_left : Option (Grid 12) := box19941_25_gram274_leftRows.map Grid.ofRows
theorem box19941_25_gram274_left_eq : splitChild? row19941Orientation.signs box19941_25_gram273_left 0 0 4 11 (49816930048273) false = box19941_25_gram274_left := by decide +kernel

def box19941_25_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram273_left 0 0 4 11 (49816930048273) true).map Grid.toRows)
def box19941_25_gram274_right : Option (Grid 12) := box19941_25_gram274_rightRows.map Grid.ofRows
theorem box19941_25_gram274_right_eq : splitChild? row19941Orientation.signs box19941_25_gram273_left 0 0 4 11 (49816930048273) true = box19941_25_gram274_right := by decide +kernel

theorem box19941_25_gram288_run : box19941_25_gram274_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram274_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram274_right

def box19941_25_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram274_right 0 0 1 11 (83839848594065) false).map Grid.toRows)
def box19941_25_gram288_left : Option (Grid 12) := box19941_25_gram288_leftRows.map Grid.ofRows
theorem box19941_25_gram288_left_eq : splitChild? row19941Orientation.signs box19941_25_gram274_right 0 0 1 11 (83839848594065) false = box19941_25_gram288_left := by decide +kernel

def box19941_25_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram274_right 0 0 1 11 (83839848594065) true).map Grid.toRows)
def box19941_25_gram288_right : Option (Grid 12) := box19941_25_gram288_rightRows.map Grid.ofRows
theorem box19941_25_gram288_right_eq : splitChild? row19941Orientation.signs box19941_25_gram274_right 0 0 1 11 (83839848594065) true = box19941_25_gram288_right := by decide +kernel

theorem box19941_25_gram335_run : box19941_25_gram271_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram271_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram271_right

def box19941_25_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram271_right 0 0 1 11 (95180821442663) false).map Grid.toRows)
def box19941_25_gram335_left : Option (Grid 12) := box19941_25_gram335_leftRows.map Grid.ofRows
theorem box19941_25_gram335_left_eq : splitChild? row19941Orientation.signs box19941_25_gram271_right 0 0 1 11 (95180821442663) false = box19941_25_gram335_left := by decide +kernel

def box19941_25_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram271_right 0 0 1 11 (95180821442663) true).map Grid.toRows)
def box19941_25_gram335_right : Option (Grid 12) := box19941_25_gram335_rightRows.map Grid.ofRows
theorem box19941_25_gram335_right_eq : splitChild? row19941Orientation.signs box19941_25_gram271_right 0 0 1 11 (95180821442663) true = box19941_25_gram335_right := by decide +kernel

def box19941_25_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram0_right.bind (run row19941Orientation.signs 32 0x321072536153215321306320612042103210215360526571b251b051502121306120321021532130321061532153213032102153605275326032502121303210))).map Grid.toRows)
def box19941_25_gram406_run0 : Option (Grid 12) := box19941_25_gram406_run0Rows.map Grid.ofRows
theorem box19941_25_gram406_run0_eq : (box19941_25_gram0_right.bind (run row19941Orientation.signs 32 0x321072536153215321306320612042103210215360526571b251b051502121306120321021532130321061532153213032102153605275326032502121303210)) = box19941_25_gram406_run0 := by decide +kernel

theorem box19941_25_gram406_run : box19941_25_gram0_right.bind (run row19941Orientation.signs 32 0x321072536153215321306320612042103210215360526571b251b051502121306120321021532130321061532153213032102153605275326032502121303210) = box19941_25_gram406_run0 :=
  box19941_25_gram406_run0_eq

def box19941_25_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram406_run0 0 0 4 11 (117862767139859) false).map Grid.toRows)
def box19941_25_gram406_left : Option (Grid 12) := box19941_25_gram406_leftRows.map Grid.ofRows
theorem box19941_25_gram406_left_eq : splitChild? row19941Orientation.signs box19941_25_gram406_run0 0 0 4 11 (117862767139859) false = box19941_25_gram406_left := by decide +kernel

def box19941_25_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram406_run0 0 0 4 11 (117862767139859) true).map Grid.toRows)
def box19941_25_gram406_right : Option (Grid 12) := box19941_25_gram406_rightRows.map Grid.ofRows
theorem box19941_25_gram406_right_eq : splitChild? row19941Orientation.signs box19941_25_gram406_run0 0 0 4 11 (117862767139859) true = box19941_25_gram406_right := by decide +kernel

theorem box19941_25_gram407_run : box19941_25_gram406_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram406_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram406_left

def box19941_25_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram406_left 0 0 3 11 (-80129160380116) false).map Grid.toRows)
def box19941_25_gram407_left : Option (Grid 12) := box19941_25_gram407_leftRows.map Grid.ofRows
theorem box19941_25_gram407_left_eq : splitChild? row19941Orientation.signs box19941_25_gram406_left 0 0 3 11 (-80129160380116) false = box19941_25_gram407_left := by decide +kernel

def box19941_25_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram406_left 0 0 3 11 (-80129160380116) true).map Grid.toRows)
def box19941_25_gram407_right : Option (Grid 12) := box19941_25_gram407_rightRows.map Grid.ofRows
theorem box19941_25_gram407_right_eq : splitChild? row19941Orientation.signs box19941_25_gram406_left 0 0 3 11 (-80129160380116) true = box19941_25_gram407_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
