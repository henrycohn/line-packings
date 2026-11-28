module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_24_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (208221114021707, 208405831975173)))).map Grid.toRows)
def box19941_24_start : Option (Grid 12) := box19941_24_startRows.map Grid.ofRows
theorem box19941_24_start_eq : (some (angleStart row19941Pattern row19941Cuts (208221114021707, 208405831975173))) = box19941_24_start := by decide +kernel

def box19941_24_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_start.bind (run row19941Orientation.signs 23 0x21532130321021532130321021532130321021532130321021532130321021532130321021534371325175312130))).map Grid.toRows)
def box19941_24_gram0_run0 : Option (Grid 12) := box19941_24_gram0_run0Rows.map Grid.ofRows
theorem box19941_24_gram0_run0_eq : (box19941_24_start.bind (run row19941Orientation.signs 23 0x21532130321021532130321021532130321021532130321021532130321021532130321021534371325175312130)) = box19941_24_gram0_run0 := by decide +kernel

theorem box19941_24_gram0_run : box19941_24_start.bind (run row19941Orientation.signs 23 0x21532130321021532130321021532130321021532130321021532130321021532130321021534371325175312130) = box19941_24_gram0_run0 :=
  box19941_24_gram0_run0_eq

def box19941_24_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram0_run0 0 0 1 11 (117496996729815) false).map Grid.toRows)
def box19941_24_gram0_left : Option (Grid 12) := box19941_24_gram0_leftRows.map Grid.ofRows
theorem box19941_24_gram0_left_eq : splitChild? row19941Orientation.signs box19941_24_gram0_run0 0 0 1 11 (117496996729815) false = box19941_24_gram0_left := by decide +kernel

def box19941_24_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram0_run0 0 0 1 11 (117496996729815) true).map Grid.toRows)
def box19941_24_gram0_right : Option (Grid 12) := box19941_24_gram0_rightRows.map Grid.ofRows
theorem box19941_24_gram0_right_eq : splitChild? row19941Orientation.signs box19941_24_gram0_run0 0 0 1 11 (117496996729815) true = box19941_24_gram0_right := by decide +kernel

def box19941_24_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram0_left.bind (run row19941Orientation.signs 26 0x65716320612042103210615321536052753260325021823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box19941_24_gram1_run0 : Option (Grid 12) := box19941_24_gram1_run0Rows.map Grid.ofRows
theorem box19941_24_gram1_run0_eq : (box19941_24_gram0_left.bind (run row19941Orientation.signs 26 0x65716320612042103210615321536052753260325021823021303210215321303210215321303210215321303210215321303210)) = box19941_24_gram1_run0 := by decide +kernel

theorem box19941_24_gram1_run : box19941_24_gram0_left.bind (run row19941Orientation.signs 26 0x65716320612042103210615321536052753260325021823021303210215321303210215321303210215321303210215321303210) = box19941_24_gram1_run0 :=
  box19941_24_gram1_run0_eq

def box19941_24_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram1_run0 0 0 3 11 (-117496996729816) false).map Grid.toRows)
def box19941_24_gram1_left : Option (Grid 12) := box19941_24_gram1_leftRows.map Grid.ofRows
theorem box19941_24_gram1_left_eq : splitChild? row19941Orientation.signs box19941_24_gram1_run0 0 0 3 11 (-117496996729816) false = box19941_24_gram1_left := by decide +kernel

def box19941_24_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram1_run0 0 0 3 11 (-117496996729816) true).map Grid.toRows)
def box19941_24_gram1_right : Option (Grid 12) := box19941_24_gram1_rightRows.map Grid.ofRows
theorem box19941_24_gram1_right_eq : splitChild? row19941Orientation.signs box19941_24_gram1_run0 0 0 3 11 (-117496996729816) true = box19941_24_gram1_right := by decide +kernel

def box19941_24_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_24_gram2_run0 : Option (Grid 12) := box19941_24_gram2_run0Rows.map Grid.ofRows
theorem box19941_24_gram2_run0_eq : (box19941_24_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_24_gram2_run0 := by decide +kernel

theorem box19941_24_gram2_run : box19941_24_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_24_gram2_run0 :=
  box19941_24_gram2_run0_eq

def box19941_24_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram2_run0 0 0 4 11 (117496996729815) false).map Grid.toRows)
def box19941_24_gram2_left : Option (Grid 12) := box19941_24_gram2_leftRows.map Grid.ofRows
theorem box19941_24_gram2_left_eq : splitChild? row19941Orientation.signs box19941_24_gram2_run0 0 0 4 11 (117496996729815) false = box19941_24_gram2_left := by decide +kernel

def box19941_24_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram2_run0 0 0 4 11 (117496996729815) true).map Grid.toRows)
def box19941_24_gram2_right : Option (Grid 12) := box19941_24_gram2_rightRows.map Grid.ofRows
theorem box19941_24_gram2_right_eq : splitChild? row19941Orientation.signs box19941_24_gram2_run0 0 0 4 11 (117496996729815) true = box19941_24_gram2_right := by decide +kernel

theorem box19941_24_gram3_run : box19941_24_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram2_left

def box19941_24_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram2_left 0 0 1 11 (72042579107136) false).map Grid.toRows)
def box19941_24_gram3_left : Option (Grid 12) := box19941_24_gram3_leftRows.map Grid.ofRows
theorem box19941_24_gram3_left_eq : splitChild? row19941Orientation.signs box19941_24_gram2_left 0 0 1 11 (72042579107136) false = box19941_24_gram3_left := by decide +kernel

def box19941_24_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram2_left 0 0 1 11 (72042579107136) true).map Grid.toRows)
def box19941_24_gram3_right : Option (Grid 12) := box19941_24_gram3_rightRows.map Grid.ofRows
theorem box19941_24_gram3_right_eq : splitChild? row19941Orientation.signs box19941_24_gram2_left 0 0 1 11 (72042579107136) true = box19941_24_gram3_right := by decide +kernel

theorem box19941_24_gram4_run : box19941_24_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram3_left

def box19941_24_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram3_left 0 0 3 11 (-162951414352495) false).map Grid.toRows)
def box19941_24_gram4_left : Option (Grid 12) := box19941_24_gram4_leftRows.map Grid.ofRows
theorem box19941_24_gram4_left_eq : splitChild? row19941Orientation.signs box19941_24_gram3_left 0 0 3 11 (-162951414352495) false = box19941_24_gram4_left := by decide +kernel

def box19941_24_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram3_left 0 0 3 11 (-162951414352495) true).map Grid.toRows)
def box19941_24_gram4_right : Option (Grid 12) := box19941_24_gram4_rightRows.map Grid.ofRows
theorem box19941_24_gram4_right_eq : splitChild? row19941Orientation.signs box19941_24_gram3_left 0 0 3 11 (-162951414352495) true = box19941_24_gram4_right := by decide +kernel

theorem box19941_24_gram12_run : box19941_24_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram4_right

def box19941_24_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram4_right 0 0 4 11 (72042579107136) false).map Grid.toRows)
def box19941_24_gram12_left : Option (Grid 12) := box19941_24_gram12_leftRows.map Grid.ofRows
theorem box19941_24_gram12_left_eq : splitChild? row19941Orientation.signs box19941_24_gram4_right 0 0 4 11 (72042579107136) false = box19941_24_gram12_left := by decide +kernel

def box19941_24_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram4_right 0 0 4 11 (72042579107136) true).map Grid.toRows)
def box19941_24_gram12_right : Option (Grid 12) := box19941_24_gram12_rightRows.map Grid.ofRows
theorem box19941_24_gram12_right_eq : splitChild? row19941Orientation.signs box19941_24_gram4_right 0 0 4 11 (72042579107136) true = box19941_24_gram12_right := by decide +kernel

theorem box19941_24_gram13_run : box19941_24_gram12_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram12_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram12_left

def box19941_24_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram12_left 0 0 3 11 (-140224205541156) false).map Grid.toRows)
def box19941_24_gram13_left : Option (Grid 12) := box19941_24_gram13_leftRows.map Grid.ofRows
theorem box19941_24_gram13_left_eq : splitChild? row19941Orientation.signs box19941_24_gram12_left 0 0 3 11 (-140224205541156) false = box19941_24_gram13_left := by decide +kernel

def box19941_24_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram12_left 0 0 3 11 (-140224205541156) true).map Grid.toRows)
def box19941_24_gram13_right : Option (Grid 12) := box19941_24_gram13_rightRows.map Grid.ofRows
theorem box19941_24_gram13_right_eq : splitChild? row19941Orientation.signs box19941_24_gram12_left 0 0 3 11 (-140224205541156) true = box19941_24_gram13_right := by decide +kernel

theorem box19941_24_gram49_run : box19941_24_gram13_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram13_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram13_right

def box19941_24_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram13_right 0 0 1 11 (49315370295797) false).map Grid.toRows)
def box19941_24_gram49_left : Option (Grid 12) := box19941_24_gram49_leftRows.map Grid.ofRows
theorem box19941_24_gram49_left_eq : splitChild? row19941Orientation.signs box19941_24_gram13_right 0 0 1 11 (49315370295797) false = box19941_24_gram49_left := by decide +kernel

def box19941_24_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram13_right 0 0 1 11 (49315370295797) true).map Grid.toRows)
def box19941_24_gram49_right : Option (Grid 12) := box19941_24_gram49_rightRows.map Grid.ofRows
theorem box19941_24_gram49_right_eq : splitChild? row19941Orientation.signs box19941_24_gram13_right 0 0 1 11 (49315370295797) true = box19941_24_gram49_right := by decide +kernel

def box19941_24_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram49_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_24_gram50_run0 : Option (Grid 12) := box19941_24_gram50_run0Rows.map Grid.ofRows
theorem box19941_24_gram50_run0_eq : (box19941_24_gram49_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_24_gram50_run0 := by decide +kernel

theorem box19941_24_gram50_run : box19941_24_gram49_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_24_gram50_run0 :=
  box19941_24_gram50_run0_eq

def box19941_24_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram50_run0 0 0 4 11 (49315370295797) false).map Grid.toRows)
def box19941_24_gram50_left : Option (Grid 12) := box19941_24_gram50_leftRows.map Grid.ofRows
theorem box19941_24_gram50_left_eq : splitChild? row19941Orientation.signs box19941_24_gram50_run0 0 0 4 11 (49315370295797) false = box19941_24_gram50_left := by decide +kernel

def box19941_24_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram50_run0 0 0 4 11 (49315370295797) true).map Grid.toRows)
def box19941_24_gram50_right : Option (Grid 12) := box19941_24_gram50_rightRows.map Grid.ofRows
theorem box19941_24_gram50_right_eq : splitChild? row19941Orientation.signs box19941_24_gram50_run0 0 0 4 11 (49315370295797) true = box19941_24_gram50_right := by decide +kernel

theorem box19941_24_gram79_run : box19941_24_gram49_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram49_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram49_right

def box19941_24_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram49_right 0 0 4 11 (49315370295797) false).map Grid.toRows)
def box19941_24_gram79_left : Option (Grid 12) := box19941_24_gram79_leftRows.map Grid.ofRows
theorem box19941_24_gram79_left_eq : splitChild? row19941Orientation.signs box19941_24_gram49_right 0 0 4 11 (49315370295797) false = box19941_24_gram79_left := by decide +kernel

def box19941_24_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram49_right 0 0 4 11 (49315370295797) true).map Grid.toRows)
def box19941_24_gram79_right : Option (Grid 12) := box19941_24_gram79_rightRows.map Grid.ofRows
theorem box19941_24_gram79_right_eq : splitChild? row19941Orientation.signs box19941_24_gram49_right 0 0 4 11 (49315370295797) true = box19941_24_gram79_right := by decide +kernel

theorem box19941_24_gram80_run : box19941_24_gram79_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram79_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram79_left

def box19941_24_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram79_left 0 0 3 11 (-128860601135486) false).map Grid.toRows)
def box19941_24_gram80_left : Option (Grid 12) := box19941_24_gram80_leftRows.map Grid.ofRows
theorem box19941_24_gram80_left_eq : splitChild? row19941Orientation.signs box19941_24_gram79_left 0 0 3 11 (-128860601135486) false = box19941_24_gram80_left := by decide +kernel

def box19941_24_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram79_left 0 0 3 11 (-128860601135486) true).map Grid.toRows)
def box19941_24_gram80_right : Option (Grid 12) := box19941_24_gram80_rightRows.map Grid.ofRows
theorem box19941_24_gram80_right_eq : splitChild? row19941Orientation.signs box19941_24_gram79_left 0 0 3 11 (-128860601135486) true = box19941_24_gram80_right := by decide +kernel

theorem box19941_24_gram169_run : box19941_24_gram3_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram3_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram3_right

def box19941_24_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram3_right 0 0 4 11 (72042579107136) false).map Grid.toRows)
def box19941_24_gram169_left : Option (Grid 12) := box19941_24_gram169_leftRows.map Grid.ofRows
theorem box19941_24_gram169_left_eq : splitChild? row19941Orientation.signs box19941_24_gram3_right 0 0 4 11 (72042579107136) false = box19941_24_gram169_left := by decide +kernel

def box19941_24_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram3_right 0 0 4 11 (72042579107136) true).map Grid.toRows)
def box19941_24_gram169_right : Option (Grid 12) := box19941_24_gram169_rightRows.map Grid.ofRows
theorem box19941_24_gram169_right_eq : splitChild? row19941Orientation.signs box19941_24_gram3_right 0 0 4 11 (72042579107136) true = box19941_24_gram169_right := by decide +kernel

def box19941_24_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_24_gram221_run0 : Option (Grid 12) := box19941_24_gram221_run0Rows.map Grid.ofRows
theorem box19941_24_gram221_run0_eq : (box19941_24_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_24_gram221_run0 := by decide +kernel

theorem box19941_24_gram221_run : box19941_24_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_24_gram221_run0 :=
  box19941_24_gram221_run0_eq

def box19941_24_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram221_run0 0 0 4 11 (117496996729815) false).map Grid.toRows)
def box19941_24_gram221_left : Option (Grid 12) := box19941_24_gram221_leftRows.map Grid.ofRows
theorem box19941_24_gram221_left_eq : splitChild? row19941Orientation.signs box19941_24_gram221_run0 0 0 4 11 (117496996729815) false = box19941_24_gram221_left := by decide +kernel

def box19941_24_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram221_run0 0 0 4 11 (117496996729815) true).map Grid.toRows)
def box19941_24_gram221_right : Option (Grid 12) := box19941_24_gram221_rightRows.map Grid.ofRows
theorem box19941_24_gram221_right_eq : splitChild? row19941Orientation.signs box19941_24_gram221_run0 0 0 4 11 (117496996729815) true = box19941_24_gram221_right := by decide +kernel

theorem box19941_24_gram222_run : box19941_24_gram221_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram221_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram221_left

def box19941_24_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram221_left 0 0 3 11 (-72042579107137) false).map Grid.toRows)
def box19941_24_gram222_left : Option (Grid 12) := box19941_24_gram222_leftRows.map Grid.ofRows
theorem box19941_24_gram222_left_eq : splitChild? row19941Orientation.signs box19941_24_gram221_left 0 0 3 11 (-72042579107137) false = box19941_24_gram222_left := by decide +kernel

def box19941_24_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram221_left 0 0 3 11 (-72042579107137) true).map Grid.toRows)
def box19941_24_gram222_right : Option (Grid 12) := box19941_24_gram222_rightRows.map Grid.ofRows
theorem box19941_24_gram222_right_eq : splitChild? row19941Orientation.signs box19941_24_gram221_left 0 0 3 11 (-72042579107137) true = box19941_24_gram222_right := by decide +kernel

theorem box19941_24_gram223_run : box19941_24_gram222_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram222_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram222_left

def box19941_24_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram222_left 0 0 1 11 (72042579107136) false).map Grid.toRows)
def box19941_24_gram223_left : Option (Grid 12) := box19941_24_gram223_leftRows.map Grid.ofRows
theorem box19941_24_gram223_left_eq : splitChild? row19941Orientation.signs box19941_24_gram222_left 0 0 1 11 (72042579107136) false = box19941_24_gram223_left := by decide +kernel

def box19941_24_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram222_left 0 0 1 11 (72042579107136) true).map Grid.toRows)
def box19941_24_gram223_right : Option (Grid 12) := box19941_24_gram223_rightRows.map Grid.ofRows
theorem box19941_24_gram223_right_eq : splitChild? row19941Orientation.signs box19941_24_gram222_left 0 0 1 11 (72042579107136) true = box19941_24_gram223_right := by decide +kernel

theorem box19941_24_gram267_run : box19941_24_gram223_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram223_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram223_right

def box19941_24_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram223_right 0 0 4 11 (72042579107136) false).map Grid.toRows)
def box19941_24_gram267_left : Option (Grid 12) := box19941_24_gram267_leftRows.map Grid.ofRows
theorem box19941_24_gram267_left_eq : splitChild? row19941Orientation.signs box19941_24_gram223_right 0 0 4 11 (72042579107136) false = box19941_24_gram267_left := by decide +kernel

def box19941_24_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram223_right 0 0 4 11 (72042579107136) true).map Grid.toRows)
def box19941_24_gram267_right : Option (Grid 12) := box19941_24_gram267_rightRows.map Grid.ofRows
theorem box19941_24_gram267_right_eq : splitChild? row19941Orientation.signs box19941_24_gram223_right 0 0 4 11 (72042579107136) true = box19941_24_gram267_right := by decide +kernel

theorem box19941_24_gram268_run : box19941_24_gram267_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram267_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram267_left

def box19941_24_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram267_left 0 0 1 11 (94769787918475) false).map Grid.toRows)
def box19941_24_gram268_left : Option (Grid 12) := box19941_24_gram268_leftRows.map Grid.ofRows
theorem box19941_24_gram268_left_eq : splitChild? row19941Orientation.signs box19941_24_gram267_left 0 0 1 11 (94769787918475) false = box19941_24_gram268_left := by decide +kernel

def box19941_24_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram267_left 0 0 1 11 (94769787918475) true).map Grid.toRows)
def box19941_24_gram268_right : Option (Grid 12) := box19941_24_gram268_rightRows.map Grid.ofRows
theorem box19941_24_gram268_right_eq : splitChild? row19941Orientation.signs box19941_24_gram267_left 0 0 1 11 (94769787918475) true = box19941_24_gram268_right := by decide +kernel

def box19941_24_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram268_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
def box19941_24_gram269_run0 : Option (Grid 12) := box19941_24_gram269_run0Rows.map Grid.ofRows
theorem box19941_24_gram269_run0_eq : (box19941_24_gram268_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_24_gram269_run0 := by decide +kernel

theorem box19941_24_gram269_run : box19941_24_gram268_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_24_gram269_run0 :=
  box19941_24_gram269_run0_eq

def box19941_24_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram269_run0 0 0 3 11 (-94769787918477) false).map Grid.toRows)
def box19941_24_gram269_left : Option (Grid 12) := box19941_24_gram269_leftRows.map Grid.ofRows
theorem box19941_24_gram269_left_eq : splitChild? row19941Orientation.signs box19941_24_gram269_run0 0 0 3 11 (-94769787918477) false = box19941_24_gram269_left := by decide +kernel

def box19941_24_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram269_run0 0 0 3 11 (-94769787918477) true).map Grid.toRows)
def box19941_24_gram269_right : Option (Grid 12) := box19941_24_gram269_rightRows.map Grid.ofRows
theorem box19941_24_gram269_right_eq : splitChild? row19941Orientation.signs box19941_24_gram269_run0 0 0 3 11 (-94769787918477) true = box19941_24_gram269_right := by decide +kernel

theorem box19941_24_gram270_run : box19941_24_gram269_left.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram269_left :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram269_left

def box19941_24_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram269_left 0 0 4 11 (49315370295797) false).map Grid.toRows)
def box19941_24_gram270_left : Option (Grid 12) := box19941_24_gram270_leftRows.map Grid.ofRows
theorem box19941_24_gram270_left_eq : splitChild? row19941Orientation.signs box19941_24_gram269_left 0 0 4 11 (49315370295797) false = box19941_24_gram270_left := by decide +kernel

def box19941_24_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram269_left 0 0 4 11 (49315370295797) true).map Grid.toRows)
def box19941_24_gram270_right : Option (Grid 12) := box19941_24_gram270_rightRows.map Grid.ofRows
theorem box19941_24_gram270_right_eq : splitChild? row19941Orientation.signs box19941_24_gram269_left 0 0 4 11 (49315370295797) true = box19941_24_gram270_right := by decide +kernel

def box19941_24_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram0_right.bind (run row19941Orientation.signs 15 0x65716032b251213061204210321072536153215360526032502121303210))).map Grid.toRows)
def box19941_24_gram390_run0 : Option (Grid 12) := box19941_24_gram390_run0Rows.map Grid.ofRows
theorem box19941_24_gram390_run0_eq : (box19941_24_gram0_right.bind (run row19941Orientation.signs 15 0x65716032b251213061204210321072536153215360526032502121303210)) = box19941_24_gram390_run0 := by decide +kernel

theorem box19941_24_gram390_run : box19941_24_gram0_right.bind (run row19941Orientation.signs 15 0x65716032b251213061204210321072536153215360526032502121303210) = box19941_24_gram390_run0 :=
  box19941_24_gram390_run0_eq

def box19941_24_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram390_run0 0 0 4 11 (117496996729815) false).map Grid.toRows)
def box19941_24_gram390_left : Option (Grid 12) := box19941_24_gram390_leftRows.map Grid.ofRows
theorem box19941_24_gram390_left_eq : splitChild? row19941Orientation.signs box19941_24_gram390_run0 0 0 4 11 (117496996729815) false = box19941_24_gram390_left := by decide +kernel

def box19941_24_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram390_run0 0 0 4 11 (117496996729815) true).map Grid.toRows)
def box19941_24_gram390_right : Option (Grid 12) := box19941_24_gram390_rightRows.map Grid.ofRows
theorem box19941_24_gram390_right_eq : splitChild? row19941Orientation.signs box19941_24_gram390_run0 0 0 4 11 (117496996729815) true = box19941_24_gram390_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
