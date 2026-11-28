module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box21995_14_start : Option (Grid 12) := box21995_14_startRows.map Grid.ofRows
theorem box21995_14_start_eq : (some (angleStart row21995Pattern row21995Cuts (208959985835573, 209329421742506))) = box21995_14_start := by decide +kernel

def box21995_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_start.bind (run row21995Orientation.signs 7 0x8051502121303210215321303210))).map Grid.toRows)
def box21995_14_gram0_run0 : Option (Grid 12) := box21995_14_gram0_run0Rows.map Grid.ofRows
theorem box21995_14_gram0_run0_eq : (box21995_14_start.bind (run row21995Orientation.signs 7 0x8051502121303210215321303210)) = box21995_14_gram0_run0 := by decide +kernel

theorem box21995_14_gram0_run : box21995_14_start.bind (run row21995Orientation.signs 7 0x8051502121303210215321303210) = box21995_14_gram0_run0 :=
  box21995_14_gram0_run0_eq

def box21995_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram0_run0 0 0 1 11 (115280204358797) false).map Grid.toRows)
def box21995_14_gram0_left : Option (Grid 12) := box21995_14_gram0_leftRows.map Grid.ofRows
theorem box21995_14_gram0_left_eq : splitChild? row21995Orientation.signs box21995_14_gram0_run0 0 0 1 11 (115280204358797) false = box21995_14_gram0_left := by decide +kernel

def box21995_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram0_run0 0 0 1 11 (115280204358797) true).map Grid.toRows)
def box21995_14_gram0_right : Option (Grid 12) := box21995_14_gram0_rightRows.map Grid.ofRows
theorem box21995_14_gram0_right_eq : splitChild? row21995Orientation.signs box21995_14_gram0_run0 0 0 1 11 (115280204358797) true = box21995_14_gram0_right := by decide +kernel

def box21995_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram0_left.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153))).map Grid.toRows)
def box21995_14_gram1_run0 : Option (Grid 12) := box21995_14_gram1_run0Rows.map Grid.ofRows
theorem box21995_14_gram1_run0_eq : (box21995_14_gram0_left.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153)) = box21995_14_gram1_run0 := by decide +kernel

theorem box21995_14_gram1_run : box21995_14_gram0_left.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153) = box21995_14_gram1_run0 :=
  box21995_14_gram1_run0_eq

def box21995_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram1_run0 0 0 1 11 (72029283308753) false).map Grid.toRows)
def box21995_14_gram1_left : Option (Grid 12) := box21995_14_gram1_leftRows.map Grid.ofRows
theorem box21995_14_gram1_left_eq : splitChild? row21995Orientation.signs box21995_14_gram1_run0 0 0 1 11 (72029283308753) false = box21995_14_gram1_left := by decide +kernel

def box21995_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram1_run0 0 0 1 11 (72029283308753) true).map Grid.toRows)
def box21995_14_gram1_right : Option (Grid 12) := box21995_14_gram1_rightRows.map Grid.ofRows
theorem box21995_14_gram1_right_eq : splitChild? row21995Orientation.signs box21995_14_gram1_run0 0 0 1 11 (72029283308753) true = box21995_14_gram1_right := by decide +kernel

theorem box21995_14_gram2_run : box21995_14_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram1_left

def box21995_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram1_left 0 0 0 5 (166362283954900) false).map Grid.toRows)
def box21995_14_gram2_left : Option (Grid 12) := box21995_14_gram2_leftRows.map Grid.ofRows
theorem box21995_14_gram2_left_eq : splitChild? row21995Orientation.signs box21995_14_gram1_left 0 0 0 5 (166362283954900) false = box21995_14_gram2_left := by decide +kernel

def box21995_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram1_left 0 0 0 5 (166362283954900) true).map Grid.toRows)
def box21995_14_gram2_right : Option (Grid 12) := box21995_14_gram2_rightRows.map Grid.ofRows
theorem box21995_14_gram2_right_eq : splitChild? row21995Orientation.signs box21995_14_gram1_left 0 0 0 5 (166362283954900) true = box21995_14_gram2_right := by decide +kernel

theorem box21995_14_gram4_run : box21995_14_gram2_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram2_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram2_right

def box21995_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram2_right 0 0 1 11 (50403822783731) false).map Grid.toRows)
def box21995_14_gram4_left : Option (Grid 12) := box21995_14_gram4_leftRows.map Grid.ofRows
theorem box21995_14_gram4_left_eq : splitChild? row21995Orientation.signs box21995_14_gram2_right 0 0 1 11 (50403822783731) false = box21995_14_gram4_left := by decide +kernel

def box21995_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram2_right 0 0 1 11 (50403822783731) true).map Grid.toRows)
def box21995_14_gram4_right : Option (Grid 12) := box21995_14_gram4_rightRows.map Grid.ofRows
theorem box21995_14_gram4_right_eq : splitChild? row21995Orientation.signs box21995_14_gram2_right 0 0 1 11 (50403822783731) true = box21995_14_gram4_right := by decide +kernel

theorem box21995_14_gram12_run : box21995_14_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram4_right

def box21995_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram4_right 0 0 0 5 (187845852848703) false).map Grid.toRows)
def box21995_14_gram12_left : Option (Grid 12) := box21995_14_gram12_leftRows.map Grid.ofRows
theorem box21995_14_gram12_left_eq : splitChild? row21995Orientation.signs box21995_14_gram4_right 0 0 0 5 (187845852848703) false = box21995_14_gram12_left := by decide +kernel

def box21995_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram4_right 0 0 0 5 (187845852848703) true).map Grid.toRows)
def box21995_14_gram12_right : Option (Grid 12) := box21995_14_gram12_rightRows.map Grid.ofRows
theorem box21995_14_gram12_right_eq : splitChild? row21995Orientation.signs box21995_14_gram4_right 0 0 0 5 (187845852848703) true = box21995_14_gram12_right := by decide +kernel

def box21995_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram12_left.bind (run row21995Orientation.signs 7 0x2130b7203210b251b05180512150))).map Grid.toRows)
def box21995_14_gram13_run0 : Option (Grid 12) := box21995_14_gram13_run0Rows.map Grid.ofRows
theorem box21995_14_gram13_run0_eq : (box21995_14_gram12_left.bind (run row21995Orientation.signs 7 0x2130b7203210b251b05180512150)) = box21995_14_gram13_run0 := by decide +kernel

theorem box21995_14_gram13_run : box21995_14_gram12_left.bind (run row21995Orientation.signs 7 0x2130b7203210b251b05180512150) = box21995_14_gram13_run0 :=
  box21995_14_gram13_run0_eq

def box21995_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram13_run0 0 0 1 11 (61216553046242) false).map Grid.toRows)
def box21995_14_gram13_left : Option (Grid 12) := box21995_14_gram13_leftRows.map Grid.ofRows
theorem box21995_14_gram13_left_eq : splitChild? row21995Orientation.signs box21995_14_gram13_run0 0 0 1 11 (61216553046242) false = box21995_14_gram13_left := by decide +kernel

def box21995_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram13_run0 0 0 1 11 (61216553046242) true).map Grid.toRows)
def box21995_14_gram13_right : Option (Grid 12) := box21995_14_gram13_rightRows.map Grid.ofRows
theorem box21995_14_gram13_right_eq : splitChild? row21995Orientation.signs box21995_14_gram13_run0 0 0 1 11 (61216553046242) true = box21995_14_gram13_right := by decide +kernel

theorem box21995_14_gram61_run : box21995_14_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram1_right

def box21995_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram1_right 0 0 0 5 (166362283954900) false).map Grid.toRows)
def box21995_14_gram61_left : Option (Grid 12) := box21995_14_gram61_leftRows.map Grid.ofRows
theorem box21995_14_gram61_left_eq : splitChild? row21995Orientation.signs box21995_14_gram1_right 0 0 0 5 (166362283954900) false = box21995_14_gram61_left := by decide +kernel

def box21995_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram1_right 0 0 0 5 (166362283954900) true).map Grid.toRows)
def box21995_14_gram61_right : Option (Grid 12) := box21995_14_gram61_rightRows.map Grid.ofRows
theorem box21995_14_gram61_right_eq : splitChild? row21995Orientation.signs box21995_14_gram1_right 0 0 0 5 (166362283954900) true = box21995_14_gram61_right := by decide +kernel

theorem box21995_14_gram63_run : box21995_14_gram61_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram61_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram61_right

def box21995_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram61_right 0 0 1 11 (93654743833775) false).map Grid.toRows)
def box21995_14_gram63_left : Option (Grid 12) := box21995_14_gram63_leftRows.map Grid.ofRows
theorem box21995_14_gram63_left_eq : splitChild? row21995Orientation.signs box21995_14_gram61_right 0 0 1 11 (93654743833775) false = box21995_14_gram63_left := by decide +kernel

def box21995_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram61_right 0 0 1 11 (93654743833775) true).map Grid.toRows)
def box21995_14_gram63_right : Option (Grid 12) := box21995_14_gram63_rightRows.map Grid.ofRows
theorem box21995_14_gram63_right_eq : splitChild? row21995Orientation.signs box21995_14_gram61_right 0 0 1 11 (93654743833775) true = box21995_14_gram63_right := by decide +kernel

theorem box21995_14_gram64_run : box21995_14_gram63_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram63_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram63_left

def box21995_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram63_left 0 0 0 5 (187845852848703) false).map Grid.toRows)
def box21995_14_gram64_left : Option (Grid 12) := box21995_14_gram64_leftRows.map Grid.ofRows
theorem box21995_14_gram64_left_eq : splitChild? row21995Orientation.signs box21995_14_gram63_left 0 0 0 5 (187845852848703) false = box21995_14_gram64_left := by decide +kernel

def box21995_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram63_left 0 0 0 5 (187845852848703) true).map Grid.toRows)
def box21995_14_gram64_right : Option (Grid 12) := box21995_14_gram64_rightRows.map Grid.ofRows
theorem box21995_14_gram64_right_eq : splitChild? row21995Orientation.signs box21995_14_gram63_left 0 0 0 5 (187845852848703) true = box21995_14_gram64_right := by decide +kernel

def box21995_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram64_left.bind (run row21995Orientation.signs 6 0xb720b25121303210b0512150))).map Grid.toRows)
def box21995_14_gram65_run0 : Option (Grid 12) := box21995_14_gram65_run0Rows.map Grid.ofRows
theorem box21995_14_gram65_run0_eq : (box21995_14_gram64_left.bind (run row21995Orientation.signs 6 0xb720b25121303210b0512150)) = box21995_14_gram65_run0 := by decide +kernel

theorem box21995_14_gram65_run : box21995_14_gram64_left.bind (run row21995Orientation.signs 6 0xb720b25121303210b0512150) = box21995_14_gram65_run0 :=
  box21995_14_gram65_run0_eq

def box21995_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram65_run0 0 0 1 11 (82842013571264) false).map Grid.toRows)
def box21995_14_gram65_left : Option (Grid 12) := box21995_14_gram65_leftRows.map Grid.ofRows
theorem box21995_14_gram65_left_eq : splitChild? row21995Orientation.signs box21995_14_gram65_run0 0 0 1 11 (82842013571264) false = box21995_14_gram65_left := by decide +kernel

def box21995_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram65_run0 0 0 1 11 (82842013571264) true).map Grid.toRows)
def box21995_14_gram65_right : Option (Grid 12) := box21995_14_gram65_rightRows.map Grid.ofRows
theorem box21995_14_gram65_right_eq : splitChild? row21995Orientation.signs box21995_14_gram65_run0 0 0 1 11 (82842013571264) true = box21995_14_gram65_right := by decide +kernel

theorem box21995_14_gram66_run : box21995_14_gram65_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram65_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram65_left

def box21995_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram65_left 0 0 0 5 (177104068401801) false).map Grid.toRows)
def box21995_14_gram66_left : Option (Grid 12) := box21995_14_gram66_leftRows.map Grid.ofRows
theorem box21995_14_gram66_left_eq : splitChild? row21995Orientation.signs box21995_14_gram65_left 0 0 0 5 (177104068401801) false = box21995_14_gram66_left := by decide +kernel

def box21995_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram65_left 0 0 0 5 (177104068401801) true).map Grid.toRows)
def box21995_14_gram66_right : Option (Grid 12) := box21995_14_gram66_rightRows.map Grid.ofRows
theorem box21995_14_gram66_right_eq : splitChild? row21995Orientation.signs box21995_14_gram65_left 0 0 0 5 (177104068401801) true = box21995_14_gram66_right := by decide +kernel

theorem box21995_14_gram91_run : box21995_14_gram65_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram65_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram65_right

def box21995_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram65_right 0 0 0 5 (177104068401801) false).map Grid.toRows)
def box21995_14_gram91_left : Option (Grid 12) := box21995_14_gram91_leftRows.map Grid.ofRows
theorem box21995_14_gram91_left_eq : splitChild? row21995Orientation.signs box21995_14_gram65_right 0 0 0 5 (177104068401801) false = box21995_14_gram91_left := by decide +kernel

def box21995_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram65_right 0 0 0 5 (177104068401801) true).map Grid.toRows)
def box21995_14_gram91_right : Option (Grid 12) := box21995_14_gram91_rightRows.map Grid.ofRows
theorem box21995_14_gram91_right_eq : splitChild? row21995Orientation.signs box21995_14_gram65_right 0 0 0 5 (177104068401801) true = box21995_14_gram91_right := by decide +kernel

def box21995_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram91_right.bind (run row21995Orientation.signs 2 0xb720b251))).map Grid.toRows)
def box21995_14_gram103_run0 : Option (Grid 12) := box21995_14_gram103_run0Rows.map Grid.ofRows
theorem box21995_14_gram103_run0_eq : (box21995_14_gram91_right.bind (run row21995Orientation.signs 2 0xb720b251)) = box21995_14_gram103_run0 := by decide +kernel

theorem box21995_14_gram103_run : box21995_14_gram91_right.bind (run row21995Orientation.signs 2 0xb720b251) = box21995_14_gram103_run0 :=
  box21995_14_gram103_run0_eq

def box21995_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram103_run0 0 0 1 11 (88248378702519) false).map Grid.toRows)
def box21995_14_gram103_left : Option (Grid 12) := box21995_14_gram103_leftRows.map Grid.ofRows
theorem box21995_14_gram103_left_eq : splitChild? row21995Orientation.signs box21995_14_gram103_run0 0 0 1 11 (88248378702519) false = box21995_14_gram103_left := by decide +kernel

def box21995_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram103_run0 0 0 1 11 (88248378702519) true).map Grid.toRows)
def box21995_14_gram103_right : Option (Grid 12) := box21995_14_gram103_rightRows.map Grid.ofRows
theorem box21995_14_gram103_right_eq : splitChild? row21995Orientation.signs box21995_14_gram103_run0 0 0 1 11 (88248378702519) true = box21995_14_gram103_right := by decide +kernel

theorem box21995_14_gram132_run : box21995_14_gram64_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram64_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram64_right

def box21995_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram64_right 0 0 1 11 (82842013571264) false).map Grid.toRows)
def box21995_14_gram132_left : Option (Grid 12) := box21995_14_gram132_leftRows.map Grid.ofRows
theorem box21995_14_gram132_left_eq : splitChild? row21995Orientation.signs box21995_14_gram64_right 0 0 1 11 (82842013571264) false = box21995_14_gram132_left := by decide +kernel

def box21995_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram64_right 0 0 1 11 (82842013571264) true).map Grid.toRows)
def box21995_14_gram132_right : Option (Grid 12) := box21995_14_gram132_rightRows.map Grid.ofRows
theorem box21995_14_gram132_right_eq : splitChild? row21995Orientation.signs box21995_14_gram64_right 0 0 1 11 (82842013571264) true = box21995_14_gram132_right := by decide +kernel

theorem box21995_14_gram148_run : box21995_14_gram132_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram132_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram132_right

def box21995_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram132_right 0 0 0 5 (198587637295604) false).map Grid.toRows)
def box21995_14_gram148_left : Option (Grid 12) := box21995_14_gram148_leftRows.map Grid.ofRows
theorem box21995_14_gram148_left_eq : splitChild? row21995Orientation.signs box21995_14_gram132_right 0 0 0 5 (198587637295604) false = box21995_14_gram148_left := by decide +kernel

def box21995_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram132_right 0 0 0 5 (198587637295604) true).map Grid.toRows)
def box21995_14_gram148_right : Option (Grid 12) := box21995_14_gram148_rightRows.map Grid.ofRows
theorem box21995_14_gram148_right_eq : splitChild? row21995Orientation.signs box21995_14_gram132_right 0 0 0 5 (198587637295604) true = box21995_14_gram148_right := by decide +kernel

theorem box21995_14_gram175_run : box21995_14_gram63_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram63_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram63_right

def box21995_14_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram63_right 0 0 0 5 (187845852848703) false).map Grid.toRows)
def box21995_14_gram175_left : Option (Grid 12) := box21995_14_gram175_leftRows.map Grid.ofRows
theorem box21995_14_gram175_left_eq : splitChild? row21995Orientation.signs box21995_14_gram63_right 0 0 0 5 (187845852848703) false = box21995_14_gram175_left := by decide +kernel

def box21995_14_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram63_right 0 0 0 5 (187845852848703) true).map Grid.toRows)
def box21995_14_gram175_right : Option (Grid 12) := box21995_14_gram175_rightRows.map Grid.ofRows
theorem box21995_14_gram175_right_eq : splitChild? row21995Orientation.signs box21995_14_gram63_right 0 0 0 5 (187845852848703) true = box21995_14_gram175_right := by decide +kernel

theorem box21995_14_gram176_run : box21995_14_gram175_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram175_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram175_left

def box21995_14_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram175_left 0 0 1 11 (104467474096286) false).map Grid.toRows)
def box21995_14_gram176_left : Option (Grid 12) := box21995_14_gram176_leftRows.map Grid.ofRows
theorem box21995_14_gram176_left_eq : splitChild? row21995Orientation.signs box21995_14_gram175_left 0 0 1 11 (104467474096286) false = box21995_14_gram176_left := by decide +kernel

def box21995_14_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram175_left 0 0 1 11 (104467474096286) true).map Grid.toRows)
def box21995_14_gram176_right : Option (Grid 12) := box21995_14_gram176_rightRows.map Grid.ofRows
theorem box21995_14_gram176_right_eq : splitChild? row21995Orientation.signs box21995_14_gram175_left 0 0 1 11 (104467474096286) true = box21995_14_gram176_right := by decide +kernel

theorem box21995_14_gram177_run : box21995_14_gram176_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram176_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram176_left

def box21995_14_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram176_left 0 0 0 5 (177104068401801) false).map Grid.toRows)
def box21995_14_gram177_left : Option (Grid 12) := box21995_14_gram177_leftRows.map Grid.ofRows
theorem box21995_14_gram177_left_eq : splitChild? row21995Orientation.signs box21995_14_gram176_left 0 0 0 5 (177104068401801) false = box21995_14_gram177_left := by decide +kernel

def box21995_14_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram176_left 0 0 0 5 (177104068401801) true).map Grid.toRows)
def box21995_14_gram177_right : Option (Grid 12) := box21995_14_gram177_rightRows.map Grid.ofRows
theorem box21995_14_gram177_right_eq : splitChild? row21995Orientation.signs box21995_14_gram176_left 0 0 0 5 (177104068401801) true = box21995_14_gram177_right := by decide +kernel

theorem box21995_14_gram195_run : box21995_14_gram177_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram177_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram177_right

def box21995_14_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram177_right 0 0 1 11 (99061108965030) false).map Grid.toRows)
def box21995_14_gram195_left : Option (Grid 12) := box21995_14_gram195_leftRows.map Grid.ofRows
theorem box21995_14_gram195_left_eq : splitChild? row21995Orientation.signs box21995_14_gram177_right 0 0 1 11 (99061108965030) false = box21995_14_gram195_left := by decide +kernel

def box21995_14_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram177_right 0 0 1 11 (99061108965030) true).map Grid.toRows)
def box21995_14_gram195_right : Option (Grid 12) := box21995_14_gram195_rightRows.map Grid.ofRows
theorem box21995_14_gram195_right_eq : splitChild? row21995Orientation.signs box21995_14_gram177_right 0 0 1 11 (99061108965030) true = box21995_14_gram195_right := by decide +kernel

theorem box21995_14_gram226_run : box21995_14_gram176_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram176_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram176_right

def box21995_14_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram176_right 0 0 0 5 (177104068401801) false).map Grid.toRows)
def box21995_14_gram226_left : Option (Grid 12) := box21995_14_gram226_leftRows.map Grid.ofRows
theorem box21995_14_gram226_left_eq : splitChild? row21995Orientation.signs box21995_14_gram176_right 0 0 0 5 (177104068401801) false = box21995_14_gram226_left := by decide +kernel

def box21995_14_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram176_right 0 0 0 5 (177104068401801) true).map Grid.toRows)
def box21995_14_gram226_right : Option (Grid 12) := box21995_14_gram226_rightRows.map Grid.ofRows
theorem box21995_14_gram226_right_eq : splitChild? row21995Orientation.signs box21995_14_gram176_right 0 0 0 5 (177104068401801) true = box21995_14_gram226_right := by decide +kernel

theorem box21995_14_gram246_run : box21995_14_gram226_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram226_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram226_right

def box21995_14_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram226_right 0 0 1 11 (109873839227541) false).map Grid.toRows)
def box21995_14_gram246_left : Option (Grid 12) := box21995_14_gram246_leftRows.map Grid.ofRows
theorem box21995_14_gram246_left_eq : splitChild? row21995Orientation.signs box21995_14_gram226_right 0 0 1 11 (109873839227541) false = box21995_14_gram246_left := by decide +kernel

def box21995_14_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram226_right 0 0 1 11 (109873839227541) true).map Grid.toRows)
def box21995_14_gram246_right : Option (Grid 12) := box21995_14_gram246_rightRows.map Grid.ofRows
theorem box21995_14_gram246_right_eq : splitChild? row21995Orientation.signs box21995_14_gram226_right 0 0 1 11 (109873839227541) true = box21995_14_gram246_right := by decide +kernel

theorem box21995_14_gram277_run : box21995_14_gram175_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram175_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram175_right

def box21995_14_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram175_right 0 0 1 11 (104467474096286) false).map Grid.toRows)
def box21995_14_gram277_left : Option (Grid 12) := box21995_14_gram277_leftRows.map Grid.ofRows
theorem box21995_14_gram277_left_eq : splitChild? row21995Orientation.signs box21995_14_gram175_right 0 0 1 11 (104467474096286) false = box21995_14_gram277_left := by decide +kernel

def box21995_14_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram175_right 0 0 1 11 (104467474096286) true).map Grid.toRows)
def box21995_14_gram277_right : Option (Grid 12) := box21995_14_gram277_rightRows.map Grid.ofRows
theorem box21995_14_gram277_right_eq : splitChild? row21995Orientation.signs box21995_14_gram175_right 0 0 1 11 (104467474096286) true = box21995_14_gram277_right := by decide +kernel

theorem box21995_14_gram278_run : box21995_14_gram277_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram277_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram277_left

def box21995_14_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram277_left 0 0 0 5 (198587637295604) false).map Grid.toRows)
def box21995_14_gram278_left : Option (Grid 12) := box21995_14_gram278_leftRows.map Grid.ofRows
theorem box21995_14_gram278_left_eq : splitChild? row21995Orientation.signs box21995_14_gram277_left 0 0 0 5 (198587637295604) false = box21995_14_gram278_left := by decide +kernel

def box21995_14_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram277_left 0 0 0 5 (198587637295604) true).map Grid.toRows)
def box21995_14_gram278_right : Option (Grid 12) := box21995_14_gram278_rightRows.map Grid.ofRows
theorem box21995_14_gram278_right_eq : splitChild? row21995Orientation.signs box21995_14_gram277_left 0 0 0 5 (198587637295604) true = box21995_14_gram278_right := by decide +kernel

def box21995_14_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram278_left.bind (run row21995Orientation.signs 1 0x8051))).map Grid.toRows)
def box21995_14_gram279_run0 : Option (Grid 12) := box21995_14_gram279_run0Rows.map Grid.ofRows
theorem box21995_14_gram279_run0_eq : (box21995_14_gram278_left.bind (run row21995Orientation.signs 1 0x8051)) = box21995_14_gram279_run0 := by decide +kernel

theorem box21995_14_gram279_run : box21995_14_gram278_left.bind (run row21995Orientation.signs 1 0x8051) = box21995_14_gram279_run0 :=
  box21995_14_gram279_run0_eq

def box21995_14_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram279_run0 0 0 1 11 (99061108965030) false).map Grid.toRows)
def box21995_14_gram279_left : Option (Grid 12) := box21995_14_gram279_leftRows.map Grid.ofRows
theorem box21995_14_gram279_left_eq : splitChild? row21995Orientation.signs box21995_14_gram279_run0 0 0 1 11 (99061108965030) false = box21995_14_gram279_left := by decide +kernel

def box21995_14_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram279_run0 0 0 1 11 (99061108965030) true).map Grid.toRows)
def box21995_14_gram279_right : Option (Grid 12) := box21995_14_gram279_rightRows.map Grid.ofRows
theorem box21995_14_gram279_right_eq : splitChild? row21995Orientation.signs box21995_14_gram279_run0 0 0 1 11 (99061108965030) true = box21995_14_gram279_right := by decide +kernel

def box21995_14_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram278_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
def box21995_14_gram310_run0 : Option (Grid 12) := box21995_14_gram310_run0Rows.map Grid.ofRows
theorem box21995_14_gram310_run0_eq : (box21995_14_gram278_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_14_gram310_run0 := by decide +kernel

theorem box21995_14_gram310_run : box21995_14_gram278_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_14_gram310_run0 :=
  box21995_14_gram310_run0_eq

def box21995_14_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram310_run0 0 0 1 11 (99061108965030) false).map Grid.toRows)
def box21995_14_gram310_left : Option (Grid 12) := box21995_14_gram310_leftRows.map Grid.ofRows
theorem box21995_14_gram310_left_eq : splitChild? row21995Orientation.signs box21995_14_gram310_run0 0 0 1 11 (99061108965030) false = box21995_14_gram310_left := by decide +kernel

def box21995_14_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram310_run0 0 0 1 11 (99061108965030) true).map Grid.toRows)
def box21995_14_gram310_right : Option (Grid 12) := box21995_14_gram310_rightRows.map Grid.ofRows
theorem box21995_14_gram310_right_eq : splitChild? row21995Orientation.signs box21995_14_gram310_run0 0 0 1 11 (99061108965030) true = box21995_14_gram310_right := by decide +kernel

theorem box21995_14_gram329_run : box21995_14_gram277_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram277_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram277_right

def box21995_14_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram277_right 0 0 0 5 (198587637295604) false).map Grid.toRows)
def box21995_14_gram329_left : Option (Grid 12) := box21995_14_gram329_leftRows.map Grid.ofRows
theorem box21995_14_gram329_left_eq : splitChild? row21995Orientation.signs box21995_14_gram277_right 0 0 0 5 (198587637295604) false = box21995_14_gram329_left := by decide +kernel

def box21995_14_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram277_right 0 0 0 5 (198587637295604) true).map Grid.toRows)
def box21995_14_gram329_right : Option (Grid 12) := box21995_14_gram329_rightRows.map Grid.ofRows
theorem box21995_14_gram329_right_eq : splitChild? row21995Orientation.signs box21995_14_gram277_right 0 0 0 5 (198587637295604) true = box21995_14_gram329_right := by decide +kernel

def box21995_14_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram329_left.bind (run row21995Orientation.signs 1 0x8051))).map Grid.toRows)
def box21995_14_gram330_run0 : Option (Grid 12) := box21995_14_gram330_run0Rows.map Grid.ofRows
theorem box21995_14_gram330_run0_eq : (box21995_14_gram329_left.bind (run row21995Orientation.signs 1 0x8051)) = box21995_14_gram330_run0 := by decide +kernel

theorem box21995_14_gram330_run : box21995_14_gram329_left.bind (run row21995Orientation.signs 1 0x8051) = box21995_14_gram330_run0 :=
  box21995_14_gram330_run0_eq

def box21995_14_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram330_run0 0 0 1 11 (109873839227541) false).map Grid.toRows)
def box21995_14_gram330_left : Option (Grid 12) := box21995_14_gram330_leftRows.map Grid.ofRows
theorem box21995_14_gram330_left_eq : splitChild? row21995Orientation.signs box21995_14_gram330_run0 0 0 1 11 (109873839227541) false = box21995_14_gram330_left := by decide +kernel

def box21995_14_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram330_run0 0 0 1 11 (109873839227541) true).map Grid.toRows)
def box21995_14_gram330_right : Option (Grid 12) := box21995_14_gram330_rightRows.map Grid.ofRows
theorem box21995_14_gram330_right_eq : splitChild? row21995Orientation.signs box21995_14_gram330_run0 0 0 1 11 (109873839227541) true = box21995_14_gram330_right := by decide +kernel

def box21995_14_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram329_right.bind (run row21995Orientation.signs 7 0x8021738582532153325021505310))).map Grid.toRows)
def box21995_14_gram361_run0 : Option (Grid 12) := box21995_14_gram361_run0Rows.map Grid.ofRows
theorem box21995_14_gram361_run0_eq : (box21995_14_gram329_right.bind (run row21995Orientation.signs 7 0x8021738582532153325021505310)) = box21995_14_gram361_run0 := by decide +kernel

theorem box21995_14_gram361_run : box21995_14_gram329_right.bind (run row21995Orientation.signs 7 0x8021738582532153325021505310) = box21995_14_gram361_run0 :=
  box21995_14_gram361_run0_eq

def box21995_14_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram361_run0 0 0 1 11 (109873839227541) false).map Grid.toRows)
def box21995_14_gram361_left : Option (Grid 12) := box21995_14_gram361_leftRows.map Grid.ofRows
theorem box21995_14_gram361_left_eq : splitChild? row21995Orientation.signs box21995_14_gram361_run0 0 0 1 11 (109873839227541) false = box21995_14_gram361_left := by decide +kernel

def box21995_14_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram361_run0 0 0 1 11 (109873839227541) true).map Grid.toRows)
def box21995_14_gram361_right : Option (Grid 12) := box21995_14_gram361_rightRows.map Grid.ofRows
theorem box21995_14_gram361_right_eq : splitChild? row21995Orientation.signs box21995_14_gram361_run0 0 0 1 11 (109873839227541) true = box21995_14_gram361_right := by decide +kernel

def box21995_14_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram0_right.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153))).map Grid.toRows)
def box21995_14_gram384_run0 : Option (Grid 12) := box21995_14_gram384_run0Rows.map Grid.ofRows
theorem box21995_14_gram384_run0_eq : (box21995_14_gram0_right.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153)) = box21995_14_gram384_run0 := by decide +kernel

theorem box21995_14_gram384_run : box21995_14_gram0_right.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153) = box21995_14_gram384_run0 :=
  box21995_14_gram384_run0_eq

def box21995_14_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram384_run0 0 0 1 11 (158531125408841) false).map Grid.toRows)
def box21995_14_gram384_left : Option (Grid 12) := box21995_14_gram384_leftRows.map Grid.ofRows
theorem box21995_14_gram384_left_eq : splitChild? row21995Orientation.signs box21995_14_gram384_run0 0 0 1 11 (158531125408841) false = box21995_14_gram384_left := by decide +kernel

def box21995_14_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram384_run0 0 0 1 11 (158531125408841) true).map Grid.toRows)
def box21995_14_gram384_right : Option (Grid 12) := box21995_14_gram384_rightRows.map Grid.ofRows
theorem box21995_14_gram384_right_eq : splitChild? row21995Orientation.signs box21995_14_gram384_run0 0 0 1 11 (158531125408841) true = box21995_14_gram384_right := by decide +kernel

theorem box21995_14_gram385_run : box21995_14_gram384_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram384_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram384_left

def box21995_14_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram384_left 0 0 0 5 (166362283954900) false).map Grid.toRows)
def box21995_14_gram385_left : Option (Grid 12) := box21995_14_gram385_leftRows.map Grid.ofRows
theorem box21995_14_gram385_left_eq : splitChild? row21995Orientation.signs box21995_14_gram384_left 0 0 0 5 (166362283954900) false = box21995_14_gram385_left := by decide +kernel

def box21995_14_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram384_left 0 0 0 5 (166362283954900) true).map Grid.toRows)
def box21995_14_gram385_right : Option (Grid 12) := box21995_14_gram385_rightRows.map Grid.ofRows
theorem box21995_14_gram385_right_eq : splitChild? row21995Orientation.signs box21995_14_gram384_left 0 0 0 5 (166362283954900) true = box21995_14_gram385_right := by decide +kernel

theorem box21995_14_gram387_run : box21995_14_gram385_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram385_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram385_right

def box21995_14_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram385_right 0 0 1 11 (136905664883819) false).map Grid.toRows)
def box21995_14_gram387_left : Option (Grid 12) := box21995_14_gram387_leftRows.map Grid.ofRows
theorem box21995_14_gram387_left_eq : splitChild? row21995Orientation.signs box21995_14_gram385_right 0 0 1 11 (136905664883819) false = box21995_14_gram387_left := by decide +kernel

def box21995_14_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram385_right 0 0 1 11 (136905664883819) true).map Grid.toRows)
def box21995_14_gram387_right : Option (Grid 12) := box21995_14_gram387_rightRows.map Grid.ofRows
theorem box21995_14_gram387_right_eq : splitChild? row21995Orientation.signs box21995_14_gram385_right 0 0 1 11 (136905664883819) true = box21995_14_gram387_right := by decide +kernel

theorem box21995_14_gram388_run : box21995_14_gram387_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram387_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram387_left

def box21995_14_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram387_left 0 0 0 5 (187845852848703) false).map Grid.toRows)
def box21995_14_gram388_left : Option (Grid 12) := box21995_14_gram388_leftRows.map Grid.ofRows
theorem box21995_14_gram388_left_eq : splitChild? row21995Orientation.signs box21995_14_gram387_left 0 0 0 5 (187845852848703) false = box21995_14_gram388_left := by decide +kernel

def box21995_14_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram387_left 0 0 0 5 (187845852848703) true).map Grid.toRows)
def box21995_14_gram388_right : Option (Grid 12) := box21995_14_gram388_rightRows.map Grid.ofRows
theorem box21995_14_gram388_right_eq : splitChild? row21995Orientation.signs box21995_14_gram387_left 0 0 0 5 (187845852848703) true = box21995_14_gram388_right := by decide +kernel

def box21995_14_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram388_left.bind (run row21995Orientation.signs 1 0x8051))).map Grid.toRows)
def box21995_14_gram389_run0 : Option (Grid 12) := box21995_14_gram389_run0Rows.map Grid.ofRows
theorem box21995_14_gram389_run0_eq : (box21995_14_gram388_left.bind (run row21995Orientation.signs 1 0x8051)) = box21995_14_gram389_run0 := by decide +kernel

theorem box21995_14_gram389_run : box21995_14_gram388_left.bind (run row21995Orientation.signs 1 0x8051) = box21995_14_gram389_run0 :=
  box21995_14_gram389_run0_eq

def box21995_14_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram389_run0 0 0 1 11 (126092934621308) false).map Grid.toRows)
def box21995_14_gram389_left : Option (Grid 12) := box21995_14_gram389_leftRows.map Grid.ofRows
theorem box21995_14_gram389_left_eq : splitChild? row21995Orientation.signs box21995_14_gram389_run0 0 0 1 11 (126092934621308) false = box21995_14_gram389_left := by decide +kernel

def box21995_14_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram389_run0 0 0 1 11 (126092934621308) true).map Grid.toRows)
def box21995_14_gram389_right : Option (Grid 12) := box21995_14_gram389_rightRows.map Grid.ofRows
theorem box21995_14_gram389_right_eq : splitChild? row21995Orientation.signs box21995_14_gram389_run0 0 0 1 11 (126092934621308) true = box21995_14_gram389_right := by decide +kernel

theorem box21995_14_gram390_run : box21995_14_gram389_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram389_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram389_left

def box21995_14_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram389_left 0 0 0 5 (177104068401801) false).map Grid.toRows)
def box21995_14_gram390_left : Option (Grid 12) := box21995_14_gram390_leftRows.map Grid.ofRows
theorem box21995_14_gram390_left_eq : splitChild? row21995Orientation.signs box21995_14_gram389_left 0 0 0 5 (177104068401801) false = box21995_14_gram390_left := by decide +kernel

def box21995_14_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram389_left 0 0 0 5 (177104068401801) true).map Grid.toRows)
def box21995_14_gram390_right : Option (Grid 12) := box21995_14_gram390_rightRows.map Grid.ofRows
theorem box21995_14_gram390_right_eq : splitChild? row21995Orientation.signs box21995_14_gram389_left 0 0 0 5 (177104068401801) true = box21995_14_gram390_right := by decide +kernel

theorem box21995_14_gram402_run : box21995_14_gram390_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram390_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram390_right

def box21995_14_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram390_right 0 0 1 11 (120686569490052) false).map Grid.toRows)
def box21995_14_gram402_left : Option (Grid 12) := box21995_14_gram402_leftRows.map Grid.ofRows
theorem box21995_14_gram402_left_eq : splitChild? row21995Orientation.signs box21995_14_gram390_right 0 0 1 11 (120686569490052) false = box21995_14_gram402_left := by decide +kernel

def box21995_14_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram390_right 0 0 1 11 (120686569490052) true).map Grid.toRows)
def box21995_14_gram402_right : Option (Grid 12) := box21995_14_gram402_rightRows.map Grid.ofRows
theorem box21995_14_gram402_right_eq : splitChild? row21995Orientation.signs box21995_14_gram390_right 0 0 1 11 (120686569490052) true = box21995_14_gram402_right := by decide +kernel

theorem box21995_14_gram433_run : box21995_14_gram389_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram389_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram389_right

def box21995_14_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram389_right 0 0 0 5 (177104068401801) false).map Grid.toRows)
def box21995_14_gram433_left : Option (Grid 12) := box21995_14_gram433_leftRows.map Grid.ofRows
theorem box21995_14_gram433_left_eq : splitChild? row21995Orientation.signs box21995_14_gram389_right 0 0 0 5 (177104068401801) false = box21995_14_gram433_left := by decide +kernel

def box21995_14_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram389_right 0 0 0 5 (177104068401801) true).map Grid.toRows)
def box21995_14_gram433_right : Option (Grid 12) := box21995_14_gram433_rightRows.map Grid.ofRows
theorem box21995_14_gram433_right_eq : splitChild? row21995Orientation.signs box21995_14_gram389_right 0 0 0 5 (177104068401801) true = box21995_14_gram433_right := by decide +kernel

theorem box21995_14_gram450_run : box21995_14_gram388_right.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram388_right :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram388_right

def box21995_14_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram388_right 0 0 1 11 (126092934621308) false).map Grid.toRows)
def box21995_14_gram450_left : Option (Grid 12) := box21995_14_gram450_leftRows.map Grid.ofRows
theorem box21995_14_gram450_left_eq : splitChild? row21995Orientation.signs box21995_14_gram388_right 0 0 1 11 (126092934621308) false = box21995_14_gram450_left := by decide +kernel

def box21995_14_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram388_right 0 0 1 11 (126092934621308) true).map Grid.toRows)
def box21995_14_gram450_right : Option (Grid 12) := box21995_14_gram450_rightRows.map Grid.ofRows
theorem box21995_14_gram450_right_eq : splitChild? row21995Orientation.signs box21995_14_gram388_right 0 0 1 11 (126092934621308) true = box21995_14_gram450_right := by decide +kernel

def box21995_14_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram450_left.bind (run row21995Orientation.signs 3 0x809191b0b051))).map Grid.toRows)
def box21995_14_gram451_run0 : Option (Grid 12) := box21995_14_gram451_run0Rows.map Grid.ofRows
theorem box21995_14_gram451_run0_eq : (box21995_14_gram450_left.bind (run row21995Orientation.signs 3 0x809191b0b051)) = box21995_14_gram451_run0 := by decide +kernel

theorem box21995_14_gram451_run : box21995_14_gram450_left.bind (run row21995Orientation.signs 3 0x809191b0b051) = box21995_14_gram451_run0 :=
  box21995_14_gram451_run0_eq

def box21995_14_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram451_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
def box21995_14_gram451_left : Option (Grid 12) := box21995_14_gram451_leftRows.map Grid.ofRows
theorem box21995_14_gram451_left_eq : splitChild? row21995Orientation.signs box21995_14_gram451_run0 0 0 0 5 (198587637295604) false = box21995_14_gram451_left := by decide +kernel

def box21995_14_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram451_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
def box21995_14_gram451_right : Option (Grid 12) := box21995_14_gram451_rightRows.map Grid.ofRows
theorem box21995_14_gram451_right_eq : splitChild? row21995Orientation.signs box21995_14_gram451_run0 0 0 0 5 (198587637295604) true = box21995_14_gram451_right := by decide +kernel

theorem box21995_14_gram452_run : box21995_14_gram451_left.bind (run row21995Orientation.signs 0 0x0) = box21995_14_gram451_left :=
  run_from_zero row21995Orientation.signs 0 box21995_14_gram451_left

def box21995_14_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram451_left 0 0 1 11 (120686569490052) false).map Grid.toRows)
def box21995_14_gram452_left : Option (Grid 12) := box21995_14_gram452_leftRows.map Grid.ofRows
theorem box21995_14_gram452_left_eq : splitChild? row21995Orientation.signs box21995_14_gram451_left 0 0 1 11 (120686569490052) false = box21995_14_gram452_left := by decide +kernel

def box21995_14_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram451_left 0 0 1 11 (120686569490052) true).map Grid.toRows)
def box21995_14_gram452_right : Option (Grid 12) := box21995_14_gram452_rightRows.map Grid.ofRows
theorem box21995_14_gram452_right_eq : splitChild? row21995Orientation.signs box21995_14_gram451_left 0 0 1 11 (120686569490052) true = box21995_14_gram452_right := by decide +kernel

def box21995_14_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram450_right.bind (run row21995Orientation.signs 3 0x80b998b1b051))).map Grid.toRows)
def box21995_14_gram504_run0 : Option (Grid 12) := box21995_14_gram504_run0Rows.map Grid.ofRows
theorem box21995_14_gram504_run0_eq : (box21995_14_gram450_right.bind (run row21995Orientation.signs 3 0x80b998b1b051)) = box21995_14_gram504_run0 := by decide +kernel

theorem box21995_14_gram504_run : box21995_14_gram450_right.bind (run row21995Orientation.signs 3 0x80b998b1b051) = box21995_14_gram504_run0 :=
  box21995_14_gram504_run0_eq

def box21995_14_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram504_run0 0 0 0 5 (198587637295604) false).map Grid.toRows)
def box21995_14_gram504_left : Option (Grid 12) := box21995_14_gram504_leftRows.map Grid.ofRows
theorem box21995_14_gram504_left_eq : splitChild? row21995Orientation.signs box21995_14_gram504_run0 0 0 0 5 (198587637295604) false = box21995_14_gram504_left := by decide +kernel

def box21995_14_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram504_run0 0 0 0 5 (198587637295604) true).map Grid.toRows)
def box21995_14_gram504_right : Option (Grid 12) := box21995_14_gram504_rightRows.map Grid.ofRows
theorem box21995_14_gram504_right_eq : splitChild? row21995Orientation.signs box21995_14_gram504_run0 0 0 0 5 (198587637295604) true = box21995_14_gram504_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
