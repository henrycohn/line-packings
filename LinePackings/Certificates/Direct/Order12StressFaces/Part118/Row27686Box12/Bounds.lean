module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (206004498580110, 206189216533576)))).map Grid.toRows)
def box27686_12_start : Option (Grid 12) := box27686_12_startRows.map Grid.ofRows
theorem box27686_12_start_eq : (some (angleStart row27686Pattern row27686Cuts (206004498580110, 206189216533576))) = box27686_12_start := by decide +kernel

def box27686_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_start.bind (run row27686Orientation.signs 5 0x32102130321043909140))).map Grid.toRows)
def box27686_12_gram0_run0 : Option (Grid 12) := box27686_12_gram0_run0Rows.map Grid.ofRows
theorem box27686_12_gram0_run0_eq : (box27686_12_start.bind (run row27686Orientation.signs 5 0x32102130321043909140)) = box27686_12_gram0_run0 := by decide +kernel

theorem box27686_12_gram0_run : box27686_12_start.bind (run row27686Orientation.signs 5 0x32102130321043909140) = box27686_12_gram0_run0 :=
  box27686_12_gram0_run0_eq

def box27686_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram0_run0 0 0 3 7 (14287267407735) false).map Grid.toRows)
def box27686_12_gram0_left : Option (Grid 12) := box27686_12_gram0_leftRows.map Grid.ofRows
theorem box27686_12_gram0_left_eq : splitChild? row27686Orientation.signs box27686_12_gram0_run0 0 0 3 7 (14287267407735) false = box27686_12_gram0_left := by decide +kernel

def box27686_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram0_run0 0 0 3 7 (14287267407735) true).map Grid.toRows)
def box27686_12_gram0_right : Option (Grid 12) := box27686_12_gram0_rightRows.map Grid.ofRows
theorem box27686_12_gram0_right_eq : splitChild? row27686Orientation.signs box27686_12_gram0_run0 0 0 3 7 (14287267407735) true = box27686_12_gram0_right := by decide +kernel

theorem box27686_12_gram1_run : box27686_12_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram0_left

def box27686_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram0_left 0 0 3 7 (-81663707155186) false).map Grid.toRows)
def box27686_12_gram1_left : Option (Grid 12) := box27686_12_gram1_leftRows.map Grid.ofRows
theorem box27686_12_gram1_left_eq : splitChild? row27686Orientation.signs box27686_12_gram0_left 0 0 3 7 (-81663707155186) false = box27686_12_gram1_left := by decide +kernel

def box27686_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram0_left 0 0 3 7 (-81663707155186) true).map Grid.toRows)
def box27686_12_gram1_right : Option (Grid 12) := box27686_12_gram1_rightRows.map Grid.ofRows
theorem box27686_12_gram1_right_eq : splitChild? row27686Orientation.signs box27686_12_gram0_left 0 0 3 7 (-81663707155186) true = box27686_12_gram1_right := by decide +kernel

theorem box27686_12_gram21_run : box27686_12_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1_right

def box27686_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1_right 0 0 1 7 (-113126662309777) false).map Grid.toRows)
def box27686_12_gram21_left : Option (Grid 12) := box27686_12_gram21_leftRows.map Grid.ofRows
theorem box27686_12_gram21_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1_right 0 0 1 7 (-113126662309777) false = box27686_12_gram21_left := by decide +kernel

def box27686_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1_right 0 0 1 7 (-113126662309777) true).map Grid.toRows)
def box27686_12_gram21_right : Option (Grid 12) := box27686_12_gram21_rightRows.map Grid.ofRows
theorem box27686_12_gram21_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1_right 0 0 1 7 (-113126662309777) true = box27686_12_gram21_right := by decide +kernel

def box27686_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram21_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_12_gram22_run0 : Option (Grid 12) := box27686_12_gram22_run0Rows.map Grid.ofRows
theorem box27686_12_gram22_run0_eq : (box27686_12_gram21_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_12_gram22_run0 := by decide +kernel

theorem box27686_12_gram22_run : box27686_12_gram21_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_12_gram22_run0 :=
  box27686_12_gram22_run0_eq

def box27686_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram22_run0 0 0 1 10 (113126662309777) false).map Grid.toRows)
def box27686_12_gram22_left : Option (Grid 12) := box27686_12_gram22_leftRows.map Grid.ofRows
theorem box27686_12_gram22_left_eq : splitChild? row27686Orientation.signs box27686_12_gram22_run0 0 0 1 10 (113126662309777) false = box27686_12_gram22_left := by decide +kernel

def box27686_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram22_run0 0 0 1 10 (113126662309777) true).map Grid.toRows)
def box27686_12_gram22_right : Option (Grid 12) := box27686_12_gram22_rightRows.map Grid.ofRows
theorem box27686_12_gram22_right_eq : splitChild? row27686Orientation.signs box27686_12_gram22_run0 0 0 1 10 (113126662309777) true = box27686_12_gram22_right := by decide +kernel

theorem box27686_12_gram23_run : box27686_12_gram22_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram22_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram22_left

def box27686_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram22_left 0 0 3 7 (-33688219873726) false).map Grid.toRows)
def box27686_12_gram23_left : Option (Grid 12) := box27686_12_gram23_leftRows.map Grid.ofRows
theorem box27686_12_gram23_left_eq : splitChild? row27686Orientation.signs box27686_12_gram22_left 0 0 3 7 (-33688219873726) false = box27686_12_gram23_left := by decide +kernel

def box27686_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram22_left 0 0 3 7 (-33688219873726) true).map Grid.toRows)
def box27686_12_gram23_right : Option (Grid 12) := box27686_12_gram23_rightRows.map Grid.ofRows
theorem box27686_12_gram23_right_eq : splitChild? row27686Orientation.signs box27686_12_gram22_left 0 0 3 7 (-33688219873726) true = box27686_12_gram23_right := by decide +kernel

theorem box27686_12_gram92_run : box27686_12_gram22_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram22_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram22_right

def box27686_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram22_right 0 0 3 7 (-33688219873726) false).map Grid.toRows)
def box27686_12_gram92_left : Option (Grid 12) := box27686_12_gram92_leftRows.map Grid.ofRows
theorem box27686_12_gram92_left_eq : splitChild? row27686Orientation.signs box27686_12_gram22_right 0 0 3 7 (-33688219873726) false = box27686_12_gram92_left := by decide +kernel

def box27686_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram22_right 0 0 3 7 (-33688219873726) true).map Grid.toRows)
def box27686_12_gram92_right : Option (Grid 12) := box27686_12_gram92_rightRows.map Grid.ofRows
theorem box27686_12_gram92_right_eq : splitChild? row27686Orientation.signs box27686_12_gram22_right 0 0 3 7 (-33688219873726) true = box27686_12_gram92_right := by decide +kernel

theorem box27686_12_gram114_run : box27686_12_gram92_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram92_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram92_right

def box27686_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram92_right 0 0 1 7 (-159657939421677) false).map Grid.toRows)
def box27686_12_gram114_left : Option (Grid 12) := box27686_12_gram114_leftRows.map Grid.ofRows
theorem box27686_12_gram114_left_eq : splitChild? row27686Orientation.signs box27686_12_gram92_right 0 0 1 7 (-159657939421677) false = box27686_12_gram114_left := by decide +kernel

def box27686_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram92_right 0 0 1 7 (-159657939421677) true).map Grid.toRows)
def box27686_12_gram114_right : Option (Grid 12) := box27686_12_gram114_rightRows.map Grid.ofRows
theorem box27686_12_gram114_right_eq : splitChild? row27686Orientation.signs box27686_12_gram92_right 0 0 1 7 (-159657939421677) true = box27686_12_gram114_right := by decide +kernel

theorem box27686_12_gram128_run : box27686_12_gram114_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram114_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram114_right

def box27686_12_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram114_right 0 0 1 10 (159657939421676) false).map Grid.toRows)
def box27686_12_gram128_left : Option (Grid 12) := box27686_12_gram128_leftRows.map Grid.ofRows
theorem box27686_12_gram128_left_eq : splitChild? row27686Orientation.signs box27686_12_gram114_right 0 0 1 10 (159657939421676) false = box27686_12_gram128_left := by decide +kernel

def box27686_12_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram114_right 0 0 1 10 (159657939421676) true).map Grid.toRows)
def box27686_12_gram128_right : Option (Grid 12) := box27686_12_gram128_rightRows.map Grid.ofRows
theorem box27686_12_gram128_right_eq : splitChild? row27686Orientation.signs box27686_12_gram114_right 0 0 1 10 (159657939421676) true = box27686_12_gram128_right := by decide +kernel

def box27686_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram128_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_12_gram129_run0 : Option (Grid 12) := box27686_12_gram129_run0Rows.map Grid.ofRows
theorem box27686_12_gram129_run0_eq : (box27686_12_gram128_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_12_gram129_run0 := by decide +kernel

theorem box27686_12_gram129_run : box27686_12_gram128_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_12_gram129_run0 :=
  box27686_12_gram129_run0_eq

def box27686_12_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram129_run0 0 0 3 7 (-9700476232996) false).map Grid.toRows)
def box27686_12_gram129_left : Option (Grid 12) := box27686_12_gram129_leftRows.map Grid.ofRows
theorem box27686_12_gram129_left_eq : splitChild? row27686Orientation.signs box27686_12_gram129_run0 0 0 3 7 (-9700476232996) false = box27686_12_gram129_left := by decide +kernel

def box27686_12_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram129_run0 0 0 3 7 (-9700476232996) true).map Grid.toRows)
def box27686_12_gram129_right : Option (Grid 12) := box27686_12_gram129_rightRows.map Grid.ofRows
theorem box27686_12_gram129_right_eq : splitChild? row27686Orientation.signs box27686_12_gram129_run0 0 0 3 7 (-9700476232996) true = box27686_12_gram129_right := by decide +kernel

theorem box27686_12_gram203_run : box27686_12_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram21_right

def box27686_12_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram21_right 0 0 1 10 (113126662309777) false).map Grid.toRows)
def box27686_12_gram203_left : Option (Grid 12) := box27686_12_gram203_leftRows.map Grid.ofRows
theorem box27686_12_gram203_left_eq : splitChild? row27686Orientation.signs box27686_12_gram21_right 0 0 1 10 (113126662309777) false = box27686_12_gram203_left := by decide +kernel

def box27686_12_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram21_right 0 0 1 10 (113126662309777) true).map Grid.toRows)
def box27686_12_gram203_right : Option (Grid 12) := box27686_12_gram203_rightRows.map Grid.ofRows
theorem box27686_12_gram203_right_eq : splitChild? row27686Orientation.signs box27686_12_gram21_right 0 0 1 10 (113126662309777) true = box27686_12_gram203_right := by decide +kernel

theorem box27686_12_gram204_run : box27686_12_gram203_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram203_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram203_left

def box27686_12_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram203_left 0 0 3 7 (-33688219873726) false).map Grid.toRows)
def box27686_12_gram204_left : Option (Grid 12) := box27686_12_gram204_leftRows.map Grid.ofRows
theorem box27686_12_gram204_left_eq : splitChild? row27686Orientation.signs box27686_12_gram203_left 0 0 3 7 (-33688219873726) false = box27686_12_gram204_left := by decide +kernel

def box27686_12_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram203_left 0 0 3 7 (-33688219873726) true).map Grid.toRows)
def box27686_12_gram204_right : Option (Grid 12) := box27686_12_gram204_rightRows.map Grid.ofRows
theorem box27686_12_gram204_right_eq : splitChild? row27686Orientation.signs box27686_12_gram203_left 0 0 3 7 (-33688219873726) true = box27686_12_gram204_right := by decide +kernel

def box27686_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram204_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_12_gram230_run0 : Option (Grid 12) := box27686_12_gram230_run0Rows.map Grid.ofRows
theorem box27686_12_gram230_run0_eq : (box27686_12_gram204_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_12_gram230_run0 := by decide +kernel

theorem box27686_12_gram230_run : box27686_12_gram204_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_12_gram230_run0 :=
  box27686_12_gram230_run0_eq

def box27686_12_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram230_run0 0 0 1 7 (-66595385197878) false).map Grid.toRows)
def box27686_12_gram230_left : Option (Grid 12) := box27686_12_gram230_leftRows.map Grid.ofRows
theorem box27686_12_gram230_left_eq : splitChild? row27686Orientation.signs box27686_12_gram230_run0 0 0 1 7 (-66595385197878) false = box27686_12_gram230_left := by decide +kernel

def box27686_12_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram230_run0 0 0 1 7 (-66595385197878) true).map Grid.toRows)
def box27686_12_gram230_right : Option (Grid 12) := box27686_12_gram230_rightRows.map Grid.ofRows
theorem box27686_12_gram230_right_eq : splitChild? row27686Orientation.signs box27686_12_gram230_run0 0 0 1 7 (-66595385197878) true = box27686_12_gram230_right := by decide +kernel

theorem box27686_12_gram283_run : box27686_12_gram203_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram203_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram203_right

def box27686_12_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram203_right 0 0 3 7 (-33688219873726) false).map Grid.toRows)
def box27686_12_gram283_left : Option (Grid 12) := box27686_12_gram283_leftRows.map Grid.ofRows
theorem box27686_12_gram283_left_eq : splitChild? row27686Orientation.signs box27686_12_gram203_right 0 0 3 7 (-33688219873726) false = box27686_12_gram283_left := by decide +kernel

def box27686_12_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram203_right 0 0 3 7 (-33688219873726) true).map Grid.toRows)
def box27686_12_gram283_right : Option (Grid 12) := box27686_12_gram283_rightRows.map Grid.ofRows
theorem box27686_12_gram283_right_eq : splitChild? row27686Orientation.signs box27686_12_gram203_right 0 0 3 7 (-33688219873726) true = box27686_12_gram283_right := by decide +kernel

def box27686_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram283_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_12_gram297_run0 : Option (Grid 12) := box27686_12_gram297_run0Rows.map Grid.ofRows
theorem box27686_12_gram297_run0_eq : (box27686_12_gram283_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_12_gram297_run0 := by decide +kernel

theorem box27686_12_gram297_run : box27686_12_gram283_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_12_gram297_run0 :=
  box27686_12_gram297_run0_eq

def box27686_12_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram297_run0 0 0 1 7 (-66595385197878) false).map Grid.toRows)
def box27686_12_gram297_left : Option (Grid 12) := box27686_12_gram297_leftRows.map Grid.ofRows
theorem box27686_12_gram297_left_eq : splitChild? row27686Orientation.signs box27686_12_gram297_run0 0 0 1 7 (-66595385197878) false = box27686_12_gram297_left := by decide +kernel

def box27686_12_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram297_run0 0 0 1 7 (-66595385197878) true).map Grid.toRows)
def box27686_12_gram297_right : Option (Grid 12) := box27686_12_gram297_rightRows.map Grid.ofRows
theorem box27686_12_gram297_right_eq : splitChild? row27686Orientation.signs box27686_12_gram297_run0 0 0 1 7 (-66595385197878) true = box27686_12_gram297_right := by decide +kernel

theorem box27686_12_gram298_run : box27686_12_gram297_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram297_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram297_left

def box27686_12_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram297_left 0 0 1 10 (159657939421676) false).map Grid.toRows)
def box27686_12_gram298_left : Option (Grid 12) := box27686_12_gram298_leftRows.map Grid.ofRows
theorem box27686_12_gram298_left_eq : splitChild? row27686Orientation.signs box27686_12_gram297_left 0 0 1 10 (159657939421676) false = box27686_12_gram298_left := by decide +kernel

def box27686_12_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram297_left 0 0 1 10 (159657939421676) true).map Grid.toRows)
def box27686_12_gram298_right : Option (Grid 12) := box27686_12_gram298_rightRows.map Grid.ofRows
theorem box27686_12_gram298_right_eq : splitChild? row27686Orientation.signs box27686_12_gram297_left 0 0 1 10 (159657939421676) true = box27686_12_gram298_right := by decide +kernel

def box27686_12_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram298_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
def box27686_12_gram299_run0 : Option (Grid 12) := box27686_12_gram299_run0Rows.map Grid.ofRows
theorem box27686_12_gram299_run0_eq : (box27686_12_gram298_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_12_gram299_run0 := by decide +kernel

theorem box27686_12_gram299_run : box27686_12_gram298_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_12_gram299_run0 :=
  box27686_12_gram299_run0_eq

def box27686_12_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram299_run0 0 0 3 7 (-9700476232996) false).map Grid.toRows)
def box27686_12_gram299_left : Option (Grid 12) := box27686_12_gram299_leftRows.map Grid.ofRows
theorem box27686_12_gram299_left_eq : splitChild? row27686Orientation.signs box27686_12_gram299_run0 0 0 3 7 (-9700476232996) false = box27686_12_gram299_left := by decide +kernel

def box27686_12_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram299_run0 0 0 3 7 (-9700476232996) true).map Grid.toRows)
def box27686_12_gram299_right : Option (Grid 12) := box27686_12_gram299_rightRows.map Grid.ofRows
theorem box27686_12_gram299_right_eq : splitChild? row27686Orientation.signs box27686_12_gram299_run0 0 0 3 7 (-9700476232996) true = box27686_12_gram299_right := by decide +kernel

def box27686_12_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram299_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_12_gram300_run0 : Option (Grid 12) := box27686_12_gram300_run0Rows.map Grid.ofRows
theorem box27686_12_gram300_run0_eq : (box27686_12_gram299_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_12_gram300_run0 := by decide +kernel

theorem box27686_12_gram300_run : box27686_12_gram299_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_12_gram300_run0 :=
  box27686_12_gram300_run0_eq

def box27686_12_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram300_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
def box27686_12_gram300_left : Option (Grid 12) := box27686_12_gram300_leftRows.map Grid.ofRows
theorem box27686_12_gram300_left_eq : splitChild? row27686Orientation.signs box27686_12_gram300_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram300_left := by decide +kernel

def box27686_12_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram300_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
def box27686_12_gram300_right : Option (Grid 12) := box27686_12_gram300_rightRows.map Grid.ofRows
theorem box27686_12_gram300_right_eq : splitChild? row27686Orientation.signs box27686_12_gram300_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram300_right := by decide +kernel

theorem box27686_12_gram341_run : box27686_12_gram299_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram299_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram299_right

def box27686_12_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram299_right 0 0 1 7 (-89861023753828) false).map Grid.toRows)
def box27686_12_gram341_left : Option (Grid 12) := box27686_12_gram341_leftRows.map Grid.ofRows
theorem box27686_12_gram341_left_eq : splitChild? row27686Orientation.signs box27686_12_gram299_right 0 0 1 7 (-89861023753828) false = box27686_12_gram341_left := by decide +kernel

def box27686_12_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram299_right 0 0 1 7 (-89861023753828) true).map Grid.toRows)
def box27686_12_gram341_right : Option (Grid 12) := box27686_12_gram341_rightRows.map Grid.ofRows
theorem box27686_12_gram341_right_eq : splitChild? row27686Orientation.signs box27686_12_gram299_right 0 0 1 7 (-89861023753828) true = box27686_12_gram341_right := by decide +kernel

def box27686_12_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram341_right.bind (run row27686Orientation.signs 7 0x9541327043a7a4715471a3717031))).map Grid.toRows)
def box27686_12_gram369_run0 : Option (Grid 12) := box27686_12_gram369_run0Rows.map Grid.ofRows
theorem box27686_12_gram369_run0_eq : (box27686_12_gram341_right.bind (run row27686Orientation.signs 7 0x9541327043a7a4715471a3717031)) = box27686_12_gram369_run0 := by decide +kernel

theorem box27686_12_gram369_run : box27686_12_gram341_right.bind (run row27686Orientation.signs 7 0x9541327043a7a4715471a3717031) = box27686_12_gram369_run0 :=
  box27686_12_gram369_run0_eq

def box27686_12_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram369_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
def box27686_12_gram369_left : Option (Grid 12) := box27686_12_gram369_leftRows.map Grid.ofRows
theorem box27686_12_gram369_left_eq : splitChild? row27686Orientation.signs box27686_12_gram369_run0 0 0 1 10 (136392300865726) false = box27686_12_gram369_left := by decide +kernel

def box27686_12_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram369_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
def box27686_12_gram369_right : Option (Grid 12) := box27686_12_gram369_rightRows.map Grid.ofRows
theorem box27686_12_gram369_right_eq : splitChild? row27686Orientation.signs box27686_12_gram369_run0 0 0 1 10 (136392300865726) true = box27686_12_gram369_right := by decide +kernel

def box27686_12_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram298_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_12_gram396_run0 : Option (Grid 12) := box27686_12_gram396_run0Rows.map Grid.ofRows
theorem box27686_12_gram396_run0_eq : (box27686_12_gram298_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_12_gram396_run0 := by decide +kernel

theorem box27686_12_gram396_run : box27686_12_gram298_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_12_gram396_run0 :=
  box27686_12_gram396_run0_eq

def box27686_12_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram396_run0 0 0 3 7 (-9700476232996) false).map Grid.toRows)
def box27686_12_gram396_left : Option (Grid 12) := box27686_12_gram396_leftRows.map Grid.ofRows
theorem box27686_12_gram396_left_eq : splitChild? row27686Orientation.signs box27686_12_gram396_run0 0 0 3 7 (-9700476232996) false = box27686_12_gram396_left := by decide +kernel

def box27686_12_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram396_run0 0 0 3 7 (-9700476232996) true).map Grid.toRows)
def box27686_12_gram396_right : Option (Grid 12) := box27686_12_gram396_rightRows.map Grid.ofRows
theorem box27686_12_gram396_right_eq : splitChild? row27686Orientation.signs box27686_12_gram396_run0 0 0 3 7 (-9700476232996) true = box27686_12_gram396_right := by decide +kernel

theorem box27686_12_gram442_run : box27686_12_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram0_right

def box27686_12_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram0_right 0 0 3 7 (110238241970655) false).map Grid.toRows)
def box27686_12_gram442_left : Option (Grid 12) := box27686_12_gram442_leftRows.map Grid.ofRows
theorem box27686_12_gram442_left_eq : splitChild? row27686Orientation.signs box27686_12_gram0_right 0 0 3 7 (110238241970655) false = box27686_12_gram442_left := by decide +kernel

def box27686_12_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram0_right 0 0 3 7 (110238241970655) true).map Grid.toRows)
def box27686_12_gram442_right : Option (Grid 12) := box27686_12_gram442_rightRows.map Grid.ofRows
theorem box27686_12_gram442_right_eq : splitChild? row27686Orientation.signs box27686_12_gram0_right 0 0 3 7 (110238241970655) true = box27686_12_gram442_right := by decide +kernel

theorem box27686_12_gram443_run : box27686_12_gram442_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram442_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram442_left

def box27686_12_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram442_left 0 0 1 7 (-113126662309777) false).map Grid.toRows)
def box27686_12_gram443_left : Option (Grid 12) := box27686_12_gram443_leftRows.map Grid.ofRows
theorem box27686_12_gram443_left_eq : splitChild? row27686Orientation.signs box27686_12_gram442_left 0 0 1 7 (-113126662309777) false = box27686_12_gram443_left := by decide +kernel

def box27686_12_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram442_left 0 0 1 7 (-113126662309777) true).map Grid.toRows)
def box27686_12_gram443_right : Option (Grid 12) := box27686_12_gram443_rightRows.map Grid.ofRows
theorem box27686_12_gram443_right_eq : splitChild? row27686Orientation.signs box27686_12_gram442_left 0 0 1 7 (-113126662309777) true = box27686_12_gram443_right := by decide +kernel

def box27686_12_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram443_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
def box27686_12_gram444_run0 : Option (Grid 12) := box27686_12_gram444_run0Rows.map Grid.ofRows
theorem box27686_12_gram444_run0_eq : (box27686_12_gram443_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_12_gram444_run0 := by decide +kernel

theorem box27686_12_gram444_run : box27686_12_gram443_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_12_gram444_run0 :=
  box27686_12_gram444_run0_eq

def box27686_12_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram444_run0 0 0 1 10 (113126662309777) false).map Grid.toRows)
def box27686_12_gram444_left : Option (Grid 12) := box27686_12_gram444_leftRows.map Grid.ofRows
theorem box27686_12_gram444_left_eq : splitChild? row27686Orientation.signs box27686_12_gram444_run0 0 0 1 10 (113126662309777) false = box27686_12_gram444_left := by decide +kernel

def box27686_12_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram444_run0 0 0 1 10 (113126662309777) true).map Grid.toRows)
def box27686_12_gram444_right : Option (Grid 12) := box27686_12_gram444_rightRows.map Grid.ofRows
theorem box27686_12_gram444_right_eq : splitChild? row27686Orientation.signs box27686_12_gram444_run0 0 0 1 10 (113126662309777) true = box27686_12_gram444_right := by decide +kernel

theorem box27686_12_gram523_run : box27686_12_gram443_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram443_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram443_right

def box27686_12_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram443_right 0 0 1 10 (113126662309777) false).map Grid.toRows)
def box27686_12_gram523_left : Option (Grid 12) := box27686_12_gram523_leftRows.map Grid.ofRows
theorem box27686_12_gram523_left_eq : splitChild? row27686Orientation.signs box27686_12_gram443_right 0 0 1 10 (113126662309777) false = box27686_12_gram523_left := by decide +kernel

def box27686_12_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram443_right 0 0 1 10 (113126662309777) true).map Grid.toRows)
def box27686_12_gram523_right : Option (Grid 12) := box27686_12_gram523_rightRows.map Grid.ofRows
theorem box27686_12_gram523_right_eq : splitChild? row27686Orientation.signs box27686_12_gram443_right 0 0 1 10 (113126662309777) true = box27686_12_gram523_right := by decide +kernel

theorem box27686_12_gram524_run : box27686_12_gram523_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram523_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram523_left

def box27686_12_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram523_left 0 0 3 7 (62262754689195) false).map Grid.toRows)
def box27686_12_gram524_left : Option (Grid 12) := box27686_12_gram524_leftRows.map Grid.ofRows
theorem box27686_12_gram524_left_eq : splitChild? row27686Orientation.signs box27686_12_gram523_left 0 0 3 7 (62262754689195) false = box27686_12_gram524_left := by decide +kernel

def box27686_12_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram523_left 0 0 3 7 (62262754689195) true).map Grid.toRows)
def box27686_12_gram524_right : Option (Grid 12) := box27686_12_gram524_rightRows.map Grid.ofRows
theorem box27686_12_gram524_right_eq : splitChild? row27686Orientation.signs box27686_12_gram523_left 0 0 3 7 (62262754689195) true = box27686_12_gram524_right := by decide +kernel

theorem box27686_12_gram525_run : box27686_12_gram524_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram524_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram524_left

def box27686_12_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram524_left 0 0 1 7 (-66595385197878) false).map Grid.toRows)
def box27686_12_gram525_left : Option (Grid 12) := box27686_12_gram525_leftRows.map Grid.ofRows
theorem box27686_12_gram525_left_eq : splitChild? row27686Orientation.signs box27686_12_gram524_left 0 0 1 7 (-66595385197878) false = box27686_12_gram525_left := by decide +kernel

def box27686_12_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram524_left 0 0 1 7 (-66595385197878) true).map Grid.toRows)
def box27686_12_gram525_right : Option (Grid 12) := box27686_12_gram525_rightRows.map Grid.ofRows
theorem box27686_12_gram525_right_eq : splitChild? row27686Orientation.signs box27686_12_gram524_left 0 0 1 7 (-66595385197878) true = box27686_12_gram525_right := by decide +kernel

theorem box27686_12_gram567_run : box27686_12_gram525_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram525_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram525_right

def box27686_12_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram525_right 0 0 1 10 (66595385197877) false).map Grid.toRows)
def box27686_12_gram567_left : Option (Grid 12) := box27686_12_gram567_leftRows.map Grid.ofRows
theorem box27686_12_gram567_left_eq : splitChild? row27686Orientation.signs box27686_12_gram525_right 0 0 1 10 (66595385197877) false = box27686_12_gram567_left := by decide +kernel

def box27686_12_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram525_right 0 0 1 10 (66595385197877) true).map Grid.toRows)
def box27686_12_gram567_right : Option (Grid 12) := box27686_12_gram567_rightRows.map Grid.ofRows
theorem box27686_12_gram567_right_eq : splitChild? row27686Orientation.signs box27686_12_gram525_right 0 0 1 10 (66595385197877) true = box27686_12_gram567_right := by decide +kernel

theorem box27686_12_gram583_run : box27686_12_gram567_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram567_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram567_right

def box27686_12_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram567_right 0 0 3 7 (38275011048465) false).map Grid.toRows)
def box27686_12_gram583_left : Option (Grid 12) := box27686_12_gram583_leftRows.map Grid.ofRows
theorem box27686_12_gram583_left_eq : splitChild? row27686Orientation.signs box27686_12_gram567_right 0 0 3 7 (38275011048465) false = box27686_12_gram583_left := by decide +kernel

def box27686_12_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram567_right 0 0 3 7 (38275011048465) true).map Grid.toRows)
def box27686_12_gram583_right : Option (Grid 12) := box27686_12_gram583_rightRows.map Grid.ofRows
theorem box27686_12_gram583_right_eq : splitChild? row27686Orientation.signs box27686_12_gram567_right 0 0 3 7 (38275011048465) true = box27686_12_gram583_right := by decide +kernel

theorem box27686_12_gram618_run : box27686_12_gram524_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram524_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram524_right

def box27686_12_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram524_right 0 0 1 7 (-66595385197878) false).map Grid.toRows)
def box27686_12_gram618_left : Option (Grid 12) := box27686_12_gram618_leftRows.map Grid.ofRows
theorem box27686_12_gram618_left_eq : splitChild? row27686Orientation.signs box27686_12_gram524_right 0 0 1 7 (-66595385197878) false = box27686_12_gram618_left := by decide +kernel

def box27686_12_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram524_right 0 0 1 7 (-66595385197878) true).map Grid.toRows)
def box27686_12_gram618_right : Option (Grid 12) := box27686_12_gram618_rightRows.map Grid.ofRows
theorem box27686_12_gram618_right_eq : splitChild? row27686Orientation.signs box27686_12_gram524_right 0 0 1 7 (-66595385197878) true = box27686_12_gram618_right := by decide +kernel

theorem box27686_12_gram668_run : box27686_12_gram618_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram618_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram618_right

def box27686_12_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram618_right 0 0 1 10 (66595385197877) false).map Grid.toRows)
def box27686_12_gram668_left : Option (Grid 12) := box27686_12_gram668_leftRows.map Grid.ofRows
theorem box27686_12_gram668_left_eq : splitChild? row27686Orientation.signs box27686_12_gram618_right 0 0 1 10 (66595385197877) false = box27686_12_gram668_left := by decide +kernel

def box27686_12_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram618_right 0 0 1 10 (66595385197877) true).map Grid.toRows)
def box27686_12_gram668_right : Option (Grid 12) := box27686_12_gram668_rightRows.map Grid.ofRows
theorem box27686_12_gram668_right_eq : splitChild? row27686Orientation.signs box27686_12_gram618_right 0 0 1 10 (66595385197877) true = box27686_12_gram668_right := by decide +kernel

def box27686_12_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram668_left.bind (run row27686Orientation.signs 3 0x9830807387a1))).map Grid.toRows)
def box27686_12_gram669_run0 : Option (Grid 12) := box27686_12_gram669_run0Rows.map Grid.ofRows
theorem box27686_12_gram669_run0_eq : (box27686_12_gram668_left.bind (run row27686Orientation.signs 3 0x9830807387a1)) = box27686_12_gram669_run0 := by decide +kernel

theorem box27686_12_gram669_run : box27686_12_gram668_left.bind (run row27686Orientation.signs 3 0x9830807387a1) = box27686_12_gram669_run0 :=
  box27686_12_gram669_run0_eq

def box27686_12_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram669_run0 0 0 3 7 (86250498329925) false).map Grid.toRows)
def box27686_12_gram669_left : Option (Grid 12) := box27686_12_gram669_leftRows.map Grid.ofRows
theorem box27686_12_gram669_left_eq : splitChild? row27686Orientation.signs box27686_12_gram669_run0 0 0 3 7 (86250498329925) false = box27686_12_gram669_left := by decide +kernel

def box27686_12_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram669_run0 0 0 3 7 (86250498329925) true).map Grid.toRows)
def box27686_12_gram669_right : Option (Grid 12) := box27686_12_gram669_rightRows.map Grid.ofRows
theorem box27686_12_gram669_right_eq : splitChild? row27686Orientation.signs box27686_12_gram669_run0 0 0 3 7 (86250498329925) true = box27686_12_gram669_right := by decide +kernel

theorem box27686_12_gram714_run : box27686_12_gram668_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram668_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram668_right

def box27686_12_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram668_right 0 0 3 7 (86250498329925) false).map Grid.toRows)
def box27686_12_gram714_left : Option (Grid 12) := box27686_12_gram714_leftRows.map Grid.ofRows
theorem box27686_12_gram714_left_eq : splitChild? row27686Orientation.signs box27686_12_gram668_right 0 0 3 7 (86250498329925) false = box27686_12_gram714_left := by decide +kernel

def box27686_12_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram668_right 0 0 3 7 (86250498329925) true).map Grid.toRows)
def box27686_12_gram714_right : Option (Grid 12) := box27686_12_gram714_rightRows.map Grid.ofRows
theorem box27686_12_gram714_right_eq : splitChild? row27686Orientation.signs box27686_12_gram668_right 0 0 3 7 (86250498329925) true = box27686_12_gram714_right := by decide +kernel

theorem box27686_12_gram715_run : box27686_12_gram714_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram714_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram714_left

def box27686_12_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram714_left 0 0 1 7 (-43329746641928) false).map Grid.toRows)
def box27686_12_gram715_left : Option (Grid 12) := box27686_12_gram715_leftRows.map Grid.ofRows
theorem box27686_12_gram715_left_eq : splitChild? row27686Orientation.signs box27686_12_gram714_left 0 0 1 7 (-43329746641928) false = box27686_12_gram715_left := by decide +kernel

def box27686_12_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram714_left 0 0 1 7 (-43329746641928) true).map Grid.toRows)
def box27686_12_gram715_right : Option (Grid 12) := box27686_12_gram715_rightRows.map Grid.ofRows
theorem box27686_12_gram715_right_eq : splitChild? row27686Orientation.signs box27686_12_gram714_left 0 0 1 7 (-43329746641928) true = box27686_12_gram715_right := by decide +kernel

def box27686_12_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram715_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_12_gram723_run0 : Option (Grid 12) := box27686_12_gram723_run0Rows.map Grid.ofRows
theorem box27686_12_gram723_run0_eq : (box27686_12_gram715_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_12_gram723_run0 := by decide +kernel

theorem box27686_12_gram723_run : box27686_12_gram715_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_12_gram723_run0 :=
  box27686_12_gram723_run0_eq

def box27686_12_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram723_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
def box27686_12_gram723_left : Option (Grid 12) := box27686_12_gram723_leftRows.map Grid.ofRows
theorem box27686_12_gram723_left_eq : splitChild? row27686Orientation.signs box27686_12_gram723_run0 0 0 1 10 (89861023753827) false = box27686_12_gram723_left := by decide +kernel

def box27686_12_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram723_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
def box27686_12_gram723_right : Option (Grid 12) := box27686_12_gram723_rightRows.map Grid.ofRows
theorem box27686_12_gram723_right_eq : splitChild? row27686Orientation.signs box27686_12_gram723_run0 0 0 1 10 (89861023753827) true = box27686_12_gram723_right := by decide +kernel

theorem box27686_12_gram746_run : box27686_12_gram714_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram714_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram714_right

def box27686_12_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram714_right 0 0 1 7 (-43329746641928) false).map Grid.toRows)
def box27686_12_gram746_left : Option (Grid 12) := box27686_12_gram746_leftRows.map Grid.ofRows
theorem box27686_12_gram746_left_eq : splitChild? row27686Orientation.signs box27686_12_gram714_right 0 0 1 7 (-43329746641928) false = box27686_12_gram746_left := by decide +kernel

def box27686_12_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram714_right 0 0 1 7 (-43329746641928) true).map Grid.toRows)
def box27686_12_gram746_right : Option (Grid 12) := box27686_12_gram746_rightRows.map Grid.ofRows
theorem box27686_12_gram746_right_eq : splitChild? row27686Orientation.signs box27686_12_gram714_right 0 0 1 7 (-43329746641928) true = box27686_12_gram746_right := by decide +kernel

theorem box27686_12_gram754_run : box27686_12_gram746_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram746_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram746_right

def box27686_12_gram754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram746_right 0 0 1 10 (89861023753827) false).map Grid.toRows)
def box27686_12_gram754_left : Option (Grid 12) := box27686_12_gram754_leftRows.map Grid.ofRows
theorem box27686_12_gram754_left_eq : splitChild? row27686Orientation.signs box27686_12_gram746_right 0 0 1 10 (89861023753827) false = box27686_12_gram754_left := by decide +kernel

def box27686_12_gram754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram746_right 0 0 1 10 (89861023753827) true).map Grid.toRows)
def box27686_12_gram754_right : Option (Grid 12) := box27686_12_gram754_rightRows.map Grid.ofRows
theorem box27686_12_gram754_right_eq : splitChild? row27686Orientation.signs box27686_12_gram746_right 0 0 1 10 (89861023753827) true = box27686_12_gram754_right := by decide +kernel

theorem box27686_12_gram778_run : box27686_12_gram754_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram754_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram754_right

def box27686_12_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram754_right 0 0 3 7 (98244370150290) false).map Grid.toRows)
def box27686_12_gram778_left : Option (Grid 12) := box27686_12_gram778_leftRows.map Grid.ofRows
theorem box27686_12_gram778_left_eq : splitChild? row27686Orientation.signs box27686_12_gram754_right 0 0 3 7 (98244370150290) false = box27686_12_gram778_left := by decide +kernel

def box27686_12_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram754_right 0 0 3 7 (98244370150290) true).map Grid.toRows)
def box27686_12_gram778_right : Option (Grid 12) := box27686_12_gram778_rightRows.map Grid.ofRows
theorem box27686_12_gram778_right_eq : splitChild? row27686Orientation.signs box27686_12_gram754_right 0 0 3 7 (98244370150290) true = box27686_12_gram778_right := by decide +kernel

theorem box27686_12_gram803_run : box27686_12_gram523_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram523_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram523_right

def box27686_12_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram523_right 0 0 3 7 (62262754689195) false).map Grid.toRows)
def box27686_12_gram803_left : Option (Grid 12) := box27686_12_gram803_leftRows.map Grid.ofRows
theorem box27686_12_gram803_left_eq : splitChild? row27686Orientation.signs box27686_12_gram523_right 0 0 3 7 (62262754689195) false = box27686_12_gram803_left := by decide +kernel

def box27686_12_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram523_right 0 0 3 7 (62262754689195) true).map Grid.toRows)
def box27686_12_gram803_right : Option (Grid 12) := box27686_12_gram803_rightRows.map Grid.ofRows
theorem box27686_12_gram803_right_eq : splitChild? row27686Orientation.signs box27686_12_gram523_right 0 0 3 7 (62262754689195) true = box27686_12_gram803_right := by decide +kernel

theorem box27686_12_gram804_run : box27686_12_gram803_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram803_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram803_left

def box27686_12_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram803_left 0 0 1 7 (-66595385197878) false).map Grid.toRows)
def box27686_12_gram804_left : Option (Grid 12) := box27686_12_gram804_leftRows.map Grid.ofRows
theorem box27686_12_gram804_left_eq : splitChild? row27686Orientation.signs box27686_12_gram803_left 0 0 1 7 (-66595385197878) false = box27686_12_gram804_left := by decide +kernel

def box27686_12_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram803_left 0 0 1 7 (-66595385197878) true).map Grid.toRows)
def box27686_12_gram804_right : Option (Grid 12) := box27686_12_gram804_rightRows.map Grid.ofRows
theorem box27686_12_gram804_right_eq : splitChild? row27686Orientation.signs box27686_12_gram803_left 0 0 1 7 (-66595385197878) true = box27686_12_gram804_right := by decide +kernel

theorem box27686_12_gram805_run : box27686_12_gram804_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram804_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram804_left

def box27686_12_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram804_left 0 0 1 10 (159657939421676) false).map Grid.toRows)
def box27686_12_gram805_left : Option (Grid 12) := box27686_12_gram805_leftRows.map Grid.ofRows
theorem box27686_12_gram805_left_eq : splitChild? row27686Orientation.signs box27686_12_gram804_left 0 0 1 10 (159657939421676) false = box27686_12_gram805_left := by decide +kernel

def box27686_12_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram804_left 0 0 1 10 (159657939421676) true).map Grid.toRows)
def box27686_12_gram805_right : Option (Grid 12) := box27686_12_gram805_rightRows.map Grid.ofRows
theorem box27686_12_gram805_right_eq : splitChild? row27686Orientation.signs box27686_12_gram804_left 0 0 1 10 (159657939421676) true = box27686_12_gram805_right := by decide +kernel

def box27686_12_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram805_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_12_gram806_run0 : Option (Grid 12) := box27686_12_gram806_run0Rows.map Grid.ofRows
theorem box27686_12_gram806_run0_eq : (box27686_12_gram805_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_12_gram806_run0 := by decide +kernel

theorem box27686_12_gram806_run : box27686_12_gram805_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_12_gram806_run0 :=
  box27686_12_gram806_run0_eq

def box27686_12_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram806_run0 0 0 3 7 (38275011048465) false).map Grid.toRows)
def box27686_12_gram806_left : Option (Grid 12) := box27686_12_gram806_leftRows.map Grid.ofRows
theorem box27686_12_gram806_left_eq : splitChild? row27686Orientation.signs box27686_12_gram806_run0 0 0 3 7 (38275011048465) false = box27686_12_gram806_left := by decide +kernel

def box27686_12_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram806_run0 0 0 3 7 (38275011048465) true).map Grid.toRows)
def box27686_12_gram806_right : Option (Grid 12) := box27686_12_gram806_rightRows.map Grid.ofRows
theorem box27686_12_gram806_right_eq : splitChild? row27686Orientation.signs box27686_12_gram806_run0 0 0 3 7 (38275011048465) true = box27686_12_gram806_right := by decide +kernel

theorem box27686_12_gram807_run : box27686_12_gram806_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram806_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram806_left

def box27686_12_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram806_left 0 0 1 7 (-89861023753828) false).map Grid.toRows)
def box27686_12_gram807_left : Option (Grid 12) := box27686_12_gram807_leftRows.map Grid.ofRows
theorem box27686_12_gram807_left_eq : splitChild? row27686Orientation.signs box27686_12_gram806_left 0 0 1 7 (-89861023753828) false = box27686_12_gram807_left := by decide +kernel

def box27686_12_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram806_left 0 0 1 7 (-89861023753828) true).map Grid.toRows)
def box27686_12_gram807_right : Option (Grid 12) := box27686_12_gram807_rightRows.map Grid.ofRows
theorem box27686_12_gram807_right_eq : splitChild? row27686Orientation.signs box27686_12_gram806_left 0 0 1 7 (-89861023753828) true = box27686_12_gram807_right := by decide +kernel

def box27686_12_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram807_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371))).map Grid.toRows)
def box27686_12_gram831_run0 : Option (Grid 12) := box27686_12_gram831_run0Rows.map Grid.ofRows
theorem box27686_12_gram831_run0_eq : (box27686_12_gram807_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371)) = box27686_12_gram831_run0 := by decide +kernel

theorem box27686_12_gram831_run : box27686_12_gram807_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371) = box27686_12_gram831_run0 :=
  box27686_12_gram831_run0_eq

def box27686_12_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram831_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
def box27686_12_gram831_left : Option (Grid 12) := box27686_12_gram831_leftRows.map Grid.ofRows
theorem box27686_12_gram831_left_eq : splitChild? row27686Orientation.signs box27686_12_gram831_run0 0 0 1 10 (136392300865726) false = box27686_12_gram831_left := by decide +kernel

def box27686_12_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram831_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
def box27686_12_gram831_right : Option (Grid 12) := box27686_12_gram831_rightRows.map Grid.ofRows
theorem box27686_12_gram831_right_eq : splitChild? row27686Orientation.signs box27686_12_gram831_run0 0 0 1 10 (136392300865726) true = box27686_12_gram831_right := by decide +kernel

theorem box27686_12_gram856_run : box27686_12_gram806_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram806_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram806_right

def box27686_12_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram806_right 0 0 1 7 (-89861023753828) false).map Grid.toRows)
def box27686_12_gram856_left : Option (Grid 12) := box27686_12_gram856_leftRows.map Grid.ofRows
theorem box27686_12_gram856_left_eq : splitChild? row27686Orientation.signs box27686_12_gram806_right 0 0 1 7 (-89861023753828) false = box27686_12_gram856_left := by decide +kernel

def box27686_12_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram806_right 0 0 1 7 (-89861023753828) true).map Grid.toRows)
def box27686_12_gram856_right : Option (Grid 12) := box27686_12_gram856_rightRows.map Grid.ofRows
theorem box27686_12_gram856_right_eq : splitChild? row27686Orientation.signs box27686_12_gram806_right 0 0 1 7 (-89861023753828) true = box27686_12_gram856_right := by decide +kernel

def box27686_12_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram856_right.bind (run row27686Orientation.signs 7 0x9230954143a7a4715471a3717031))).map Grid.toRows)
def box27686_12_gram870_run0 : Option (Grid 12) := box27686_12_gram870_run0Rows.map Grid.ofRows
theorem box27686_12_gram870_run0_eq : (box27686_12_gram856_right.bind (run row27686Orientation.signs 7 0x9230954143a7a4715471a3717031)) = box27686_12_gram870_run0 := by decide +kernel

theorem box27686_12_gram870_run : box27686_12_gram856_right.bind (run row27686Orientation.signs 7 0x9230954143a7a4715471a3717031) = box27686_12_gram870_run0 :=
  box27686_12_gram870_run0_eq

def box27686_12_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram870_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
def box27686_12_gram870_left : Option (Grid 12) := box27686_12_gram870_leftRows.map Grid.ofRows
theorem box27686_12_gram870_left_eq : splitChild? row27686Orientation.signs box27686_12_gram870_run0 0 0 1 10 (136392300865726) false = box27686_12_gram870_left := by decide +kernel

def box27686_12_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram870_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
def box27686_12_gram870_right : Option (Grid 12) := box27686_12_gram870_rightRows.map Grid.ofRows
theorem box27686_12_gram870_right_eq : splitChild? row27686Orientation.signs box27686_12_gram870_run0 0 0 1 10 (136392300865726) true = box27686_12_gram870_right := by decide +kernel

def box27686_12_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram805_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_12_gram893_run0 : Option (Grid 12) := box27686_12_gram893_run0Rows.map Grid.ofRows
theorem box27686_12_gram893_run0_eq : (box27686_12_gram805_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_12_gram893_run0 := by decide +kernel

theorem box27686_12_gram893_run : box27686_12_gram805_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_12_gram893_run0 :=
  box27686_12_gram893_run0_eq

def box27686_12_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram893_run0 0 0 3 7 (38275011048465) false).map Grid.toRows)
def box27686_12_gram893_left : Option (Grid 12) := box27686_12_gram893_leftRows.map Grid.ofRows
theorem box27686_12_gram893_left_eq : splitChild? row27686Orientation.signs box27686_12_gram893_run0 0 0 3 7 (38275011048465) false = box27686_12_gram893_left := by decide +kernel

def box27686_12_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram893_run0 0 0 3 7 (38275011048465) true).map Grid.toRows)
def box27686_12_gram893_right : Option (Grid 12) := box27686_12_gram893_rightRows.map Grid.ofRows
theorem box27686_12_gram893_right_eq : splitChild? row27686Orientation.signs box27686_12_gram893_run0 0 0 3 7 (38275011048465) true = box27686_12_gram893_right := by decide +kernel

def box27686_12_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram893_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_12_gram894_run0 : Option (Grid 12) := box27686_12_gram894_run0Rows.map Grid.ofRows
theorem box27686_12_gram894_run0_eq : (box27686_12_gram893_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_12_gram894_run0 := by decide +kernel

theorem box27686_12_gram894_run : box27686_12_gram893_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_12_gram894_run0 :=
  box27686_12_gram894_run0_eq

def box27686_12_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram894_run0 0 0 1 10 (182923577977626) false).map Grid.toRows)
def box27686_12_gram894_left : Option (Grid 12) := box27686_12_gram894_leftRows.map Grid.ofRows
theorem box27686_12_gram894_left_eq : splitChild? row27686Orientation.signs box27686_12_gram894_run0 0 0 1 10 (182923577977626) false = box27686_12_gram894_left := by decide +kernel

def box27686_12_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram894_run0 0 0 1 10 (182923577977626) true).map Grid.toRows)
def box27686_12_gram894_right : Option (Grid 12) := box27686_12_gram894_rightRows.map Grid.ofRows
theorem box27686_12_gram894_right_eq : splitChild? row27686Orientation.signs box27686_12_gram894_run0 0 0 1 10 (182923577977626) true = box27686_12_gram894_right := by decide +kernel

def box27686_12_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram894_left.bind (run row27686Orientation.signs 2 0xa931a031))).map Grid.toRows)
def box27686_12_gram895_run0 : Option (Grid 12) := box27686_12_gram895_run0Rows.map Grid.ofRows
theorem box27686_12_gram895_run0_eq : (box27686_12_gram894_left.bind (run row27686Orientation.signs 2 0xa931a031)) = box27686_12_gram895_run0 := by decide +kernel

theorem box27686_12_gram895_run : box27686_12_gram894_left.bind (run row27686Orientation.signs 2 0xa931a031) = box27686_12_gram895_run0 :=
  box27686_12_gram895_run0_eq

def box27686_12_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram895_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
def box27686_12_gram895_left : Option (Grid 12) := box27686_12_gram895_leftRows.map Grid.ofRows
theorem box27686_12_gram895_left_eq : splitChild? row27686Orientation.signs box27686_12_gram895_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram895_left := by decide +kernel

def box27686_12_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram895_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
def box27686_12_gram895_right : Option (Grid 12) := box27686_12_gram895_rightRows.map Grid.ofRows
theorem box27686_12_gram895_right_eq : splitChild? row27686Orientation.signs box27686_12_gram895_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram895_right := by decide +kernel

theorem box27686_12_gram928_run : box27686_12_gram804_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram804_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram804_right

def box27686_12_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram804_right 0 0 1 10 (159657939421676) false).map Grid.toRows)
def box27686_12_gram928_left : Option (Grid 12) := box27686_12_gram928_leftRows.map Grid.ofRows
theorem box27686_12_gram928_left_eq : splitChild? row27686Orientation.signs box27686_12_gram804_right 0 0 1 10 (159657939421676) false = box27686_12_gram928_left := by decide +kernel

def box27686_12_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram804_right 0 0 1 10 (159657939421676) true).map Grid.toRows)
def box27686_12_gram928_right : Option (Grid 12) := box27686_12_gram928_rightRows.map Grid.ofRows
theorem box27686_12_gram928_right_eq : splitChild? row27686Orientation.signs box27686_12_gram804_right 0 0 1 10 (159657939421676) true = box27686_12_gram928_right := by decide +kernel

theorem box27686_12_gram929_run : box27686_12_gram928_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram928_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram928_left

def box27686_12_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram928_left 0 0 3 7 (38275011048465) false).map Grid.toRows)
def box27686_12_gram929_left : Option (Grid 12) := box27686_12_gram929_leftRows.map Grid.ofRows
theorem box27686_12_gram929_left_eq : splitChild? row27686Orientation.signs box27686_12_gram928_left 0 0 3 7 (38275011048465) false = box27686_12_gram929_left := by decide +kernel

def box27686_12_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram928_left 0 0 3 7 (38275011048465) true).map Grid.toRows)
def box27686_12_gram929_right : Option (Grid 12) := box27686_12_gram929_rightRows.map Grid.ofRows
theorem box27686_12_gram929_right_eq : splitChild? row27686Orientation.signs box27686_12_gram928_left 0 0 3 7 (38275011048465) true = box27686_12_gram929_right := by decide +kernel

def box27686_12_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram929_left.bind (run row27686Orientation.signs 3 0x217332707031))).map Grid.toRows)
def box27686_12_gram930_run0 : Option (Grid 12) := box27686_12_gram930_run0Rows.map Grid.ofRows
theorem box27686_12_gram930_run0_eq : (box27686_12_gram929_left.bind (run row27686Orientation.signs 3 0x217332707031)) = box27686_12_gram930_run0 := by decide +kernel

theorem box27686_12_gram930_run : box27686_12_gram929_left.bind (run row27686Orientation.signs 3 0x217332707031) = box27686_12_gram930_run0 :=
  box27686_12_gram930_run0_eq

def box27686_12_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram930_run0 0 0 1 7 (-43329746641928) false).map Grid.toRows)
def box27686_12_gram930_left : Option (Grid 12) := box27686_12_gram930_leftRows.map Grid.ofRows
theorem box27686_12_gram930_left_eq : splitChild? row27686Orientation.signs box27686_12_gram930_run0 0 0 1 7 (-43329746641928) false = box27686_12_gram930_left := by decide +kernel

def box27686_12_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram930_run0 0 0 1 7 (-43329746641928) true).map Grid.toRows)
def box27686_12_gram930_right : Option (Grid 12) := box27686_12_gram930_rightRows.map Grid.ofRows
theorem box27686_12_gram930_right_eq : splitChild? row27686Orientation.signs box27686_12_gram930_run0 0 0 1 7 (-43329746641928) true = box27686_12_gram930_right := by decide +kernel

def box27686_12_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram930_left.bind (run row27686Orientation.signs 15 0x63723210217321303210217321303210217353713210217375a121303210))).map Grid.toRows)
def box27686_12_gram931_run0 : Option (Grid 12) := box27686_12_gram931_run0Rows.map Grid.ofRows
theorem box27686_12_gram931_run0_eq : (box27686_12_gram930_left.bind (run row27686Orientation.signs 15 0x63723210217321303210217321303210217353713210217375a121303210)) = box27686_12_gram931_run0 := by decide +kernel

theorem box27686_12_gram931_run : box27686_12_gram930_left.bind (run row27686Orientation.signs 15 0x63723210217321303210217321303210217353713210217375a121303210) = box27686_12_gram931_run0 :=
  box27686_12_gram931_run0_eq

def box27686_12_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram931_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
def box27686_12_gram931_left : Option (Grid 12) := box27686_12_gram931_leftRows.map Grid.ofRows
theorem box27686_12_gram931_left_eq : splitChild? row27686Orientation.signs box27686_12_gram931_run0 0 0 1 10 (136392300865726) false = box27686_12_gram931_left := by decide +kernel

def box27686_12_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram931_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
def box27686_12_gram931_right : Option (Grid 12) := box27686_12_gram931_rightRows.map Grid.ofRows
theorem box27686_12_gram931_right_eq : splitChild? row27686Orientation.signs box27686_12_gram931_run0 0 0 1 10 (136392300865726) true = box27686_12_gram931_right := by decide +kernel

theorem box27686_12_gram953_run : box27686_12_gram929_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram929_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram929_right

def box27686_12_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram929_right 0 0 1 7 (-43329746641928) false).map Grid.toRows)
def box27686_12_gram953_left : Option (Grid 12) := box27686_12_gram953_leftRows.map Grid.ofRows
theorem box27686_12_gram953_left_eq : splitChild? row27686Orientation.signs box27686_12_gram929_right 0 0 1 7 (-43329746641928) false = box27686_12_gram953_left := by decide +kernel

def box27686_12_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram929_right 0 0 1 7 (-43329746641928) true).map Grid.toRows)
def box27686_12_gram953_right : Option (Grid 12) := box27686_12_gram953_rightRows.map Grid.ofRows
theorem box27686_12_gram953_right_eq : splitChild? row27686Orientation.signs box27686_12_gram929_right 0 0 1 7 (-43329746641928) true = box27686_12_gram953_right := by decide +kernel

def box27686_12_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram953_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_12_gram954_run0 : Option (Grid 12) := box27686_12_gram954_run0Rows.map Grid.ofRows
theorem box27686_12_gram954_run0_eq : (box27686_12_gram953_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_12_gram954_run0 := by decide +kernel

theorem box27686_12_gram954_run : box27686_12_gram953_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_12_gram954_run0 :=
  box27686_12_gram954_run0_eq

def box27686_12_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram954_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
def box27686_12_gram954_left : Option (Grid 12) := box27686_12_gram954_leftRows.map Grid.ofRows
theorem box27686_12_gram954_left_eq : splitChild? row27686Orientation.signs box27686_12_gram954_run0 0 0 1 10 (136392300865726) false = box27686_12_gram954_left := by decide +kernel

def box27686_12_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram954_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
def box27686_12_gram954_right : Option (Grid 12) := box27686_12_gram954_rightRows.map Grid.ofRows
theorem box27686_12_gram954_right_eq : splitChild? row27686Orientation.signs box27686_12_gram954_run0 0 0 1 10 (136392300865726) true = box27686_12_gram954_right := by decide +kernel

theorem box27686_12_gram1017_run : box27686_12_gram803_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram803_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram803_right

def box27686_12_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram803_right 0 0 1 7 (-66595385197878) false).map Grid.toRows)
def box27686_12_gram1017_left : Option (Grid 12) := box27686_12_gram1017_leftRows.map Grid.ofRows
theorem box27686_12_gram1017_left_eq : splitChild? row27686Orientation.signs box27686_12_gram803_right 0 0 1 7 (-66595385197878) false = box27686_12_gram1017_left := by decide +kernel

def box27686_12_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram803_right 0 0 1 7 (-66595385197878) true).map Grid.toRows)
def box27686_12_gram1017_right : Option (Grid 12) := box27686_12_gram1017_rightRows.map Grid.ofRows
theorem box27686_12_gram1017_right_eq : splitChild? row27686Orientation.signs box27686_12_gram803_right 0 0 1 7 (-66595385197878) true = box27686_12_gram1017_right := by decide +kernel

theorem box27686_12_gram1018_run : box27686_12_gram1017_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1017_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1017_left

def box27686_12_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1017_left 0 0 1 10 (159657939421676) false).map Grid.toRows)
def box27686_12_gram1018_left : Option (Grid 12) := box27686_12_gram1018_leftRows.map Grid.ofRows
theorem box27686_12_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1017_left 0 0 1 10 (159657939421676) false = box27686_12_gram1018_left := by decide +kernel

def box27686_12_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1017_left 0 0 1 10 (159657939421676) true).map Grid.toRows)
def box27686_12_gram1018_right : Option (Grid 12) := box27686_12_gram1018_rightRows.map Grid.ofRows
theorem box27686_12_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1017_left 0 0 1 10 (159657939421676) true = box27686_12_gram1018_right := by decide +kernel

def box27686_12_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1018_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_12_gram1019_run0 : Option (Grid 12) := box27686_12_gram1019_run0Rows.map Grid.ofRows
theorem box27686_12_gram1019_run0_eq : (box27686_12_gram1018_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_12_gram1019_run0 := by decide +kernel

theorem box27686_12_gram1019_run : box27686_12_gram1018_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_12_gram1019_run0 :=
  box27686_12_gram1019_run0_eq

def box27686_12_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1019_run0 0 0 3 7 (86250498329925) false).map Grid.toRows)
def box27686_12_gram1019_left : Option (Grid 12) := box27686_12_gram1019_leftRows.map Grid.ofRows
theorem box27686_12_gram1019_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1019_run0 0 0 3 7 (86250498329925) false = box27686_12_gram1019_left := by decide +kernel

def box27686_12_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1019_run0 0 0 3 7 (86250498329925) true).map Grid.toRows)
def box27686_12_gram1019_right : Option (Grid 12) := box27686_12_gram1019_rightRows.map Grid.ofRows
theorem box27686_12_gram1019_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1019_run0 0 0 3 7 (86250498329925) true = box27686_12_gram1019_right := by decide +kernel

theorem box27686_12_gram1069_run : box27686_12_gram1017_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1017_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1017_right

def box27686_12_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1017_right 0 0 1 10 (159657939421676) false).map Grid.toRows)
def box27686_12_gram1069_left : Option (Grid 12) := box27686_12_gram1069_leftRows.map Grid.ofRows
theorem box27686_12_gram1069_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1017_right 0 0 1 10 (159657939421676) false = box27686_12_gram1069_left := by decide +kernel

def box27686_12_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1017_right 0 0 1 10 (159657939421676) true).map Grid.toRows)
def box27686_12_gram1069_right : Option (Grid 12) := box27686_12_gram1069_rightRows.map Grid.ofRows
theorem box27686_12_gram1069_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1017_right 0 0 1 10 (159657939421676) true = box27686_12_gram1069_right := by decide +kernel

theorem box27686_12_gram1070_run : box27686_12_gram1069_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1069_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1069_left

def box27686_12_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1069_left 0 0 3 7 (86250498329925) false).map Grid.toRows)
def box27686_12_gram1070_left : Option (Grid 12) := box27686_12_gram1070_leftRows.map Grid.ofRows
theorem box27686_12_gram1070_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1069_left 0 0 3 7 (86250498329925) false = box27686_12_gram1070_left := by decide +kernel

def box27686_12_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1069_left 0 0 3 7 (86250498329925) true).map Grid.toRows)
def box27686_12_gram1070_right : Option (Grid 12) := box27686_12_gram1070_rightRows.map Grid.ofRows
theorem box27686_12_gram1070_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1069_left 0 0 3 7 (86250498329925) true = box27686_12_gram1070_right := by decide +kernel

theorem box27686_12_gram1071_run : box27686_12_gram1070_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1070_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1070_left

def box27686_12_gram1071_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1070_left 0 0 1 7 (-43329746641928) false).map Grid.toRows)
def box27686_12_gram1071_left : Option (Grid 12) := box27686_12_gram1071_leftRows.map Grid.ofRows
theorem box27686_12_gram1071_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1070_left 0 0 1 7 (-43329746641928) false = box27686_12_gram1071_left := by decide +kernel

def box27686_12_gram1071_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1070_left 0 0 1 7 (-43329746641928) true).map Grid.toRows)
def box27686_12_gram1071_right : Option (Grid 12) := box27686_12_gram1071_rightRows.map Grid.ofRows
theorem box27686_12_gram1071_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1070_left 0 0 1 7 (-43329746641928) true = box27686_12_gram1071_right := by decide +kernel

def box27686_12_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1071_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_12_gram1072_run0 : Option (Grid 12) := box27686_12_gram1072_run0Rows.map Grid.ofRows
theorem box27686_12_gram1072_run0_eq : (box27686_12_gram1071_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_12_gram1072_run0 := by decide +kernel

theorem box27686_12_gram1072_run : box27686_12_gram1071_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_12_gram1072_run0 :=
  box27686_12_gram1072_run0_eq

def box27686_12_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1072_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
def box27686_12_gram1072_left : Option (Grid 12) := box27686_12_gram1072_leftRows.map Grid.ofRows
theorem box27686_12_gram1072_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1072_run0 0 0 1 10 (136392300865726) false = box27686_12_gram1072_left := by decide +kernel

def box27686_12_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1072_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
def box27686_12_gram1072_right : Option (Grid 12) := box27686_12_gram1072_rightRows.map Grid.ofRows
theorem box27686_12_gram1072_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1072_run0 0 0 1 10 (136392300865726) true = box27686_12_gram1072_right := by decide +kernel

theorem box27686_12_gram1126_run : box27686_12_gram1070_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1070_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1070_right

def box27686_12_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1070_right 0 0 1 7 (-43329746641928) false).map Grid.toRows)
def box27686_12_gram1126_left : Option (Grid 12) := box27686_12_gram1126_leftRows.map Grid.ofRows
theorem box27686_12_gram1126_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1070_right 0 0 1 7 (-43329746641928) false = box27686_12_gram1126_left := by decide +kernel

def box27686_12_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1070_right 0 0 1 7 (-43329746641928) true).map Grid.toRows)
def box27686_12_gram1126_right : Option (Grid 12) := box27686_12_gram1126_rightRows.map Grid.ofRows
theorem box27686_12_gram1126_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1070_right 0 0 1 7 (-43329746641928) true = box27686_12_gram1126_right := by decide +kernel

theorem box27686_12_gram1182_run : box27686_12_gram442_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram442_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram442_right

def box27686_12_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram442_right 0 0 1 10 (113126662309777) false).map Grid.toRows)
def box27686_12_gram1182_left : Option (Grid 12) := box27686_12_gram1182_leftRows.map Grid.ofRows
theorem box27686_12_gram1182_left_eq : splitChild? row27686Orientation.signs box27686_12_gram442_right 0 0 1 10 (113126662309777) false = box27686_12_gram1182_left := by decide +kernel

def box27686_12_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram442_right 0 0 1 10 (113126662309777) true).map Grid.toRows)
def box27686_12_gram1182_right : Option (Grid 12) := box27686_12_gram1182_rightRows.map Grid.ofRows
theorem box27686_12_gram1182_right_eq : splitChild? row27686Orientation.signs box27686_12_gram442_right 0 0 1 10 (113126662309777) true = box27686_12_gram1182_right := by decide +kernel

theorem box27686_12_gram1183_run : box27686_12_gram1182_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1182_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1182_left

def box27686_12_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1182_left 0 0 1 7 (-86664511751657) false).map Grid.toRows)
def box27686_12_gram1183_left : Option (Grid 12) := box27686_12_gram1183_leftRows.map Grid.ofRows
theorem box27686_12_gram1183_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1182_left 0 0 1 7 (-86664511751657) false = box27686_12_gram1183_left := by decide +kernel

def box27686_12_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1182_left 0 0 1 7 (-86664511751657) true).map Grid.toRows)
def box27686_12_gram1183_right : Option (Grid 12) := box27686_12_gram1183_rightRows.map Grid.ofRows
theorem box27686_12_gram1183_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1182_left 0 0 1 7 (-86664511751657) true = box27686_12_gram1183_right := by decide +kernel

theorem box27686_12_gram1185_run : box27686_12_gram1183_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1183_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1183_right

def box27686_12_gram1185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1183_right 0 0 3 7 (158213729252115) false).map Grid.toRows)
def box27686_12_gram1185_left : Option (Grid 12) := box27686_12_gram1185_leftRows.map Grid.ofRows
theorem box27686_12_gram1185_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1183_right 0 0 3 7 (158213729252115) false = box27686_12_gram1185_left := by decide +kernel

def box27686_12_gram1185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1183_right 0 0 3 7 (158213729252115) true).map Grid.toRows)
def box27686_12_gram1185_right : Option (Grid 12) := box27686_12_gram1185_rightRows.map Grid.ofRows
theorem box27686_12_gram1185_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1183_right 0 0 3 7 (158213729252115) true = box27686_12_gram1185_right := by decide +kernel

theorem box27686_12_gram1186_run : box27686_12_gram1185_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1185_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1185_left

def box27686_12_gram1186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1185_left 0 0 1 10 (66595385197877) false).map Grid.toRows)
def box27686_12_gram1186_left : Option (Grid 12) := box27686_12_gram1186_leftRows.map Grid.ofRows
theorem box27686_12_gram1186_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1185_left 0 0 1 10 (66595385197877) false = box27686_12_gram1186_left := by decide +kernel

def box27686_12_gram1186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1185_left 0 0 1 10 (66595385197877) true).map Grid.toRows)
def box27686_12_gram1186_right : Option (Grid 12) := box27686_12_gram1186_rightRows.map Grid.ofRows
theorem box27686_12_gram1186_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1185_left 0 0 1 10 (66595385197877) true = box27686_12_gram1186_right := by decide +kernel

def box27686_12_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1186_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_12_gram1200_run0 : Option (Grid 12) := box27686_12_gram1200_run0Rows.map Grid.ofRows
theorem box27686_12_gram1200_run0_eq : (box27686_12_gram1186_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_12_gram1200_run0 := by decide +kernel

theorem box27686_12_gram1200_run : box27686_12_gram1186_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_12_gram1200_run0 :=
  box27686_12_gram1200_run0_eq

def box27686_12_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1200_run0 0 0 1 7 (-53364309918818) false).map Grid.toRows)
def box27686_12_gram1200_left : Option (Grid 12) := box27686_12_gram1200_leftRows.map Grid.ofRows
theorem box27686_12_gram1200_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1200_run0 0 0 1 7 (-53364309918818) false = box27686_12_gram1200_left := by decide +kernel

def box27686_12_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1200_run0 0 0 1 7 (-53364309918818) true).map Grid.toRows)
def box27686_12_gram1200_right : Option (Grid 12) := box27686_12_gram1200_rightRows.map Grid.ofRows
theorem box27686_12_gram1200_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1200_run0 0 0 1 7 (-53364309918818) true = box27686_12_gram1200_right := by decide +kernel

def box27686_12_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1200_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
def box27686_12_gram1206_run0 : Option (Grid 12) := box27686_12_gram1206_run0Rows.map Grid.ofRows
theorem box27686_12_gram1206_run0_eq : (box27686_12_gram1200_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_12_gram1206_run0 := by decide +kernel

theorem box27686_12_gram1206_run : box27686_12_gram1200_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_12_gram1206_run0 :=
  box27686_12_gram1206_run0_eq

def box27686_12_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1206_run0 0 0 3 7 (134225985611385) false).map Grid.toRows)
def box27686_12_gram1206_left : Option (Grid 12) := box27686_12_gram1206_leftRows.map Grid.ofRows
theorem box27686_12_gram1206_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1206_run0 0 0 3 7 (134225985611385) false = box27686_12_gram1206_left := by decide +kernel

def box27686_12_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1206_run0 0 0 3 7 (134225985611385) true).map Grid.toRows)
def box27686_12_gram1206_right : Option (Grid 12) := box27686_12_gram1206_rightRows.map Grid.ofRows
theorem box27686_12_gram1206_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1206_run0 0 0 3 7 (134225985611385) true = box27686_12_gram1206_right := by decide +kernel

theorem box27686_12_gram1207_run : box27686_12_gram1206_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram1206_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram1206_left

def box27686_12_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1206_left 0 0 1 10 (89861023753827) false).map Grid.toRows)
def box27686_12_gram1207_left : Option (Grid 12) := box27686_12_gram1207_leftRows.map Grid.ofRows
theorem box27686_12_gram1207_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1206_left 0 0 1 10 (89861023753827) false = box27686_12_gram1207_left := by decide +kernel

def box27686_12_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1206_left 0 0 1 10 (89861023753827) true).map Grid.toRows)
def box27686_12_gram1207_right : Option (Grid 12) := box27686_12_gram1207_rightRows.map Grid.ofRows
theorem box27686_12_gram1207_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1206_left 0 0 1 10 (89861023753827) true = box27686_12_gram1207_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
