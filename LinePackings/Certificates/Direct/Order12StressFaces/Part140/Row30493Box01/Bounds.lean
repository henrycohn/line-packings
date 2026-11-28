module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box30493_1_start : Option (Grid 12) := box30493_1_startRows.map Grid.ofRows
theorem box30493_1_start_eq : (some (angleStart row30493Pattern row30493Cuts (204157319045446, 204526754952379))) = box30493_1_start := by decide +kernel

def box30493_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_start.bind (run row30493Orientation.signs 4 0xb275b16550612160))).map Grid.toRows)
def box30493_1_gram0_run0 : Option (Grid 12) := box30493_1_gram0_run0Rows.map Grid.ofRows
theorem box30493_1_gram0_run0_eq : (box30493_1_start.bind (run row30493Orientation.signs 4 0xb275b16550612160)) = box30493_1_gram0_run0 := by decide +kernel

theorem box30493_1_gram0_run : box30493_1_start.bind (run row30493Orientation.signs 4 0xb275b16550612160) = box30493_1_gram0_run0 :=
  box30493_1_gram0_run0_eq

def box30493_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram0_run0 0 0 2 3 (109603744591009) false).map Grid.toRows)
def box30493_1_gram0_left : Option (Grid 12) := box30493_1_gram0_leftRows.map Grid.ofRows
theorem box30493_1_gram0_left_eq : splitChild? row30493Orientation.signs box30493_1_gram0_run0 0 0 2 3 (109603744591009) false = box30493_1_gram0_left := by decide +kernel

def box30493_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram0_run0 0 0 2 3 (109603744591009) true).map Grid.toRows)
def box30493_1_gram0_right : Option (Grid 12) := box30493_1_gram0_rightRows.map Grid.ofRows
theorem box30493_1_gram0_right_eq : splitChild? row30493Orientation.signs box30493_1_gram0_run0 0 0 2 3 (109603744591009) true = box30493_1_gram0_right := by decide +kernel

def box30493_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram0_left.bind (run row30493Orientation.signs 2 0xb0727032))).map Grid.toRows)
def box30493_1_gram1_run0 : Option (Grid 12) := box30493_1_gram1_run0Rows.map Grid.ofRows
theorem box30493_1_gram1_run0_eq : (box30493_1_gram0_left.bind (run row30493Orientation.signs 2 0xb0727032)) = box30493_1_gram1_run0 := by decide +kernel

theorem box30493_1_gram1_run : box30493_1_gram0_left.bind (run row30493Orientation.signs 2 0xb0727032) = box30493_1_gram1_run0 :=
  box30493_1_gram1_run0_eq

def box30493_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram1_run0 0 0 3 5 (-109603744591010) false).map Grid.toRows)
def box30493_1_gram1_left : Option (Grid 12) := box30493_1_gram1_leftRows.map Grid.ofRows
theorem box30493_1_gram1_left_eq : splitChild? row30493Orientation.signs box30493_1_gram1_run0 0 0 3 5 (-109603744591010) false = box30493_1_gram1_left := by decide +kernel

def box30493_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram1_run0 0 0 3 5 (-109603744591010) true).map Grid.toRows)
def box30493_1_gram1_right : Option (Grid 12) := box30493_1_gram1_rightRows.map Grid.ofRows
theorem box30493_1_gram1_right_eq : splitChild? row30493Orientation.signs box30493_1_gram1_run0 0 0 3 5 (-109603744591010) true = box30493_1_gram1_right := by decide +kernel

theorem box30493_1_gram33_run : box30493_1_gram1_right.bind (run row30493Orientation.signs 0 0x0) = box30493_1_gram1_right :=
  run_from_zero row30493Orientation.signs 0 box30493_1_gram1_right

def box30493_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram1_right 0 0 3 5 (-62142239410325) false).map Grid.toRows)
def box30493_1_gram33_left : Option (Grid 12) := box30493_1_gram33_leftRows.map Grid.ofRows
theorem box30493_1_gram33_left_eq : splitChild? row30493Orientation.signs box30493_1_gram1_right 0 0 3 5 (-62142239410325) false = box30493_1_gram33_left := by decide +kernel

def box30493_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram1_right 0 0 3 5 (-62142239410325) true).map Grid.toRows)
def box30493_1_gram33_right : Option (Grid 12) := box30493_1_gram33_rightRows.map Grid.ofRows
theorem box30493_1_gram33_right_eq : splitChild? row30493Orientation.signs box30493_1_gram1_right 0 0 3 5 (-62142239410325) true = box30493_1_gram33_right := by decide +kernel

theorem box30493_1_gram34_run : box30493_1_gram33_left.bind (run row30493Orientation.signs 0 0x0) = box30493_1_gram33_left :=
  run_from_zero row30493Orientation.signs 0 box30493_1_gram33_left

def box30493_1_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram33_left 0 0 2 3 (62142239410324) false).map Grid.toRows)
def box30493_1_gram34_left : Option (Grid 12) := box30493_1_gram34_leftRows.map Grid.ofRows
theorem box30493_1_gram34_left_eq : splitChild? row30493Orientation.signs box30493_1_gram33_left 0 0 2 3 (62142239410324) false = box30493_1_gram34_left := by decide +kernel

def box30493_1_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram33_left 0 0 2 3 (62142239410324) true).map Grid.toRows)
def box30493_1_gram34_right : Option (Grid 12) := box30493_1_gram34_rightRows.map Grid.ofRows
theorem box30493_1_gram34_right_eq : splitChild? row30493Orientation.signs box30493_1_gram33_left 0 0 2 3 (62142239410324) true = box30493_1_gram34_right := by decide +kernel

theorem box30493_1_gram40_run : box30493_1_gram34_right.bind (run row30493Orientation.signs 0 0x0) = box30493_1_gram34_right :=
  run_from_zero row30493Orientation.signs 0 box30493_1_gram34_right

def box30493_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram34_right 0 0 2 3 (85872992000666) false).map Grid.toRows)
def box30493_1_gram40_left : Option (Grid 12) := box30493_1_gram40_leftRows.map Grid.ofRows
theorem box30493_1_gram40_left_eq : splitChild? row30493Orientation.signs box30493_1_gram34_right 0 0 2 3 (85872992000666) false = box30493_1_gram40_left := by decide +kernel

def box30493_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram34_right 0 0 2 3 (85872992000666) true).map Grid.toRows)
def box30493_1_gram40_right : Option (Grid 12) := box30493_1_gram40_rightRows.map Grid.ofRows
theorem box30493_1_gram40_right_eq : splitChild? row30493Orientation.signs box30493_1_gram34_right 0 0 2 3 (85872992000666) true = box30493_1_gram40_right := by decide +kernel

def box30493_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram33_right.bind (run row30493Orientation.signs 1 0xb375))).map Grid.toRows)
def box30493_1_gram83_run0 : Option (Grid 12) := box30493_1_gram83_run0Rows.map Grid.ofRows
theorem box30493_1_gram83_run0_eq : (box30493_1_gram33_right.bind (run row30493Orientation.signs 1 0xb375)) = box30493_1_gram83_run0 := by decide +kernel

theorem box30493_1_gram83_run : box30493_1_gram33_right.bind (run row30493Orientation.signs 1 0xb375) = box30493_1_gram83_run0 :=
  box30493_1_gram83_run0_eq

def box30493_1_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram83_run0 0 0 2 3 (62142239410324) false).map Grid.toRows)
def box30493_1_gram83_left : Option (Grid 12) := box30493_1_gram83_leftRows.map Grid.ofRows
theorem box30493_1_gram83_left_eq : splitChild? row30493Orientation.signs box30493_1_gram83_run0 0 0 2 3 (62142239410324) false = box30493_1_gram83_left := by decide +kernel

def box30493_1_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram83_run0 0 0 2 3 (62142239410324) true).map Grid.toRows)
def box30493_1_gram83_right : Option (Grid 12) := box30493_1_gram83_rightRows.map Grid.ofRows
theorem box30493_1_gram83_right_eq : splitChild? row30493Orientation.signs box30493_1_gram83_run0 0 0 2 3 (62142239410324) true = box30493_1_gram83_right := by decide +kernel

def box30493_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_1_gram83_right.bind (run row30493Orientation.signs 2 0x50733120))).map Grid.toRows)
def box30493_1_gram85_run0 : Option (Grid 12) := box30493_1_gram85_run0Rows.map Grid.ofRows
theorem box30493_1_gram85_run0_eq : (box30493_1_gram83_right.bind (run row30493Orientation.signs 2 0x50733120)) = box30493_1_gram85_run0 := by decide +kernel

theorem box30493_1_gram85_run : box30493_1_gram83_right.bind (run row30493Orientation.signs 2 0x50733120) = box30493_1_gram85_run0 :=
  box30493_1_gram85_run0_eq

def box30493_1_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram85_run0 0 0 2 3 (85872992000666) false).map Grid.toRows)
def box30493_1_gram85_left : Option (Grid 12) := box30493_1_gram85_leftRows.map Grid.ofRows
theorem box30493_1_gram85_left_eq : splitChild? row30493Orientation.signs box30493_1_gram85_run0 0 0 2 3 (85872992000666) false = box30493_1_gram85_left := by decide +kernel

def box30493_1_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_1_gram85_run0 0 0 2 3 (85872992000666) true).map Grid.toRows)
def box30493_1_gram85_right : Option (Grid 12) := box30493_1_gram85_rightRows.map Grid.ofRows
theorem box30493_1_gram85_right_eq : splitChild? row30493Orientation.signs box30493_1_gram85_run0 0 0 2 3 (85872992000666) true = box30493_1_gram85_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
