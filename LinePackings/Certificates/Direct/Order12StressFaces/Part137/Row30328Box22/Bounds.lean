module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_22_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (207851678114774, 208036396068240)))).map Grid.toRows)
def box30328_22_start : Option (Grid 12) := box30328_22_startRows.map Grid.ofRows
theorem box30328_22_start_eq : (some (angleStart row30328Pattern row30328Cuts (207851678114774, 208036396068240))) = box30328_22_start := by decide +kernel

def box30328_22_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_start.bind (run row30328Orientation.signs 2 0x65a263a2))).map Grid.toRows)
def box30328_22_gram0_run0 : Option (Grid 12) := box30328_22_gram0_run0Rows.map Grid.ofRows
theorem box30328_22_gram0_run0_eq : (box30328_22_start.bind (run row30328Orientation.signs 2 0x65a263a2)) = box30328_22_gram0_run0 := by decide +kernel

theorem box30328_22_gram0_run : box30328_22_start.bind (run row30328Orientation.signs 2 0x65a263a2) = box30328_22_gram0_run0 :=
  box30328_22_gram0_run0_eq

def box30328_22_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram0_run0 0 0 0 5 (116766183236669) false).map Grid.toRows)
def box30328_22_gram0_left : Option (Grid 12) := box30328_22_gram0_leftRows.map Grid.ofRows
theorem box30328_22_gram0_left_eq : splitChild? row30328Orientation.signs box30328_22_gram0_run0 0 0 0 5 (116766183236669) false = box30328_22_gram0_left := by decide +kernel

def box30328_22_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram0_run0 0 0 0 5 (116766183236669) true).map Grid.toRows)
def box30328_22_gram0_right : Option (Grid 12) := box30328_22_gram0_rightRows.map Grid.ofRows
theorem box30328_22_gram0_right_eq : splitChild? row30328Orientation.signs box30328_22_gram0_run0 0 0 0 5 (116766183236669) true = box30328_22_gram0_right := by decide +kernel

def box30328_22_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram0_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
def box30328_22_gram1_run0 : Option (Grid 12) := box30328_22_gram1_run0Rows.map Grid.ofRows
theorem box30328_22_gram1_run0_eq : (box30328_22_gram0_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_22_gram1_run0 := by decide +kernel

theorem box30328_22_gram1_run : box30328_22_gram0_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_22_gram1_run0 :=
  box30328_22_gram1_run0_eq

def box30328_22_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram1_run0 0 0 0 7 (116766183236669) false).map Grid.toRows)
def box30328_22_gram1_left : Option (Grid 12) := box30328_22_gram1_leftRows.map Grid.ofRows
theorem box30328_22_gram1_left_eq : splitChild? row30328Orientation.signs box30328_22_gram1_run0 0 0 0 7 (116766183236669) false = box30328_22_gram1_left := by decide +kernel

def box30328_22_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram1_run0 0 0 0 7 (116766183236669) true).map Grid.toRows)
def box30328_22_gram1_right : Option (Grid 12) := box30328_22_gram1_rightRows.map Grid.ofRows
theorem box30328_22_gram1_right_eq : splitChild? row30328Orientation.signs box30328_22_gram1_run0 0 0 0 7 (116766183236669) true = box30328_22_gram1_right := by decide +kernel

theorem box30328_22_gram2_run : box30328_22_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram1_left

def box30328_22_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram1_left 0 0 5 7 (-124475036609516) false).map Grid.toRows)
def box30328_22_gram2_left : Option (Grid 12) := box30328_22_gram2_leftRows.map Grid.ofRows
theorem box30328_22_gram2_left_eq : splitChild? row30328Orientation.signs box30328_22_gram1_left 0 0 5 7 (-124475036609516) false = box30328_22_gram2_left := by decide +kernel

def box30328_22_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram1_left 0 0 5 7 (-124475036609516) true).map Grid.toRows)
def box30328_22_gram2_right : Option (Grid 12) := box30328_22_gram2_rightRows.map Grid.ofRows
theorem box30328_22_gram2_right_eq : splitChild? row30328Orientation.signs box30328_22_gram1_left 0 0 5 7 (-124475036609516) true = box30328_22_gram2_right := by decide +kernel

theorem box30328_22_gram3_run : box30328_22_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram2_left

def box30328_22_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram2_left 0 0 0 5 (71131076820883) false).map Grid.toRows)
def box30328_22_gram3_left : Option (Grid 12) := box30328_22_gram3_leftRows.map Grid.ofRows
theorem box30328_22_gram3_left_eq : splitChild? row30328Orientation.signs box30328_22_gram2_left 0 0 0 5 (71131076820883) false = box30328_22_gram3_left := by decide +kernel

def box30328_22_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram2_left 0 0 0 5 (71131076820883) true).map Grid.toRows)
def box30328_22_gram3_right : Option (Grid 12) := box30328_22_gram3_rightRows.map Grid.ofRows
theorem box30328_22_gram3_right_eq : splitChild? row30328Orientation.signs box30328_22_gram2_left 0 0 0 5 (71131076820883) true = box30328_22_gram3_right := by decide +kernel

def box30328_22_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
def box30328_22_gram5_run0 : Option (Grid 12) := box30328_22_gram5_run0Rows.map Grid.ofRows
theorem box30328_22_gram5_run0_eq : (box30328_22_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_22_gram5_run0 := by decide +kernel

theorem box30328_22_gram5_run : box30328_22_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_22_gram5_run0 :=
  box30328_22_gram5_run0_eq

def box30328_22_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram5_run0 0 0 0 7 (71131076820883) false).map Grid.toRows)
def box30328_22_gram5_left : Option (Grid 12) := box30328_22_gram5_leftRows.map Grid.ofRows
theorem box30328_22_gram5_left_eq : splitChild? row30328Orientation.signs box30328_22_gram5_run0 0 0 0 7 (71131076820883) false = box30328_22_gram5_left := by decide +kernel

def box30328_22_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram5_run0 0 0 0 7 (71131076820883) true).map Grid.toRows)
def box30328_22_gram5_right : Option (Grid 12) := box30328_22_gram5_rightRows.map Grid.ofRows
theorem box30328_22_gram5_right_eq : splitChild? row30328Orientation.signs box30328_22_gram5_run0 0 0 0 7 (71131076820883) true = box30328_22_gram5_right := by decide +kernel

def box30328_22_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram5_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_22_gram11_run0 : Option (Grid 12) := box30328_22_gram11_run0Rows.map Grid.ofRows
theorem box30328_22_gram11_run0_eq : (box30328_22_gram5_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_22_gram11_run0 := by decide +kernel

theorem box30328_22_gram11_run : box30328_22_gram5_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_22_gram11_run0 :=
  box30328_22_gram11_run0_eq

def box30328_22_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram11_run0 0 0 5 7 (-166255716338878) false).map Grid.toRows)
def box30328_22_gram11_left : Option (Grid 12) := box30328_22_gram11_leftRows.map Grid.ofRows
theorem box30328_22_gram11_left_eq : splitChild? row30328Orientation.signs box30328_22_gram11_run0 0 0 5 7 (-166255716338878) false = box30328_22_gram11_left := by decide +kernel

def box30328_22_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram11_run0 0 0 5 7 (-166255716338878) true).map Grid.toRows)
def box30328_22_gram11_right : Option (Grid 12) := box30328_22_gram11_rightRows.map Grid.ofRows
theorem box30328_22_gram11_right_eq : splitChild? row30328Orientation.signs box30328_22_gram11_run0 0 0 5 7 (-166255716338878) true = box30328_22_gram11_right := by decide +kernel

def box30328_22_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram11_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_22_gram12_run0 : Option (Grid 12) := box30328_22_gram12_run0Rows.map Grid.ofRows
theorem box30328_22_gram12_run0_eq : (box30328_22_gram11_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_22_gram12_run0 := by decide +kernel

theorem box30328_22_gram12_run : box30328_22_gram11_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_22_gram12_run0 :=
  box30328_22_gram12_run0_eq

def box30328_22_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram12_run0 0 0 0 5 (93948630028776) false).map Grid.toRows)
def box30328_22_gram12_left : Option (Grid 12) := box30328_22_gram12_leftRows.map Grid.ofRows
theorem box30328_22_gram12_left_eq : splitChild? row30328Orientation.signs box30328_22_gram12_run0 0 0 0 5 (93948630028776) false = box30328_22_gram12_left := by decide +kernel

def box30328_22_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram12_run0 0 0 0 5 (93948630028776) true).map Grid.toRows)
def box30328_22_gram12_right : Option (Grid 12) := box30328_22_gram12_rightRows.map Grid.ofRows
theorem box30328_22_gram12_right_eq : splitChild? row30328Orientation.signs box30328_22_gram12_run0 0 0 0 5 (93948630028776) true = box30328_22_gram12_right := by decide +kernel

def box30328_22_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram12_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_22_gram34_run0 : Option (Grid 12) := box30328_22_gram34_run0Rows.map Grid.ofRows
theorem box30328_22_gram34_run0_eq : (box30328_22_gram12_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_22_gram34_run0 := by decide +kernel

theorem box30328_22_gram34_run : box30328_22_gram12_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_22_gram34_run0 :=
  box30328_22_gram34_run0_eq

def box30328_22_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram34_run0 0 0 0 7 (93948630028776) false).map Grid.toRows)
def box30328_22_gram34_left : Option (Grid 12) := box30328_22_gram34_leftRows.map Grid.ofRows
theorem box30328_22_gram34_left_eq : splitChild? row30328Orientation.signs box30328_22_gram34_run0 0 0 0 7 (93948630028776) false = box30328_22_gram34_left := by decide +kernel

def box30328_22_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram34_run0 0 0 0 7 (93948630028776) true).map Grid.toRows)
def box30328_22_gram34_right : Option (Grid 12) := box30328_22_gram34_rightRows.map Grid.ofRows
theorem box30328_22_gram34_right_eq : splitChild? row30328Orientation.signs box30328_22_gram34_run0 0 0 0 7 (93948630028776) true = box30328_22_gram34_right := by decide +kernel

def box30328_22_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_22_gram87_run0 : Option (Grid 12) := box30328_22_gram87_run0Rows.map Grid.ofRows
theorem box30328_22_gram87_run0_eq : (box30328_22_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_22_gram87_run0 := by decide +kernel

theorem box30328_22_gram87_run : box30328_22_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_22_gram87_run0 :=
  box30328_22_gram87_run0_eq

def box30328_22_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram87_run0 0 0 5 7 (-124475036609516) false).map Grid.toRows)
def box30328_22_gram87_left : Option (Grid 12) := box30328_22_gram87_leftRows.map Grid.ofRows
theorem box30328_22_gram87_left_eq : splitChild? row30328Orientation.signs box30328_22_gram87_run0 0 0 5 7 (-124475036609516) false = box30328_22_gram87_left := by decide +kernel

def box30328_22_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram87_run0 0 0 5 7 (-124475036609516) true).map Grid.toRows)
def box30328_22_gram87_right : Option (Grid 12) := box30328_22_gram87_rightRows.map Grid.ofRows
theorem box30328_22_gram87_right_eq : splitChild? row30328Orientation.signs box30328_22_gram87_run0 0 0 5 7 (-124475036609516) true = box30328_22_gram87_right := by decide +kernel

theorem box30328_22_gram88_run : box30328_22_gram87_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram87_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram87_left

def box30328_22_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram87_left 0 0 0 5 (71131076820883) false).map Grid.toRows)
def box30328_22_gram88_left : Option (Grid 12) := box30328_22_gram88_leftRows.map Grid.ofRows
theorem box30328_22_gram88_left_eq : splitChild? row30328Orientation.signs box30328_22_gram87_left 0 0 0 5 (71131076820883) false = box30328_22_gram88_left := by decide +kernel

def box30328_22_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram87_left 0 0 0 5 (71131076820883) true).map Grid.toRows)
def box30328_22_gram88_right : Option (Grid 12) := box30328_22_gram88_rightRows.map Grid.ofRows
theorem box30328_22_gram88_right_eq : splitChild? row30328Orientation.signs box30328_22_gram87_left 0 0 0 5 (71131076820883) true = box30328_22_gram88_right := by decide +kernel

theorem box30328_22_gram90_run : box30328_22_gram88_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram88_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram88_right

def box30328_22_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram88_right 0 0 0 7 (162401289652454) false).map Grid.toRows)
def box30328_22_gram90_left : Option (Grid 12) := box30328_22_gram90_leftRows.map Grid.ofRows
theorem box30328_22_gram90_left_eq : splitChild? row30328Orientation.signs box30328_22_gram88_right 0 0 0 7 (162401289652454) false = box30328_22_gram90_left := by decide +kernel

def box30328_22_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram88_right 0 0 0 7 (162401289652454) true).map Grid.toRows)
def box30328_22_gram90_right : Option (Grid 12) := box30328_22_gram90_rightRows.map Grid.ofRows
theorem box30328_22_gram90_right_eq : splitChild? row30328Orientation.signs box30328_22_gram88_right 0 0 0 7 (162401289652454) true = box30328_22_gram90_right := by decide +kernel

def box30328_22_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram90_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_22_gram91_run0 : Option (Grid 12) := box30328_22_gram91_run0Rows.map Grid.ofRows
theorem box30328_22_gram91_run0_eq : (box30328_22_gram90_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_22_gram91_run0 := by decide +kernel

theorem box30328_22_gram91_run : box30328_22_gram90_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_22_gram91_run0 :=
  box30328_22_gram91_run0_eq

def box30328_22_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram91_run0 0 0 5 7 (-166255716338878) false).map Grid.toRows)
def box30328_22_gram91_left : Option (Grid 12) := box30328_22_gram91_leftRows.map Grid.ofRows
theorem box30328_22_gram91_left_eq : splitChild? row30328Orientation.signs box30328_22_gram91_run0 0 0 5 7 (-166255716338878) false = box30328_22_gram91_left := by decide +kernel

def box30328_22_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram91_run0 0 0 5 7 (-166255716338878) true).map Grid.toRows)
def box30328_22_gram91_right : Option (Grid 12) := box30328_22_gram91_rightRows.map Grid.ofRows
theorem box30328_22_gram91_right_eq : splitChild? row30328Orientation.signs box30328_22_gram91_run0 0 0 5 7 (-166255716338878) true = box30328_22_gram91_right := by decide +kernel

theorem box30328_22_gram152_run : box30328_22_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram0_right

def box30328_22_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram0_right 0 0 0 7 (116766183236669) false).map Grid.toRows)
def box30328_22_gram152_left : Option (Grid 12) := box30328_22_gram152_leftRows.map Grid.ofRows
theorem box30328_22_gram152_left_eq : splitChild? row30328Orientation.signs box30328_22_gram0_right 0 0 0 7 (116766183236669) false = box30328_22_gram152_left := by decide +kernel

def box30328_22_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram0_right 0 0 0 7 (116766183236669) true).map Grid.toRows)
def box30328_22_gram152_right : Option (Grid 12) := box30328_22_gram152_rightRows.map Grid.ofRows
theorem box30328_22_gram152_right_eq : splitChild? row30328Orientation.signs box30328_22_gram0_right 0 0 0 7 (116766183236669) true = box30328_22_gram152_right := by decide +kernel

theorem box30328_22_gram153_run : box30328_22_gram152_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram152_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram152_left

def box30328_22_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram152_left 0 0 5 7 (-124475036609516) false).map Grid.toRows)
def box30328_22_gram153_left : Option (Grid 12) := box30328_22_gram153_leftRows.map Grid.ofRows
theorem box30328_22_gram153_left_eq : splitChild? row30328Orientation.signs box30328_22_gram152_left 0 0 5 7 (-124475036609516) false = box30328_22_gram153_left := by decide +kernel

def box30328_22_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram152_left 0 0 5 7 (-124475036609516) true).map Grid.toRows)
def box30328_22_gram153_right : Option (Grid 12) := box30328_22_gram153_rightRows.map Grid.ofRows
theorem box30328_22_gram153_right_eq : splitChild? row30328Orientation.signs box30328_22_gram152_left 0 0 5 7 (-124475036609516) true = box30328_22_gram153_right := by decide +kernel

theorem box30328_22_gram154_run : box30328_22_gram153_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram153_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram153_left

def box30328_22_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram153_left 0 0 0 5 (162401289652454) false).map Grid.toRows)
def box30328_22_gram154_left : Option (Grid 12) := box30328_22_gram154_leftRows.map Grid.ofRows
theorem box30328_22_gram154_left_eq : splitChild? row30328Orientation.signs box30328_22_gram153_left 0 0 0 5 (162401289652454) false = box30328_22_gram154_left := by decide +kernel

def box30328_22_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram153_left 0 0 0 5 (162401289652454) true).map Grid.toRows)
def box30328_22_gram154_right : Option (Grid 12) := box30328_22_gram154_rightRows.map Grid.ofRows
theorem box30328_22_gram154_right_eq : splitChild? row30328Orientation.signs box30328_22_gram153_left 0 0 0 5 (162401289652454) true = box30328_22_gram154_right := by decide +kernel

theorem box30328_22_gram155_run : box30328_22_gram154_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram154_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram154_left

def box30328_22_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram154_left 0 0 0 7 (71131076820883) false).map Grid.toRows)
def box30328_22_gram155_left : Option (Grid 12) := box30328_22_gram155_leftRows.map Grid.ofRows
theorem box30328_22_gram155_left_eq : splitChild? row30328Orientation.signs box30328_22_gram154_left 0 0 0 7 (71131076820883) false = box30328_22_gram155_left := by decide +kernel

def box30328_22_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram154_left 0 0 0 7 (71131076820883) true).map Grid.toRows)
def box30328_22_gram155_right : Option (Grid 12) := box30328_22_gram155_rightRows.map Grid.ofRows
theorem box30328_22_gram155_right_eq : splitChild? row30328Orientation.signs box30328_22_gram154_left 0 0 0 7 (71131076820883) true = box30328_22_gram155_right := by decide +kernel

theorem box30328_22_gram179_run : box30328_22_gram155_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram155_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram155_right

def box30328_22_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram155_right 0 0 5 7 (-166255716338878) false).map Grid.toRows)
def box30328_22_gram179_left : Option (Grid 12) := box30328_22_gram179_leftRows.map Grid.ofRows
theorem box30328_22_gram179_left_eq : splitChild? row30328Orientation.signs box30328_22_gram155_right 0 0 5 7 (-166255716338878) false = box30328_22_gram179_left := by decide +kernel

def box30328_22_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram155_right 0 0 5 7 (-166255716338878) true).map Grid.toRows)
def box30328_22_gram179_right : Option (Grid 12) := box30328_22_gram179_rightRows.map Grid.ofRows
theorem box30328_22_gram179_right_eq : splitChild? row30328Orientation.signs box30328_22_gram155_right 0 0 5 7 (-166255716338878) true = box30328_22_gram179_right := by decide +kernel

def box30328_22_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram179_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_22_gram180_run0 : Option (Grid 12) := box30328_22_gram180_run0Rows.map Grid.ofRows
theorem box30328_22_gram180_run0_eq : (box30328_22_gram179_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_22_gram180_run0 := by decide +kernel

theorem box30328_22_gram180_run : box30328_22_gram179_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_22_gram180_run0 :=
  box30328_22_gram180_run0_eq

def box30328_22_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram180_run0 0 0 0 7 (93948630028776) false).map Grid.toRows)
def box30328_22_gram180_left : Option (Grid 12) := box30328_22_gram180_leftRows.map Grid.ofRows
theorem box30328_22_gram180_left_eq : splitChild? row30328Orientation.signs box30328_22_gram180_run0 0 0 0 7 (93948630028776) false = box30328_22_gram180_left := by decide +kernel

def box30328_22_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram180_run0 0 0 0 7 (93948630028776) true).map Grid.toRows)
def box30328_22_gram180_right : Option (Grid 12) := box30328_22_gram180_rightRows.map Grid.ofRows
theorem box30328_22_gram180_right_eq : splitChild? row30328Orientation.signs box30328_22_gram180_run0 0 0 0 7 (93948630028776) true = box30328_22_gram180_right := by decide +kernel

theorem box30328_22_gram181_run : box30328_22_gram180_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram180_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram180_left

def box30328_22_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram180_left 0 0 0 5 (139583736444561) false).map Grid.toRows)
def box30328_22_gram181_left : Option (Grid 12) := box30328_22_gram181_leftRows.map Grid.ofRows
theorem box30328_22_gram181_left_eq : splitChild? row30328Orientation.signs box30328_22_gram180_left 0 0 0 5 (139583736444561) false = box30328_22_gram181_left := by decide +kernel

def box30328_22_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram180_left 0 0 0 5 (139583736444561) true).map Grid.toRows)
def box30328_22_gram181_right : Option (Grid 12) := box30328_22_gram181_rightRows.map Grid.ofRows
theorem box30328_22_gram181_right_eq : splitChild? row30328Orientation.signs box30328_22_gram180_left 0 0 0 5 (139583736444561) true = box30328_22_gram181_right := by decide +kernel

def box30328_22_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram180_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_22_gram212_run0 : Option (Grid 12) := box30328_22_gram212_run0Rows.map Grid.ofRows
theorem box30328_22_gram212_run0_eq : (box30328_22_gram180_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_22_gram212_run0 := by decide +kernel

theorem box30328_22_gram212_run : box30328_22_gram180_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_22_gram212_run0 :=
  box30328_22_gram212_run0_eq

def box30328_22_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram212_run0 0 0 0 5 (139583736444561) false).map Grid.toRows)
def box30328_22_gram212_left : Option (Grid 12) := box30328_22_gram212_leftRows.map Grid.ofRows
theorem box30328_22_gram212_left_eq : splitChild? row30328Orientation.signs box30328_22_gram212_run0 0 0 0 5 (139583736444561) false = box30328_22_gram212_left := by decide +kernel

def box30328_22_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram212_run0 0 0 0 5 (139583736444561) true).map Grid.toRows)
def box30328_22_gram212_right : Option (Grid 12) := box30328_22_gram212_rightRows.map Grid.ofRows
theorem box30328_22_gram212_right_eq : splitChild? row30328Orientation.signs box30328_22_gram212_run0 0 0 0 5 (139583736444561) true = box30328_22_gram212_right := by decide +kernel

def box30328_22_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram179_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
def box30328_22_gram255_run0 : Option (Grid 12) := box30328_22_gram255_run0Rows.map Grid.ofRows
theorem box30328_22_gram255_run0_eq : (box30328_22_gram179_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_22_gram255_run0 := by decide +kernel

theorem box30328_22_gram255_run : box30328_22_gram179_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_22_gram255_run0 :=
  box30328_22_gram255_run0_eq

def box30328_22_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram255_run0 0 0 0 7 (93948630028776) false).map Grid.toRows)
def box30328_22_gram255_left : Option (Grid 12) := box30328_22_gram255_leftRows.map Grid.ofRows
theorem box30328_22_gram255_left_eq : splitChild? row30328Orientation.signs box30328_22_gram255_run0 0 0 0 7 (93948630028776) false = box30328_22_gram255_left := by decide +kernel

def box30328_22_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram255_run0 0 0 0 7 (93948630028776) true).map Grid.toRows)
def box30328_22_gram255_right : Option (Grid 12) := box30328_22_gram255_rightRows.map Grid.ofRows
theorem box30328_22_gram255_right_eq : splitChild? row30328Orientation.signs box30328_22_gram255_run0 0 0 0 7 (93948630028776) true = box30328_22_gram255_right := by decide +kernel

def box30328_22_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram255_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_22_gram265_run0 : Option (Grid 12) := box30328_22_gram265_run0Rows.map Grid.ofRows
theorem box30328_22_gram265_run0_eq : (box30328_22_gram255_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_22_gram265_run0 := by decide +kernel

theorem box30328_22_gram265_run : box30328_22_gram255_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_22_gram265_run0 :=
  box30328_22_gram265_run0_eq

def box30328_22_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram265_run0 0 0 0 5 (139583736444561) false).map Grid.toRows)
def box30328_22_gram265_left : Option (Grid 12) := box30328_22_gram265_leftRows.map Grid.ofRows
theorem box30328_22_gram265_left_eq : splitChild? row30328Orientation.signs box30328_22_gram265_run0 0 0 0 5 (139583736444561) false = box30328_22_gram265_left := by decide +kernel

def box30328_22_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram265_run0 0 0 0 5 (139583736444561) true).map Grid.toRows)
def box30328_22_gram265_right : Option (Grid 12) := box30328_22_gram265_rightRows.map Grid.ofRows
theorem box30328_22_gram265_right_eq : splitChild? row30328Orientation.signs box30328_22_gram265_run0 0 0 0 5 (139583736444561) true = box30328_22_gram265_right := by decide +kernel

theorem box30328_22_gram290_run : box30328_22_gram154_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram154_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram154_right

def box30328_22_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram154_right 0 0 0 7 (71131076820883) false).map Grid.toRows)
def box30328_22_gram290_left : Option (Grid 12) := box30328_22_gram290_leftRows.map Grid.ofRows
theorem box30328_22_gram290_left_eq : splitChild? row30328Orientation.signs box30328_22_gram154_right 0 0 0 7 (71131076820883) false = box30328_22_gram290_left := by decide +kernel

def box30328_22_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram154_right 0 0 0 7 (71131076820883) true).map Grid.toRows)
def box30328_22_gram290_right : Option (Grid 12) := box30328_22_gram290_rightRows.map Grid.ofRows
theorem box30328_22_gram290_right_eq : splitChild? row30328Orientation.signs box30328_22_gram154_right 0 0 0 7 (71131076820883) true = box30328_22_gram290_right := by decide +kernel

theorem box30328_22_gram291_run : box30328_22_gram290_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram290_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram290_left

def box30328_22_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram290_left 0 0 5 7 (-166255716338878) false).map Grid.toRows)
def box30328_22_gram291_left : Option (Grid 12) := box30328_22_gram291_leftRows.map Grid.ofRows
theorem box30328_22_gram291_left_eq : splitChild? row30328Orientation.signs box30328_22_gram290_left 0 0 5 7 (-166255716338878) false = box30328_22_gram291_left := by decide +kernel

def box30328_22_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram290_left 0 0 5 7 (-166255716338878) true).map Grid.toRows)
def box30328_22_gram291_right : Option (Grid 12) := box30328_22_gram291_rightRows.map Grid.ofRows
theorem box30328_22_gram291_right_eq : splitChild? row30328Orientation.signs box30328_22_gram290_left 0 0 5 7 (-166255716338878) true = box30328_22_gram291_right := by decide +kernel

def box30328_22_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram291_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_22_gram292_run0 : Option (Grid 12) := box30328_22_gram292_run0Rows.map Grid.ofRows
theorem box30328_22_gram292_run0_eq : (box30328_22_gram291_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_22_gram292_run0 := by decide +kernel

theorem box30328_22_gram292_run : box30328_22_gram291_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_22_gram292_run0 :=
  box30328_22_gram292_run0_eq

def box30328_22_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram292_run0 0 0 0 5 (185218842860347) false).map Grid.toRows)
def box30328_22_gram292_left : Option (Grid 12) := box30328_22_gram292_leftRows.map Grid.ofRows
theorem box30328_22_gram292_left_eq : splitChild? row30328Orientation.signs box30328_22_gram292_run0 0 0 0 5 (185218842860347) false = box30328_22_gram292_left := by decide +kernel

def box30328_22_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram292_run0 0 0 0 5 (185218842860347) true).map Grid.toRows)
def box30328_22_gram292_right : Option (Grid 12) := box30328_22_gram292_rightRows.map Grid.ofRows
theorem box30328_22_gram292_right_eq : splitChild? row30328Orientation.signs box30328_22_gram292_run0 0 0 0 5 (185218842860347) true = box30328_22_gram292_right := by decide +kernel

def box30328_22_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram292_left.bind (run row30328Orientation.signs 5 0x6120a0b5b052a0512150))).map Grid.toRows)
def box30328_22_gram293_run0 : Option (Grid 12) := box30328_22_gram293_run0Rows.map Grid.ofRows
theorem box30328_22_gram293_run0_eq : (box30328_22_gram292_left.bind (run row30328Orientation.signs 5 0x6120a0b5b052a0512150)) = box30328_22_gram293_run0 := by decide +kernel

theorem box30328_22_gram293_run : box30328_22_gram292_left.bind (run row30328Orientation.signs 5 0x6120a0b5b052a0512150) = box30328_22_gram293_run0 :=
  box30328_22_gram293_run0_eq

def box30328_22_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram293_run0 0 0 0 7 (48313523612990) false).map Grid.toRows)
def box30328_22_gram293_left : Option (Grid 12) := box30328_22_gram293_leftRows.map Grid.ofRows
theorem box30328_22_gram293_left_eq : splitChild? row30328Orientation.signs box30328_22_gram293_run0 0 0 0 7 (48313523612990) false = box30328_22_gram293_left := by decide +kernel

def box30328_22_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram293_run0 0 0 0 7 (48313523612990) true).map Grid.toRows)
def box30328_22_gram293_right : Option (Grid 12) := box30328_22_gram293_rightRows.map Grid.ofRows
theorem box30328_22_gram293_right_eq : splitChild? row30328Orientation.signs box30328_22_gram293_run0 0 0 0 7 (48313523612990) true = box30328_22_gram293_right := by decide +kernel

theorem box30328_22_gram321_run : box30328_22_gram291_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram291_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram291_right

def box30328_22_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram291_right 0 0 0 5 (185218842860347) false).map Grid.toRows)
def box30328_22_gram321_left : Option (Grid 12) := box30328_22_gram321_leftRows.map Grid.ofRows
theorem box30328_22_gram321_left_eq : splitChild? row30328Orientation.signs box30328_22_gram291_right 0 0 0 5 (185218842860347) false = box30328_22_gram321_left := by decide +kernel

def box30328_22_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram291_right 0 0 0 5 (185218842860347) true).map Grid.toRows)
def box30328_22_gram321_right : Option (Grid 12) := box30328_22_gram321_rightRows.map Grid.ofRows
theorem box30328_22_gram321_right_eq : splitChild? row30328Orientation.signs box30328_22_gram291_right 0 0 0 5 (185218842860347) true = box30328_22_gram321_right := by decide +kernel

def box30328_22_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram321_right.bind (run row30328Orientation.signs 3 0x6120a1522150))).map Grid.toRows)
def box30328_22_gram331_run0 : Option (Grid 12) := box30328_22_gram331_run0Rows.map Grid.ofRows
theorem box30328_22_gram331_run0_eq : (box30328_22_gram321_right.bind (run row30328Orientation.signs 3 0x6120a1522150)) = box30328_22_gram331_run0 := by decide +kernel

theorem box30328_22_gram331_run : box30328_22_gram321_right.bind (run row30328Orientation.signs 3 0x6120a1522150) = box30328_22_gram331_run0 :=
  box30328_22_gram331_run0_eq

def box30328_22_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram331_run0 0 0 0 7 (48313523612990) false).map Grid.toRows)
def box30328_22_gram331_left : Option (Grid 12) := box30328_22_gram331_leftRows.map Grid.ofRows
theorem box30328_22_gram331_left_eq : splitChild? row30328Orientation.signs box30328_22_gram331_run0 0 0 0 7 (48313523612990) false = box30328_22_gram331_left := by decide +kernel

def box30328_22_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram331_run0 0 0 0 7 (48313523612990) true).map Grid.toRows)
def box30328_22_gram331_right : Option (Grid 12) := box30328_22_gram331_rightRows.map Grid.ofRows
theorem box30328_22_gram331_right_eq : splitChild? row30328Orientation.signs box30328_22_gram331_run0 0 0 0 7 (48313523612990) true = box30328_22_gram331_right := by decide +kernel

theorem box30328_22_gram339_run : box30328_22_gram331_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram331_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram331_right

def box30328_22_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram331_right 0 0 5 7 (-145365376474197) false).map Grid.toRows)
def box30328_22_gram339_left : Option (Grid 12) := box30328_22_gram339_leftRows.map Grid.ofRows
theorem box30328_22_gram339_left_eq : splitChild? row30328Orientation.signs box30328_22_gram331_right 0 0 5 7 (-145365376474197) false = box30328_22_gram339_left := by decide +kernel

def box30328_22_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram331_right 0 0 5 7 (-145365376474197) true).map Grid.toRows)
def box30328_22_gram339_right : Option (Grid 12) := box30328_22_gram339_rightRows.map Grid.ofRows
theorem box30328_22_gram339_right_eq : splitChild? row30328Orientation.signs box30328_22_gram331_right 0 0 5 7 (-145365376474197) true = box30328_22_gram339_right := by decide +kernel

def box30328_22_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram290_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_22_gram354_run0 : Option (Grid 12) := box30328_22_gram354_run0Rows.map Grid.ofRows
theorem box30328_22_gram354_run0_eq : (box30328_22_gram290_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_22_gram354_run0 := by decide +kernel

theorem box30328_22_gram354_run : box30328_22_gram290_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_22_gram354_run0 :=
  box30328_22_gram354_run0_eq

def box30328_22_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram354_run0 0 0 5 7 (-166255716338878) false).map Grid.toRows)
def box30328_22_gram354_left : Option (Grid 12) := box30328_22_gram354_leftRows.map Grid.ofRows
theorem box30328_22_gram354_left_eq : splitChild? row30328Orientation.signs box30328_22_gram354_run0 0 0 5 7 (-166255716338878) false = box30328_22_gram354_left := by decide +kernel

def box30328_22_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram354_run0 0 0 5 7 (-166255716338878) true).map Grid.toRows)
def box30328_22_gram354_right : Option (Grid 12) := box30328_22_gram354_rightRows.map Grid.ofRows
theorem box30328_22_gram354_right_eq : splitChild? row30328Orientation.signs box30328_22_gram354_run0 0 0 5 7 (-166255716338878) true = box30328_22_gram354_right := by decide +kernel

theorem box30328_22_gram368_run : box30328_22_gram354_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram354_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram354_right

def box30328_22_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram354_right 0 0 0 5 (185218842860347) false).map Grid.toRows)
def box30328_22_gram368_left : Option (Grid 12) := box30328_22_gram368_leftRows.map Grid.ofRows
theorem box30328_22_gram368_left_eq : splitChild? row30328Orientation.signs box30328_22_gram354_right 0 0 0 5 (185218842860347) false = box30328_22_gram368_left := by decide +kernel

def box30328_22_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram354_right 0 0 0 5 (185218842860347) true).map Grid.toRows)
def box30328_22_gram368_right : Option (Grid 12) := box30328_22_gram368_rightRows.map Grid.ofRows
theorem box30328_22_gram368_right_eq : splitChild? row30328Orientation.signs box30328_22_gram354_right 0 0 0 5 (185218842860347) true = box30328_22_gram368_right := by decide +kernel

theorem box30328_22_gram369_run : box30328_22_gram368_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram368_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram368_left

def box30328_22_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram368_left 0 0 0 7 (93948630028776) false).map Grid.toRows)
def box30328_22_gram369_left : Option (Grid 12) := box30328_22_gram369_leftRows.map Grid.ofRows
theorem box30328_22_gram369_left_eq : splitChild? row30328Orientation.signs box30328_22_gram368_left 0 0 0 7 (93948630028776) false = box30328_22_gram369_left := by decide +kernel

def box30328_22_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram368_left 0 0 0 7 (93948630028776) true).map Grid.toRows)
def box30328_22_gram369_right : Option (Grid 12) := box30328_22_gram369_rightRows.map Grid.ofRows
theorem box30328_22_gram369_right_eq : splitChild? row30328Orientation.signs box30328_22_gram368_left 0 0 0 7 (93948630028776) true = box30328_22_gram369_right := by decide +kernel

theorem box30328_22_gram404_run : box30328_22_gram368_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram368_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram368_right

def box30328_22_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram368_right 0 0 0 7 (93948630028776) false).map Grid.toRows)
def box30328_22_gram404_left : Option (Grid 12) := box30328_22_gram404_leftRows.map Grid.ofRows
theorem box30328_22_gram404_left_eq : splitChild? row30328Orientation.signs box30328_22_gram368_right 0 0 0 7 (93948630028776) false = box30328_22_gram404_left := by decide +kernel

def box30328_22_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram368_right 0 0 0 7 (93948630028776) true).map Grid.toRows)
def box30328_22_gram404_right : Option (Grid 12) := box30328_22_gram404_rightRows.map Grid.ofRows
theorem box30328_22_gram404_right_eq : splitChild? row30328Orientation.signs box30328_22_gram368_right 0 0 0 7 (93948630028776) true = box30328_22_gram404_right := by decide +kernel

theorem box30328_22_gram405_run : box30328_22_gram404_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram404_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram404_left

def box30328_22_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram404_left 0 0 5 7 (-145365376474197) false).map Grid.toRows)
def box30328_22_gram405_left : Option (Grid 12) := box30328_22_gram405_leftRows.map Grid.ofRows
theorem box30328_22_gram405_left_eq : splitChild? row30328Orientation.signs box30328_22_gram404_left 0 0 5 7 (-145365376474197) false = box30328_22_gram405_left := by decide +kernel

def box30328_22_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram404_left 0 0 5 7 (-145365376474197) true).map Grid.toRows)
def box30328_22_gram405_right : Option (Grid 12) := box30328_22_gram405_rightRows.map Grid.ofRows
theorem box30328_22_gram405_right_eq : splitChild? row30328Orientation.signs box30328_22_gram404_left 0 0 5 7 (-145365376474197) true = box30328_22_gram405_right := by decide +kernel

def box30328_22_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram152_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_22_gram472_run0 : Option (Grid 12) := box30328_22_gram472_run0Rows.map Grid.ofRows
theorem box30328_22_gram472_run0_eq : (box30328_22_gram152_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_22_gram472_run0 := by decide +kernel

theorem box30328_22_gram472_run : box30328_22_gram152_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_22_gram472_run0 :=
  box30328_22_gram472_run0_eq

def box30328_22_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram472_run0 0 0 5 7 (-124475036609516) false).map Grid.toRows)
def box30328_22_gram472_left : Option (Grid 12) := box30328_22_gram472_leftRows.map Grid.ofRows
theorem box30328_22_gram472_left_eq : splitChild? row30328Orientation.signs box30328_22_gram472_run0 0 0 5 7 (-124475036609516) false = box30328_22_gram472_left := by decide +kernel

def box30328_22_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram472_run0 0 0 5 7 (-124475036609516) true).map Grid.toRows)
def box30328_22_gram472_right : Option (Grid 12) := box30328_22_gram472_rightRows.map Grid.ofRows
theorem box30328_22_gram472_right_eq : splitChild? row30328Orientation.signs box30328_22_gram472_run0 0 0 5 7 (-124475036609516) true = box30328_22_gram472_right := by decide +kernel

theorem box30328_22_gram473_run : box30328_22_gram472_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram472_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram472_left

def box30328_22_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram472_left 0 0 0 5 (162401289652454) false).map Grid.toRows)
def box30328_22_gram473_left : Option (Grid 12) := box30328_22_gram473_leftRows.map Grid.ofRows
theorem box30328_22_gram473_left_eq : splitChild? row30328Orientation.signs box30328_22_gram472_left 0 0 0 5 (162401289652454) false = box30328_22_gram473_left := by decide +kernel

def box30328_22_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram472_left 0 0 0 5 (162401289652454) true).map Grid.toRows)
def box30328_22_gram473_right : Option (Grid 12) := box30328_22_gram473_rightRows.map Grid.ofRows
theorem box30328_22_gram473_right_eq : splitChild? row30328Orientation.signs box30328_22_gram472_left 0 0 0 5 (162401289652454) true = box30328_22_gram473_right := by decide +kernel

theorem box30328_22_gram474_run : box30328_22_gram473_left.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram473_left :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram473_left

def box30328_22_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram473_left 0 0 0 7 (162401289652454) false).map Grid.toRows)
def box30328_22_gram474_left : Option (Grid 12) := box30328_22_gram474_leftRows.map Grid.ofRows
theorem box30328_22_gram474_left_eq : splitChild? row30328Orientation.signs box30328_22_gram473_left 0 0 0 7 (162401289652454) false = box30328_22_gram474_left := by decide +kernel

def box30328_22_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram473_left 0 0 0 7 (162401289652454) true).map Grid.toRows)
def box30328_22_gram474_right : Option (Grid 12) := box30328_22_gram474_rightRows.map Grid.ofRows
theorem box30328_22_gram474_right_eq : splitChild? row30328Orientation.signs box30328_22_gram473_left 0 0 0 7 (162401289652454) true = box30328_22_gram474_right := by decide +kernel

def box30328_22_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram474_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_22_gram475_run0 : Option (Grid 12) := box30328_22_gram475_run0Rows.map Grid.ofRows
theorem box30328_22_gram475_run0_eq : (box30328_22_gram474_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_22_gram475_run0 := by decide +kernel

theorem box30328_22_gram475_run : box30328_22_gram474_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_22_gram475_run0 :=
  box30328_22_gram475_run0_eq

def box30328_22_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram475_run0 0 0 5 7 (-166255716338878) false).map Grid.toRows)
def box30328_22_gram475_left : Option (Grid 12) := box30328_22_gram475_leftRows.map Grid.ofRows
theorem box30328_22_gram475_left_eq : splitChild? row30328Orientation.signs box30328_22_gram475_run0 0 0 5 7 (-166255716338878) false = box30328_22_gram475_left := by decide +kernel

def box30328_22_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram475_run0 0 0 5 7 (-166255716338878) true).map Grid.toRows)
def box30328_22_gram475_right : Option (Grid 12) := box30328_22_gram475_rightRows.map Grid.ofRows
theorem box30328_22_gram475_right_eq : splitChild? row30328Orientation.signs box30328_22_gram475_run0 0 0 5 7 (-166255716338878) true = box30328_22_gram475_right := by decide +kernel

def box30328_22_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram475_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_22_gram489_run0 : Option (Grid 12) := box30328_22_gram489_run0Rows.map Grid.ofRows
theorem box30328_22_gram489_run0_eq : (box30328_22_gram475_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_22_gram489_run0 := by decide +kernel

theorem box30328_22_gram489_run : box30328_22_gram475_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_22_gram489_run0 :=
  box30328_22_gram489_run0_eq

def box30328_22_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram489_run0 0 0 0 5 (139583736444561) false).map Grid.toRows)
def box30328_22_gram489_left : Option (Grid 12) := box30328_22_gram489_leftRows.map Grid.ofRows
theorem box30328_22_gram489_left_eq : splitChild? row30328Orientation.signs box30328_22_gram489_run0 0 0 0 5 (139583736444561) false = box30328_22_gram489_left := by decide +kernel

def box30328_22_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram489_run0 0 0 0 5 (139583736444561) true).map Grid.toRows)
def box30328_22_gram489_right : Option (Grid 12) := box30328_22_gram489_rightRows.map Grid.ofRows
theorem box30328_22_gram489_right_eq : splitChild? row30328Orientation.signs box30328_22_gram489_run0 0 0 0 5 (139583736444561) true = box30328_22_gram489_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
