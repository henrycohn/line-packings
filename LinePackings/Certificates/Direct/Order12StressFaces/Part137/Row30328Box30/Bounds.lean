module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_30_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (209329421742506, 209514139695972)))).map Grid.toRows)
def box30328_30_start : Option (Grid 12) := box30328_30_startRows.map Grid.ofRows
theorem box30328_30_start_eq : (some (angleStart row30328Pattern row30328Cuts (209329421742506, 209514139695972))) = box30328_30_start := by decide +kernel

def box30328_30_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_start.bind (run row30328Orientation.signs 3 0x65a263a254b1))).map Grid.toRows)
def box30328_30_gram0_run0 : Option (Grid 12) := box30328_30_gram0_run0Rows.map Grid.ofRows
theorem box30328_30_gram0_run0_eq : (box30328_30_start.bind (run row30328Orientation.signs 3 0x65a263a254b1)) = box30328_30_gram0_run0 := by decide +kernel

theorem box30328_30_gram0_run : box30328_30_start.bind (run row30328Orientation.signs 3 0x65a263a254b1) = box30328_30_gram0_run0 :=
  box30328_30_gram0_run0_eq

def box30328_30_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram0_run0 0 0 0 5 (119695255824787) false).map Grid.toRows)
def box30328_30_gram0_left : Option (Grid 12) := box30328_30_gram0_leftRows.map Grid.ofRows
theorem box30328_30_gram0_left_eq : splitChild? row30328Orientation.signs box30328_30_gram0_run0 0 0 0 5 (119695255824787) false = box30328_30_gram0_left := by decide +kernel

def box30328_30_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram0_run0 0 0 0 5 (119695255824787) true).map Grid.toRows)
def box30328_30_gram0_right : Option (Grid 12) := box30328_30_gram0_rightRows.map Grid.ofRows
theorem box30328_30_gram0_right_eq : splitChild? row30328Orientation.signs box30328_30_gram0_run0 0 0 0 5 (119695255824787) true = box30328_30_gram0_right := by decide +kernel

theorem box30328_30_gram1_run : box30328_30_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram0_left

def box30328_30_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram0_left 0 0 0 7 (119695255824787) false).map Grid.toRows)
def box30328_30_gram1_left : Option (Grid 12) := box30328_30_gram1_leftRows.map Grid.ofRows
theorem box30328_30_gram1_left_eq : splitChild? row30328Orientation.signs box30328_30_gram0_left 0 0 0 7 (119695255824787) false = box30328_30_gram1_left := by decide +kernel

def box30328_30_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram0_left 0 0 0 7 (119695255824787) true).map Grid.toRows)
def box30328_30_gram1_right : Option (Grid 12) := box30328_30_gram1_rightRows.map Grid.ofRows
theorem box30328_30_gram1_right_eq : splitChild? row30328Orientation.signs box30328_30_gram0_left 0 0 0 7 (119695255824787) true = box30328_30_gram1_right := by decide +kernel

theorem box30328_30_gram2_run : box30328_30_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram1_left

def box30328_30_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram1_left 0 0 5 7 (-130187367424638) false).map Grid.toRows)
def box30328_30_gram2_left : Option (Grid 12) := box30328_30_gram2_leftRows.map Grid.ofRows
theorem box30328_30_gram2_left_eq : splitChild? row30328Orientation.signs box30328_30_gram1_left 0 0 5 7 (-130187367424638) false = box30328_30_gram2_left := by decide +kernel

def box30328_30_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram1_left 0 0 5 7 (-130187367424638) true).map Grid.toRows)
def box30328_30_gram2_right : Option (Grid 12) := box30328_30_gram2_rightRows.map Grid.ofRows
theorem box30328_30_gram2_right_eq : splitChild? row30328Orientation.signs box30328_30_gram1_left 0 0 5 7 (-130187367424638) true = box30328_30_gram2_right := by decide +kernel

theorem box30328_30_gram3_run : box30328_30_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram2_left

def box30328_30_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram2_left 0 0 0 5 (74785813889194) false).map Grid.toRows)
def box30328_30_gram3_left : Option (Grid 12) := box30328_30_gram3_leftRows.map Grid.ofRows
theorem box30328_30_gram3_left_eq : splitChild? row30328Orientation.signs box30328_30_gram2_left 0 0 0 5 (74785813889194) false = box30328_30_gram3_left := by decide +kernel

def box30328_30_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram2_left 0 0 0 5 (74785813889194) true).map Grid.toRows)
def box30328_30_gram3_right : Option (Grid 12) := box30328_30_gram3_rightRows.map Grid.ofRows
theorem box30328_30_gram3_right_eq : splitChild? row30328Orientation.signs box30328_30_gram2_left 0 0 0 5 (74785813889194) true = box30328_30_gram3_right := by decide +kernel

theorem box30328_30_gram5_run : box30328_30_gram3_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram3_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram3_right

def box30328_30_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram3_right 0 0 0 7 (74785813889194) false).map Grid.toRows)
def box30328_30_gram5_left : Option (Grid 12) := box30328_30_gram5_leftRows.map Grid.ofRows
theorem box30328_30_gram5_left_eq : splitChild? row30328Orientation.signs box30328_30_gram3_right 0 0 0 7 (74785813889194) false = box30328_30_gram5_left := by decide +kernel

def box30328_30_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram3_right 0 0 0 7 (74785813889194) true).map Grid.toRows)
def box30328_30_gram5_right : Option (Grid 12) := box30328_30_gram5_rightRows.map Grid.ofRows
theorem box30328_30_gram5_right_eq : splitChild? row30328Orientation.signs box30328_30_gram3_right 0 0 0 7 (74785813889194) true = box30328_30_gram5_right := by decide +kernel

def box30328_30_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram5_right.bind (run row30328Orientation.signs 11 0xa67272a6a67272a6a67272a6a67272a6a67272a67230))).map Grid.toRows)
def box30328_30_gram25_run0 : Option (Grid 12) := box30328_30_gram25_run0Rows.map Grid.ofRows
theorem box30328_30_gram25_run0_eq : (box30328_30_gram5_right.bind (run row30328Orientation.signs 11 0xa67272a6a67272a6a67272a6a67272a6a67272a67230)) = box30328_30_gram25_run0 := by decide +kernel

theorem box30328_30_gram25_run : box30328_30_gram5_right.bind (run row30328Orientation.signs 11 0xa67272a6a67272a6a67272a6a67272a6a67272a67230) = box30328_30_gram25_run0 :=
  box30328_30_gram25_run0_eq

def box30328_30_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram25_run0 0 0 5 7 (-169850753560305) false).map Grid.toRows)
def box30328_30_gram25_left : Option (Grid 12) := box30328_30_gram25_leftRows.map Grid.ofRows
theorem box30328_30_gram25_left_eq : splitChild? row30328Orientation.signs box30328_30_gram25_run0 0 0 5 7 (-169850753560305) false = box30328_30_gram25_left := by decide +kernel

def box30328_30_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram25_run0 0 0 5 7 (-169850753560305) true).map Grid.toRows)
def box30328_30_gram25_right : Option (Grid 12) := box30328_30_gram25_rightRows.map Grid.ofRows
theorem box30328_30_gram25_right_eq : splitChild? row30328Orientation.signs box30328_30_gram25_run0 0 0 5 7 (-169850753560305) true = box30328_30_gram25_right := by decide +kernel

theorem box30328_30_gram26_run : box30328_30_gram25_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram25_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram25_left

def box30328_30_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram25_left 0 0 0 5 (97240534856990) false).map Grid.toRows)
def box30328_30_gram26_left : Option (Grid 12) := box30328_30_gram26_leftRows.map Grid.ofRows
theorem box30328_30_gram26_left_eq : splitChild? row30328Orientation.signs box30328_30_gram25_left 0 0 0 5 (97240534856990) false = box30328_30_gram26_left := by decide +kernel

def box30328_30_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram25_left 0 0 0 5 (97240534856990) true).map Grid.toRows)
def box30328_30_gram26_right : Option (Grid 12) := box30328_30_gram26_rightRows.map Grid.ofRows
theorem box30328_30_gram26_right_eq : splitChild? row30328Orientation.signs box30328_30_gram25_left 0 0 0 5 (97240534856990) true = box30328_30_gram26_right := by decide +kernel

def box30328_30_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram26_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_30_gram27_run0 : Option (Grid 12) := box30328_30_gram27_run0Rows.map Grid.ofRows
theorem box30328_30_gram27_run0_eq : (box30328_30_gram26_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_30_gram27_run0 := by decide +kernel

theorem box30328_30_gram27_run : box30328_30_gram26_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_30_gram27_run0 :=
  box30328_30_gram27_run0_eq

def box30328_30_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram27_run0 0 0 0 7 (97240534856990) false).map Grid.toRows)
def box30328_30_gram27_left : Option (Grid 12) := box30328_30_gram27_leftRows.map Grid.ofRows
theorem box30328_30_gram27_left_eq : splitChild? row30328Orientation.signs box30328_30_gram27_run0 0 0 0 7 (97240534856990) false = box30328_30_gram27_left := by decide +kernel

def box30328_30_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram27_run0 0 0 0 7 (97240534856990) true).map Grid.toRows)
def box30328_30_gram27_right : Option (Grid 12) := box30328_30_gram27_rightRows.map Grid.ofRows
theorem box30328_30_gram27_right_eq : splitChild? row30328Orientation.signs box30328_30_gram27_run0 0 0 0 7 (97240534856990) true = box30328_30_gram27_right := by decide +kernel

def box30328_30_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram27_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_30_gram43_run0 : Option (Grid 12) := box30328_30_gram43_run0Rows.map Grid.ofRows
theorem box30328_30_gram43_run0_eq : (box30328_30_gram27_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_30_gram43_run0 := by decide +kernel

theorem box30328_30_gram43_run : box30328_30_gram27_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_30_gram43_run0 :=
  box30328_30_gram43_run0_eq

def box30328_30_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram43_run0 0 0 5 7 (-189682446628139) false).map Grid.toRows)
def box30328_30_gram43_left : Option (Grid 12) := box30328_30_gram43_leftRows.map Grid.ofRows
theorem box30328_30_gram43_left_eq : splitChild? row30328Orientation.signs box30328_30_gram43_run0 0 0 5 7 (-189682446628139) false = box30328_30_gram43_left := by decide +kernel

def box30328_30_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram43_run0 0 0 5 7 (-189682446628139) true).map Grid.toRows)
def box30328_30_gram43_right : Option (Grid 12) := box30328_30_gram43_rightRows.map Grid.ofRows
theorem box30328_30_gram43_right_eq : splitChild? row30328Orientation.signs box30328_30_gram43_run0 0 0 5 7 (-189682446628139) true = box30328_30_gram43_right := by decide +kernel

def box30328_30_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram26_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
def box30328_30_gram64_run0 : Option (Grid 12) := box30328_30_gram64_run0Rows.map Grid.ofRows
theorem box30328_30_gram64_run0_eq : (box30328_30_gram26_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_30_gram64_run0 := by decide +kernel

theorem box30328_30_gram64_run : box30328_30_gram26_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_30_gram64_run0 :=
  box30328_30_gram64_run0_eq

def box30328_30_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram64_run0 0 0 0 7 (97240534856990) false).map Grid.toRows)
def box30328_30_gram64_left : Option (Grid 12) := box30328_30_gram64_leftRows.map Grid.ofRows
theorem box30328_30_gram64_left_eq : splitChild? row30328Orientation.signs box30328_30_gram64_run0 0 0 0 7 (97240534856990) false = box30328_30_gram64_left := by decide +kernel

def box30328_30_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram64_run0 0 0 0 7 (97240534856990) true).map Grid.toRows)
def box30328_30_gram64_right : Option (Grid 12) := box30328_30_gram64_rightRows.map Grid.ofRows
theorem box30328_30_gram64_right_eq : splitChild? row30328Orientation.signs box30328_30_gram64_run0 0 0 0 7 (97240534856990) true = box30328_30_gram64_right := by decide +kernel

theorem box30328_30_gram65_run : box30328_30_gram64_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram64_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram64_left

def box30328_30_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram64_left 0 0 5 7 (-189682446628139) false).map Grid.toRows)
def box30328_30_gram65_left : Option (Grid 12) := box30328_30_gram65_leftRows.map Grid.ofRows
theorem box30328_30_gram65_left_eq : splitChild? row30328Orientation.signs box30328_30_gram64_left 0 0 5 7 (-189682446628139) false = box30328_30_gram65_left := by decide +kernel

def box30328_30_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram64_left 0 0 5 7 (-189682446628139) true).map Grid.toRows)
def box30328_30_gram65_right : Option (Grid 12) := box30328_30_gram65_rightRows.map Grid.ofRows
theorem box30328_30_gram65_right_eq : splitChild? row30328Orientation.signs box30328_30_gram64_left 0 0 5 7 (-189682446628139) true = box30328_30_gram65_right := by decide +kernel

def box30328_30_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram65_left.bind (run row30328Orientation.signs 6 0x71a572b5a1b5b2a5ba753270))).map Grid.toRows)
def box30328_30_gram66_run0 : Option (Grid 12) := box30328_30_gram66_run0Rows.map Grid.ofRows
theorem box30328_30_gram66_run0_eq : (box30328_30_gram65_left.bind (run row30328Orientation.signs 6 0x71a572b5a1b5b2a5ba753270)) = box30328_30_gram66_run0 := by decide +kernel

theorem box30328_30_gram66_run : box30328_30_gram65_left.bind (run row30328Orientation.signs 6 0x71a572b5a1b5b2a5ba753270) = box30328_30_gram66_run0 :=
  box30328_30_gram66_run0_eq

def box30328_30_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram66_run0 0 0 0 5 (108467895340888) false).map Grid.toRows)
def box30328_30_gram66_left : Option (Grid 12) := box30328_30_gram66_leftRows.map Grid.ofRows
theorem box30328_30_gram66_left_eq : splitChild? row30328Orientation.signs box30328_30_gram66_run0 0 0 0 5 (108467895340888) false = box30328_30_gram66_left := by decide +kernel

def box30328_30_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram66_run0 0 0 0 5 (108467895340888) true).map Grid.toRows)
def box30328_30_gram66_right : Option (Grid 12) := box30328_30_gram66_rightRows.map Grid.ofRows
theorem box30328_30_gram66_right_eq : splitChild? row30328Orientation.signs box30328_30_gram66_run0 0 0 0 5 (108467895340888) true = box30328_30_gram66_right := by decide +kernel

def box30328_30_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram64_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_30_gram100_run0 : Option (Grid 12) := box30328_30_gram100_run0Rows.map Grid.ofRows
theorem box30328_30_gram100_run0_eq : (box30328_30_gram64_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_30_gram100_run0 := by decide +kernel

theorem box30328_30_gram100_run : box30328_30_gram64_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_30_gram100_run0 :=
  box30328_30_gram100_run0_eq

def box30328_30_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram100_run0 0 0 5 7 (-189682446628139) false).map Grid.toRows)
def box30328_30_gram100_left : Option (Grid 12) := box30328_30_gram100_leftRows.map Grid.ofRows
theorem box30328_30_gram100_left_eq : splitChild? row30328Orientation.signs box30328_30_gram100_run0 0 0 5 7 (-189682446628139) false = box30328_30_gram100_left := by decide +kernel

def box30328_30_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram100_run0 0 0 5 7 (-189682446628139) true).map Grid.toRows)
def box30328_30_gram100_right : Option (Grid 12) := box30328_30_gram100_rightRows.map Grid.ofRows
theorem box30328_30_gram100_right_eq : splitChild? row30328Orientation.signs box30328_30_gram100_run0 0 0 5 7 (-189682446628139) true = box30328_30_gram100_right := by decide +kernel

def box30328_30_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram100_left.bind (run row30328Orientation.signs 6 0x6372327072b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_30_gram101_run0 : Option (Grid 12) := box30328_30_gram101_run0Rows.map Grid.ofRows
theorem box30328_30_gram101_run0_eq : (box30328_30_gram100_left.bind (run row30328Orientation.signs 6 0x6372327072b5a1b5b2a5ba75)) = box30328_30_gram101_run0 := by decide +kernel

theorem box30328_30_gram101_run : box30328_30_gram100_left.bind (run row30328Orientation.signs 6 0x6372327072b5a1b5b2a5ba75) = box30328_30_gram101_run0 :=
  box30328_30_gram101_run0_eq

def box30328_30_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram101_run0 0 0 0 5 (108467895340888) false).map Grid.toRows)
def box30328_30_gram101_left : Option (Grid 12) := box30328_30_gram101_leftRows.map Grid.ofRows
theorem box30328_30_gram101_left_eq : splitChild? row30328Orientation.signs box30328_30_gram101_run0 0 0 0 5 (108467895340888) false = box30328_30_gram101_left := by decide +kernel

def box30328_30_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram101_run0 0 0 0 5 (108467895340888) true).map Grid.toRows)
def box30328_30_gram101_right : Option (Grid 12) := box30328_30_gram101_rightRows.map Grid.ofRows
theorem box30328_30_gram101_right_eq : splitChild? row30328Orientation.signs box30328_30_gram101_run0 0 0 0 5 (108467895340888) true = box30328_30_gram101_right := by decide +kernel

def box30328_30_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_30_gram175_run0 : Option (Grid 12) := box30328_30_gram175_run0Rows.map Grid.ofRows
theorem box30328_30_gram175_run0_eq : (box30328_30_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_30_gram175_run0 := by decide +kernel

theorem box30328_30_gram175_run : box30328_30_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_30_gram175_run0 :=
  box30328_30_gram175_run0_eq

def box30328_30_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram175_run0 0 0 5 7 (-130187367424638) false).map Grid.toRows)
def box30328_30_gram175_left : Option (Grid 12) := box30328_30_gram175_leftRows.map Grid.ofRows
theorem box30328_30_gram175_left_eq : splitChild? row30328Orientation.signs box30328_30_gram175_run0 0 0 5 7 (-130187367424638) false = box30328_30_gram175_left := by decide +kernel

def box30328_30_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram175_run0 0 0 5 7 (-130187367424638) true).map Grid.toRows)
def box30328_30_gram175_right : Option (Grid 12) := box30328_30_gram175_rightRows.map Grid.ofRows
theorem box30328_30_gram175_right_eq : splitChild? row30328Orientation.signs box30328_30_gram175_run0 0 0 5 7 (-130187367424638) true = box30328_30_gram175_right := by decide +kernel

theorem box30328_30_gram176_run : box30328_30_gram175_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram175_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram175_left

def box30328_30_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram175_left 0 0 0 5 (74785813889194) false).map Grid.toRows)
def box30328_30_gram176_left : Option (Grid 12) := box30328_30_gram176_leftRows.map Grid.ofRows
theorem box30328_30_gram176_left_eq : splitChild? row30328Orientation.signs box30328_30_gram175_left 0 0 0 5 (74785813889194) false = box30328_30_gram176_left := by decide +kernel

def box30328_30_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram175_left 0 0 0 5 (74785813889194) true).map Grid.toRows)
def box30328_30_gram176_right : Option (Grid 12) := box30328_30_gram176_rightRows.map Grid.ofRows
theorem box30328_30_gram176_right_eq : splitChild? row30328Orientation.signs box30328_30_gram175_left 0 0 0 5 (74785813889194) true = box30328_30_gram176_right := by decide +kernel

theorem box30328_30_gram178_run : box30328_30_gram176_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram176_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram176_right

def box30328_30_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram176_right 0 0 0 7 (164604697760379) false).map Grid.toRows)
def box30328_30_gram178_left : Option (Grid 12) := box30328_30_gram178_leftRows.map Grid.ofRows
theorem box30328_30_gram178_left_eq : splitChild? row30328Orientation.signs box30328_30_gram176_right 0 0 0 7 (164604697760379) false = box30328_30_gram178_left := by decide +kernel

def box30328_30_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram176_right 0 0 0 7 (164604697760379) true).map Grid.toRows)
def box30328_30_gram178_right : Option (Grid 12) := box30328_30_gram178_rightRows.map Grid.ofRows
theorem box30328_30_gram178_right_eq : splitChild? row30328Orientation.signs box30328_30_gram176_right 0 0 0 7 (164604697760379) true = box30328_30_gram178_right := by decide +kernel

def box30328_30_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram178_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_30_gram179_run0 : Option (Grid 12) := box30328_30_gram179_run0Rows.map Grid.ofRows
theorem box30328_30_gram179_run0_eq : (box30328_30_gram178_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_30_gram179_run0 := by decide +kernel

theorem box30328_30_gram179_run : box30328_30_gram178_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_30_gram179_run0 :=
  box30328_30_gram179_run0_eq

def box30328_30_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram179_run0 0 0 5 7 (-169850753560305) false).map Grid.toRows)
def box30328_30_gram179_left : Option (Grid 12) := box30328_30_gram179_leftRows.map Grid.ofRows
theorem box30328_30_gram179_left_eq : splitChild? row30328Orientation.signs box30328_30_gram179_run0 0 0 5 7 (-169850753560305) false = box30328_30_gram179_left := by decide +kernel

def box30328_30_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram179_run0 0 0 5 7 (-169850753560305) true).map Grid.toRows)
def box30328_30_gram179_right : Option (Grid 12) := box30328_30_gram179_rightRows.map Grid.ofRows
theorem box30328_30_gram179_right_eq : splitChild? row30328Orientation.signs box30328_30_gram179_run0 0 0 5 7 (-169850753560305) true = box30328_30_gram179_right := by decide +kernel

def box30328_30_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_30_gram246_run0 : Option (Grid 12) := box30328_30_gram246_run0Rows.map Grid.ofRows
theorem box30328_30_gram246_run0_eq : (box30328_30_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_30_gram246_run0 := by decide +kernel

theorem box30328_30_gram246_run : box30328_30_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_30_gram246_run0 :=
  box30328_30_gram246_run0_eq

def box30328_30_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram246_run0 0 0 0 7 (119695255824787) false).map Grid.toRows)
def box30328_30_gram246_left : Option (Grid 12) := box30328_30_gram246_leftRows.map Grid.ofRows
theorem box30328_30_gram246_left_eq : splitChild? row30328Orientation.signs box30328_30_gram246_run0 0 0 0 7 (119695255824787) false = box30328_30_gram246_left := by decide +kernel

def box30328_30_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram246_run0 0 0 0 7 (119695255824787) true).map Grid.toRows)
def box30328_30_gram246_right : Option (Grid 12) := box30328_30_gram246_rightRows.map Grid.ofRows
theorem box30328_30_gram246_right_eq : splitChild? row30328Orientation.signs box30328_30_gram246_run0 0 0 0 7 (119695255824787) true = box30328_30_gram246_right := by decide +kernel

theorem box30328_30_gram247_run : box30328_30_gram246_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram246_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram246_left

def box30328_30_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram246_left 0 0 5 7 (-130187367424638) false).map Grid.toRows)
def box30328_30_gram247_left : Option (Grid 12) := box30328_30_gram247_leftRows.map Grid.ofRows
theorem box30328_30_gram247_left_eq : splitChild? row30328Orientation.signs box30328_30_gram246_left 0 0 5 7 (-130187367424638) false = box30328_30_gram247_left := by decide +kernel

def box30328_30_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram246_left 0 0 5 7 (-130187367424638) true).map Grid.toRows)
def box30328_30_gram247_right : Option (Grid 12) := box30328_30_gram247_rightRows.map Grid.ofRows
theorem box30328_30_gram247_right_eq : splitChild? row30328Orientation.signs box30328_30_gram246_left 0 0 5 7 (-130187367424638) true = box30328_30_gram247_right := by decide +kernel

theorem box30328_30_gram248_run : box30328_30_gram247_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram247_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram247_left

def box30328_30_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram247_left 0 0 0 5 (164604697760379) false).map Grid.toRows)
def box30328_30_gram248_left : Option (Grid 12) := box30328_30_gram248_leftRows.map Grid.ofRows
theorem box30328_30_gram248_left_eq : splitChild? row30328Orientation.signs box30328_30_gram247_left 0 0 0 5 (164604697760379) false = box30328_30_gram248_left := by decide +kernel

def box30328_30_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram247_left 0 0 0 5 (164604697760379) true).map Grid.toRows)
def box30328_30_gram248_right : Option (Grid 12) := box30328_30_gram248_rightRows.map Grid.ofRows
theorem box30328_30_gram248_right_eq : splitChild? row30328Orientation.signs box30328_30_gram247_left 0 0 0 5 (164604697760379) true = box30328_30_gram248_right := by decide +kernel

theorem box30328_30_gram249_run : box30328_30_gram248_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram248_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram248_left

def box30328_30_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram248_left 0 0 0 7 (74785813889194) false).map Grid.toRows)
def box30328_30_gram249_left : Option (Grid 12) := box30328_30_gram249_leftRows.map Grid.ofRows
theorem box30328_30_gram249_left_eq : splitChild? row30328Orientation.signs box30328_30_gram248_left 0 0 0 7 (74785813889194) false = box30328_30_gram249_left := by decide +kernel

def box30328_30_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram248_left 0 0 0 7 (74785813889194) true).map Grid.toRows)
def box30328_30_gram249_right : Option (Grid 12) := box30328_30_gram249_rightRows.map Grid.ofRows
theorem box30328_30_gram249_right_eq : splitChild? row30328Orientation.signs box30328_30_gram248_left 0 0 0 7 (74785813889194) true = box30328_30_gram249_right := by decide +kernel

theorem box30328_30_gram250_run : box30328_30_gram249_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram249_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram249_left

def box30328_30_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram249_left 0 0 5 7 (-169850753560305) false).map Grid.toRows)
def box30328_30_gram250_left : Option (Grid 12) := box30328_30_gram250_leftRows.map Grid.ofRows
theorem box30328_30_gram250_left_eq : splitChild? row30328Orientation.signs box30328_30_gram249_left 0 0 5 7 (-169850753560305) false = box30328_30_gram250_left := by decide +kernel

def box30328_30_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram249_left 0 0 5 7 (-169850753560305) true).map Grid.toRows)
def box30328_30_gram250_right : Option (Grid 12) := box30328_30_gram250_rightRows.map Grid.ofRows
theorem box30328_30_gram250_right_eq : splitChild? row30328Orientation.signs box30328_30_gram249_left 0 0 5 7 (-169850753560305) true = box30328_30_gram250_right := by decide +kernel

def box30328_30_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram250_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_30_gram251_run0 : Option (Grid 12) := box30328_30_gram251_run0Rows.map Grid.ofRows
theorem box30328_30_gram251_run0_eq : (box30328_30_gram250_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_30_gram251_run0 := by decide +kernel

theorem box30328_30_gram251_run : box30328_30_gram250_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_30_gram251_run0 :=
  box30328_30_gram251_run0_eq

def box30328_30_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram251_run0 0 0 0 5 (142149976792583) false).map Grid.toRows)
def box30328_30_gram251_left : Option (Grid 12) := box30328_30_gram251_leftRows.map Grid.ofRows
theorem box30328_30_gram251_left_eq : splitChild? row30328Orientation.signs box30328_30_gram251_run0 0 0 0 5 (142149976792583) false = box30328_30_gram251_left := by decide +kernel

def box30328_30_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram251_run0 0 0 0 5 (142149976792583) true).map Grid.toRows)
def box30328_30_gram251_right : Option (Grid 12) := box30328_30_gram251_rightRows.map Grid.ofRows
theorem box30328_30_gram251_right_eq : splitChild? row30328Orientation.signs box30328_30_gram251_run0 0 0 0 5 (142149976792583) true = box30328_30_gram251_right := by decide +kernel

def box30328_30_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram251_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150))).map Grid.toRows)
def box30328_30_gram269_run0 : Option (Grid 12) := box30328_30_gram269_run0Rows.map Grid.ofRows
theorem box30328_30_gram269_run0_eq : (box30328_30_gram251_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150)) = box30328_30_gram269_run0 := by decide +kernel

theorem box30328_30_gram269_run : box30328_30_gram251_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150) = box30328_30_gram269_run0 :=
  box30328_30_gram269_run0_eq

def box30328_30_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram269_run0 0 0 0 7 (52331092921398) false).map Grid.toRows)
def box30328_30_gram269_left : Option (Grid 12) := box30328_30_gram269_leftRows.map Grid.ofRows
theorem box30328_30_gram269_left_eq : splitChild? row30328Orientation.signs box30328_30_gram269_run0 0 0 0 7 (52331092921398) false = box30328_30_gram269_left := by decide +kernel

def box30328_30_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram269_run0 0 0 0 7 (52331092921398) true).map Grid.toRows)
def box30328_30_gram269_right : Option (Grid 12) := box30328_30_gram269_rightRows.map Grid.ofRows
theorem box30328_30_gram269_right_eq : splitChild? row30328Orientation.signs box30328_30_gram269_run0 0 0 0 7 (52331092921398) true = box30328_30_gram269_right := by decide +kernel

theorem box30328_30_gram271_run : box30328_30_gram269_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram269_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram269_right

def box30328_30_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram269_right 0 0 5 7 (-189682446628139) false).map Grid.toRows)
def box30328_30_gram271_left : Option (Grid 12) := box30328_30_gram271_leftRows.map Grid.ofRows
theorem box30328_30_gram271_left_eq : splitChild? row30328Orientation.signs box30328_30_gram269_right 0 0 5 7 (-189682446628139) false = box30328_30_gram271_left := by decide +kernel

def box30328_30_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram269_right 0 0 5 7 (-189682446628139) true).map Grid.toRows)
def box30328_30_gram271_right : Option (Grid 12) := box30328_30_gram271_rightRows.map Grid.ofRows
theorem box30328_30_gram271_right_eq : splitChild? row30328Orientation.signs box30328_30_gram269_right 0 0 5 7 (-189682446628139) true = box30328_30_gram271_right := by decide +kernel

def box30328_30_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram249_right.bind (run row30328Orientation.signs 11 0xa67272a6a67272a6a67272a6a67272a6a67272a67230))).map Grid.toRows)
def box30328_30_gram299_run0 : Option (Grid 12) := box30328_30_gram299_run0Rows.map Grid.ofRows
theorem box30328_30_gram299_run0_eq : (box30328_30_gram249_right.bind (run row30328Orientation.signs 11 0xa67272a6a67272a6a67272a6a67272a6a67272a67230)) = box30328_30_gram299_run0 := by decide +kernel

theorem box30328_30_gram299_run : box30328_30_gram249_right.bind (run row30328Orientation.signs 11 0xa67272a6a67272a6a67272a6a67272a6a67272a67230) = box30328_30_gram299_run0 :=
  box30328_30_gram299_run0_eq

def box30328_30_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram299_run0 0 0 5 7 (-169850753560305) false).map Grid.toRows)
def box30328_30_gram299_left : Option (Grid 12) := box30328_30_gram299_leftRows.map Grid.ofRows
theorem box30328_30_gram299_left_eq : splitChild? row30328Orientation.signs box30328_30_gram299_run0 0 0 5 7 (-169850753560305) false = box30328_30_gram299_left := by decide +kernel

def box30328_30_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram299_run0 0 0 5 7 (-169850753560305) true).map Grid.toRows)
def box30328_30_gram299_right : Option (Grid 12) := box30328_30_gram299_rightRows.map Grid.ofRows
theorem box30328_30_gram299_right_eq : splitChild? row30328Orientation.signs box30328_30_gram299_run0 0 0 5 7 (-169850753560305) true = box30328_30_gram299_right := by decide +kernel

theorem box30328_30_gram300_run : box30328_30_gram299_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram299_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram299_left

def box30328_30_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram299_left 0 0 0 7 (97240534856990) false).map Grid.toRows)
def box30328_30_gram300_left : Option (Grid 12) := box30328_30_gram300_leftRows.map Grid.ofRows
theorem box30328_30_gram300_left_eq : splitChild? row30328Orientation.signs box30328_30_gram299_left 0 0 0 7 (97240534856990) false = box30328_30_gram300_left := by decide +kernel

def box30328_30_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram299_left 0 0 0 7 (97240534856990) true).map Grid.toRows)
def box30328_30_gram300_right : Option (Grid 12) := box30328_30_gram300_rightRows.map Grid.ofRows
theorem box30328_30_gram300_right_eq : splitChild? row30328Orientation.signs box30328_30_gram299_left 0 0 0 7 (97240534856990) true = box30328_30_gram300_right := by decide +kernel

theorem box30328_30_gram301_run : box30328_30_gram300_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram300_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram300_left

def box30328_30_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram300_left 0 0 0 5 (142149976792583) false).map Grid.toRows)
def box30328_30_gram301_left : Option (Grid 12) := box30328_30_gram301_leftRows.map Grid.ofRows
theorem box30328_30_gram301_left_eq : splitChild? row30328Orientation.signs box30328_30_gram300_left 0 0 0 5 (142149976792583) false = box30328_30_gram301_left := by decide +kernel

def box30328_30_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram300_left 0 0 0 5 (142149976792583) true).map Grid.toRows)
def box30328_30_gram301_right : Option (Grid 12) := box30328_30_gram301_rightRows.map Grid.ofRows
theorem box30328_30_gram301_right_eq : splitChild? row30328Orientation.signs box30328_30_gram300_left 0 0 0 5 (142149976792583) true = box30328_30_gram301_right := by decide +kernel

theorem box30328_30_gram302_run : box30328_30_gram301_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram301_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram301_left

def box30328_30_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram301_left 0 0 5 7 (-189682446628139) false).map Grid.toRows)
def box30328_30_gram302_left : Option (Grid 12) := box30328_30_gram302_leftRows.map Grid.ofRows
theorem box30328_30_gram302_left_eq : splitChild? row30328Orientation.signs box30328_30_gram301_left 0 0 5 7 (-189682446628139) false = box30328_30_gram302_left := by decide +kernel

def box30328_30_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram301_left 0 0 5 7 (-189682446628139) true).map Grid.toRows)
def box30328_30_gram302_right : Option (Grid 12) := box30328_30_gram302_rightRows.map Grid.ofRows
theorem box30328_30_gram302_right_eq : splitChild? row30328Orientation.signs box30328_30_gram301_left 0 0 5 7 (-189682446628139) true = box30328_30_gram302_right := by decide +kernel

def box30328_30_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram302_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_30_gram303_run0 : Option (Grid 12) := box30328_30_gram303_run0Rows.map Grid.ofRows
theorem box30328_30_gram303_run0_eq : (box30328_30_gram302_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_30_gram303_run0 := by decide +kernel

theorem box30328_30_gram303_run : box30328_30_gram302_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_30_gram303_run0 :=
  box30328_30_gram303_run0_eq

def box30328_30_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram303_run0 0 0 0 5 (130922616308685) false).map Grid.toRows)
def box30328_30_gram303_left : Option (Grid 12) := box30328_30_gram303_leftRows.map Grid.ofRows
theorem box30328_30_gram303_left_eq : splitChild? row30328Orientation.signs box30328_30_gram303_run0 0 0 0 5 (130922616308685) false = box30328_30_gram303_left := by decide +kernel

def box30328_30_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram303_run0 0 0 0 5 (130922616308685) true).map Grid.toRows)
def box30328_30_gram303_right : Option (Grid 12) := box30328_30_gram303_rightRows.map Grid.ofRows
theorem box30328_30_gram303_right_eq : splitChild? row30328Orientation.signs box30328_30_gram303_run0 0 0 0 5 (130922616308685) true = box30328_30_gram303_right := by decide +kernel

def box30328_30_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram303_left.bind (run row30328Orientation.signs 5 0x4210b0a5b052a0512150))).map Grid.toRows)
def box30328_30_gram304_run0 : Option (Grid 12) := box30328_30_gram304_run0Rows.map Grid.ofRows
theorem box30328_30_gram304_run0_eq : (box30328_30_gram303_left.bind (run row30328Orientation.signs 5 0x4210b0a5b052a0512150)) = box30328_30_gram304_run0 := by decide +kernel

theorem box30328_30_gram304_run : box30328_30_gram303_left.bind (run row30328Orientation.signs 5 0x4210b0a5b052a0512150) = box30328_30_gram304_run0 :=
  box30328_30_gram304_run0_eq

def box30328_30_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram304_run0 0 0 0 7 (86013174373092) false).map Grid.toRows)
def box30328_30_gram304_left : Option (Grid 12) := box30328_30_gram304_leftRows.map Grid.ofRows
theorem box30328_30_gram304_left_eq : splitChild? row30328Orientation.signs box30328_30_gram304_run0 0 0 0 7 (86013174373092) false = box30328_30_gram304_left := by decide +kernel

def box30328_30_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram304_run0 0 0 0 7 (86013174373092) true).map Grid.toRows)
def box30328_30_gram304_right : Option (Grid 12) := box30328_30_gram304_rightRows.map Grid.ofRows
theorem box30328_30_gram304_right_eq : splitChild? row30328Orientation.signs box30328_30_gram304_run0 0 0 0 7 (86013174373092) true = box30328_30_gram304_right := by decide +kernel

def box30328_30_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram300_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_30_gram378_run0 : Option (Grid 12) := box30328_30_gram378_run0Rows.map Grid.ofRows
theorem box30328_30_gram378_run0_eq : (box30328_30_gram300_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_30_gram378_run0 := by decide +kernel

theorem box30328_30_gram378_run : box30328_30_gram300_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_30_gram378_run0 :=
  box30328_30_gram378_run0_eq

def box30328_30_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram378_run0 0 0 0 5 (142149976792583) false).map Grid.toRows)
def box30328_30_gram378_left : Option (Grid 12) := box30328_30_gram378_leftRows.map Grid.ofRows
theorem box30328_30_gram378_left_eq : splitChild? row30328Orientation.signs box30328_30_gram378_run0 0 0 0 5 (142149976792583) false = box30328_30_gram378_left := by decide +kernel

def box30328_30_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram378_run0 0 0 0 5 (142149976792583) true).map Grid.toRows)
def box30328_30_gram378_right : Option (Grid 12) := box30328_30_gram378_rightRows.map Grid.ofRows
theorem box30328_30_gram378_right_eq : splitChild? row30328Orientation.signs box30328_30_gram378_run0 0 0 0 5 (142149976792583) true = box30328_30_gram378_right := by decide +kernel

theorem box30328_30_gram379_run : box30328_30_gram378_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram378_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram378_left

def box30328_30_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram378_left 0 0 5 7 (-189682446628139) false).map Grid.toRows)
def box30328_30_gram379_left : Option (Grid 12) := box30328_30_gram379_leftRows.map Grid.ofRows
theorem box30328_30_gram379_left_eq : splitChild? row30328Orientation.signs box30328_30_gram378_left 0 0 5 7 (-189682446628139) false = box30328_30_gram379_left := by decide +kernel

def box30328_30_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram378_left 0 0 5 7 (-189682446628139) true).map Grid.toRows)
def box30328_30_gram379_right : Option (Grid 12) := box30328_30_gram379_rightRows.map Grid.ofRows
theorem box30328_30_gram379_right_eq : splitChild? row30328Orientation.signs box30328_30_gram378_left 0 0 5 7 (-189682446628139) true = box30328_30_gram379_right := by decide +kernel

def box30328_30_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram379_right.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75))).map Grid.toRows)
def box30328_30_gram393_run0 : Option (Grid 12) := box30328_30_gram393_run0Rows.map Grid.ofRows
theorem box30328_30_gram393_run0_eq : (box30328_30_gram379_right.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75)) = box30328_30_gram393_run0 := by decide +kernel

theorem box30328_30_gram393_run : box30328_30_gram379_right.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75) = box30328_30_gram393_run0 :=
  box30328_30_gram393_run0_eq

def box30328_30_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram393_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
def box30328_30_gram393_left : Option (Grid 12) := box30328_30_gram393_leftRows.map Grid.ofRows
theorem box30328_30_gram393_left_eq : splitChild? row30328Orientation.signs box30328_30_gram393_run0 0 0 0 7 (108467895340888) false = box30328_30_gram393_left := by decide +kernel

def box30328_30_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram393_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
def box30328_30_gram393_right : Option (Grid 12) := box30328_30_gram393_rightRows.map Grid.ofRows
theorem box30328_30_gram393_right_eq : splitChild? row30328Orientation.signs box30328_30_gram393_run0 0 0 0 7 (108467895340888) true = box30328_30_gram393_right := by decide +kernel

def box30328_30_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram299_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_30_gram431_run0 : Option (Grid 12) := box30328_30_gram431_run0Rows.map Grid.ofRows
theorem box30328_30_gram431_run0_eq : (box30328_30_gram299_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_30_gram431_run0 := by decide +kernel

theorem box30328_30_gram431_run : box30328_30_gram299_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_30_gram431_run0 :=
  box30328_30_gram431_run0_eq

def box30328_30_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram431_run0 0 0 0 7 (97240534856990) false).map Grid.toRows)
def box30328_30_gram431_left : Option (Grid 12) := box30328_30_gram431_leftRows.map Grid.ofRows
theorem box30328_30_gram431_left_eq : splitChild? row30328Orientation.signs box30328_30_gram431_run0 0 0 0 7 (97240534856990) false = box30328_30_gram431_left := by decide +kernel

def box30328_30_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram431_run0 0 0 0 7 (97240534856990) true).map Grid.toRows)
def box30328_30_gram431_right : Option (Grid 12) := box30328_30_gram431_rightRows.map Grid.ofRows
theorem box30328_30_gram431_right_eq : splitChild? row30328Orientation.signs box30328_30_gram431_run0 0 0 0 7 (97240534856990) true = box30328_30_gram431_right := by decide +kernel

def box30328_30_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram431_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_30_gram443_run0 : Option (Grid 12) := box30328_30_gram443_run0Rows.map Grid.ofRows
theorem box30328_30_gram443_run0_eq : (box30328_30_gram431_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_30_gram443_run0 := by decide +kernel

theorem box30328_30_gram443_run : box30328_30_gram431_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_30_gram443_run0 :=
  box30328_30_gram443_run0_eq

def box30328_30_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram443_run0 0 0 0 5 (142149976792583) false).map Grid.toRows)
def box30328_30_gram443_left : Option (Grid 12) := box30328_30_gram443_leftRows.map Grid.ofRows
theorem box30328_30_gram443_left_eq : splitChild? row30328Orientation.signs box30328_30_gram443_run0 0 0 0 5 (142149976792583) false = box30328_30_gram443_left := by decide +kernel

def box30328_30_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram443_run0 0 0 0 5 (142149976792583) true).map Grid.toRows)
def box30328_30_gram443_right : Option (Grid 12) := box30328_30_gram443_rightRows.map Grid.ofRows
theorem box30328_30_gram443_right_eq : splitChild? row30328Orientation.signs box30328_30_gram443_run0 0 0 0 5 (142149976792583) true = box30328_30_gram443_right := by decide +kernel

theorem box30328_30_gram465_run : box30328_30_gram443_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram443_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram443_right

def box30328_30_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram443_right 0 0 5 7 (-150019060492472) false).map Grid.toRows)
def box30328_30_gram465_left : Option (Grid 12) := box30328_30_gram465_leftRows.map Grid.ofRows
theorem box30328_30_gram465_left_eq : splitChild? row30328Orientation.signs box30328_30_gram443_right 0 0 5 7 (-150019060492472) false = box30328_30_gram465_left := by decide +kernel

def box30328_30_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram443_right 0 0 5 7 (-150019060492472) true).map Grid.toRows)
def box30328_30_gram465_right : Option (Grid 12) := box30328_30_gram465_rightRows.map Grid.ofRows
theorem box30328_30_gram465_right_eq : splitChild? row30328Orientation.signs box30328_30_gram443_right 0 0 5 7 (-150019060492472) true = box30328_30_gram465_right := by decide +kernel

theorem box30328_30_gram494_run : box30328_30_gram248_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram248_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram248_right

def box30328_30_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram248_right 0 0 0 7 (74785813889194) false).map Grid.toRows)
def box30328_30_gram494_left : Option (Grid 12) := box30328_30_gram494_leftRows.map Grid.ofRows
theorem box30328_30_gram494_left_eq : splitChild? row30328Orientation.signs box30328_30_gram248_right 0 0 0 7 (74785813889194) false = box30328_30_gram494_left := by decide +kernel

def box30328_30_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram248_right 0 0 0 7 (74785813889194) true).map Grid.toRows)
def box30328_30_gram494_right : Option (Grid 12) := box30328_30_gram494_rightRows.map Grid.ofRows
theorem box30328_30_gram494_right_eq : splitChild? row30328Orientation.signs box30328_30_gram248_right 0 0 0 7 (74785813889194) true = box30328_30_gram494_right := by decide +kernel

theorem box30328_30_gram495_run : box30328_30_gram494_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram494_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram494_left

def box30328_30_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram494_left 0 0 5 7 (-169850753560305) false).map Grid.toRows)
def box30328_30_gram495_left : Option (Grid 12) := box30328_30_gram495_leftRows.map Grid.ofRows
theorem box30328_30_gram495_left_eq : splitChild? row30328Orientation.signs box30328_30_gram494_left 0 0 5 7 (-169850753560305) false = box30328_30_gram495_left := by decide +kernel

def box30328_30_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram494_left 0 0 5 7 (-169850753560305) true).map Grid.toRows)
def box30328_30_gram495_right : Option (Grid 12) := box30328_30_gram495_rightRows.map Grid.ofRows
theorem box30328_30_gram495_right_eq : splitChild? row30328Orientation.signs box30328_30_gram494_left 0 0 5 7 (-169850753560305) true = box30328_30_gram495_right := by decide +kernel

def box30328_30_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram495_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_30_gram496_run0 : Option (Grid 12) := box30328_30_gram496_run0Rows.map Grid.ofRows
theorem box30328_30_gram496_run0_eq : (box30328_30_gram495_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_30_gram496_run0 := by decide +kernel

theorem box30328_30_gram496_run : box30328_30_gram495_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_30_gram496_run0 :=
  box30328_30_gram496_run0_eq

def box30328_30_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram496_run0 0 0 0 5 (187059418728175) false).map Grid.toRows)
def box30328_30_gram496_left : Option (Grid 12) := box30328_30_gram496_leftRows.map Grid.ofRows
theorem box30328_30_gram496_left_eq : splitChild? row30328Orientation.signs box30328_30_gram496_run0 0 0 0 5 (187059418728175) false = box30328_30_gram496_left := by decide +kernel

def box30328_30_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram496_run0 0 0 0 5 (187059418728175) true).map Grid.toRows)
def box30328_30_gram496_right : Option (Grid 12) := box30328_30_gram496_rightRows.map Grid.ofRows
theorem box30328_30_gram496_right_eq : splitChild? row30328Orientation.signs box30328_30_gram496_run0 0 0 0 5 (187059418728175) true = box30328_30_gram496_right := by decide +kernel

def box30328_30_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram496_left.bind (run row30328Orientation.signs 3 0x6120a0512150))).map Grid.toRows)
def box30328_30_gram497_run0 : Option (Grid 12) := box30328_30_gram497_run0Rows.map Grid.ofRows
theorem box30328_30_gram497_run0_eq : (box30328_30_gram496_left.bind (run row30328Orientation.signs 3 0x6120a0512150)) = box30328_30_gram497_run0 := by decide +kernel

theorem box30328_30_gram497_run : box30328_30_gram496_left.bind (run row30328Orientation.signs 3 0x6120a0512150) = box30328_30_gram497_run0 :=
  box30328_30_gram497_run0_eq

def box30328_30_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram497_run0 0 0 0 7 (52331092921398) false).map Grid.toRows)
def box30328_30_gram497_left : Option (Grid 12) := box30328_30_gram497_leftRows.map Grid.ofRows
theorem box30328_30_gram497_left_eq : splitChild? row30328Orientation.signs box30328_30_gram497_run0 0 0 0 7 (52331092921398) false = box30328_30_gram497_left := by decide +kernel

def box30328_30_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram497_run0 0 0 0 7 (52331092921398) true).map Grid.toRows)
def box30328_30_gram497_right : Option (Grid 12) := box30328_30_gram497_rightRows.map Grid.ofRows
theorem box30328_30_gram497_right_eq : splitChild? row30328Orientation.signs box30328_30_gram497_run0 0 0 0 7 (52331092921398) true = box30328_30_gram497_right := by decide +kernel

theorem box30328_30_gram507_run : box30328_30_gram497_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram497_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram497_right

def box30328_30_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram497_right 0 0 5 7 (-189682446628139) false).map Grid.toRows)
def box30328_30_gram507_left : Option (Grid 12) := box30328_30_gram507_leftRows.map Grid.ofRows
theorem box30328_30_gram507_left_eq : splitChild? row30328Orientation.signs box30328_30_gram497_right 0 0 5 7 (-189682446628139) false = box30328_30_gram507_left := by decide +kernel

def box30328_30_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram497_right 0 0 5 7 (-189682446628139) true).map Grid.toRows)
def box30328_30_gram507_right : Option (Grid 12) := box30328_30_gram507_rightRows.map Grid.ofRows
theorem box30328_30_gram507_right_eq : splitChild? row30328Orientation.signs box30328_30_gram497_right 0 0 5 7 (-189682446628139) true = box30328_30_gram507_right := by decide +kernel

def box30328_30_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram507_right.bind (run row30328Orientation.signs 32 0x72b5b2a071a5a051a1b0b0a5a072b05274b1a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
def box30328_30_gram515_run0 : Option (Grid 12) := box30328_30_gram515_run0Rows.map Grid.ofRows
theorem box30328_30_gram515_run0_eq : (box30328_30_gram507_right.bind (run row30328Orientation.signs 32 0x72b5b2a071a5a051a1b0b0a5a072b05274b1a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_30_gram515_run0 := by decide +kernel

def box30328_30_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram515_run0.bind (run row30328Orientation.signs 14 0x72b5b2a071a5a051a1b0b0a5a072b05274b1a051a1b0b2a072a072b5))).map Grid.toRows)
def box30328_30_gram515_run32 : Option (Grid 12) := box30328_30_gram515_run32Rows.map Grid.ofRows
theorem box30328_30_gram515_run32_eq : (box30328_30_gram515_run0.bind (run row30328Orientation.signs 14 0x72b5b2a071a5a051a1b0b0a5a072b05274b1a051a1b0b2a072a072b5)) = box30328_30_gram515_run32 := by decide +kernel

theorem box30328_30_gram515_run : box30328_30_gram507_right.bind (run row30328Orientation.signs 46 0x72b5b2a071a5a051a1b0b0a5a072b05274b1a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_30_gram515_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x72b5b2a071a5a051a1b0b0a5a072b05274b1a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_30_gram515_run0_eq (box30328_30_gram515_run32_eq)

def box30328_30_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram515_run32 0 0 0 5 (175832058244277) false).map Grid.toRows)
def box30328_30_gram515_left : Option (Grid 12) := box30328_30_gram515_leftRows.map Grid.ofRows
theorem box30328_30_gram515_left_eq : splitChild? row30328Orientation.signs box30328_30_gram515_run32 0 0 0 5 (175832058244277) false = box30328_30_gram515_left := by decide +kernel

def box30328_30_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram515_run32 0 0 0 5 (175832058244277) true).map Grid.toRows)
def box30328_30_gram515_right : Option (Grid 12) := box30328_30_gram515_rightRows.map Grid.ofRows
theorem box30328_30_gram515_right_eq : splitChild? row30328Orientation.signs box30328_30_gram515_run32 0 0 0 5 (175832058244277) true = box30328_30_gram515_right := by decide +kernel

theorem box30328_30_gram549_run : box30328_30_gram495_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram495_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram495_right

def box30328_30_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram495_right 0 0 0 5 (187059418728175) false).map Grid.toRows)
def box30328_30_gram549_left : Option (Grid 12) := box30328_30_gram549_leftRows.map Grid.ofRows
theorem box30328_30_gram549_left_eq : splitChild? row30328Orientation.signs box30328_30_gram495_right 0 0 0 5 (187059418728175) false = box30328_30_gram549_left := by decide +kernel

def box30328_30_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram495_right 0 0 0 5 (187059418728175) true).map Grid.toRows)
def box30328_30_gram549_right : Option (Grid 12) := box30328_30_gram549_rightRows.map Grid.ofRows
theorem box30328_30_gram549_right_eq : splitChild? row30328Orientation.signs box30328_30_gram495_right 0 0 0 5 (187059418728175) true = box30328_30_gram549_right := by decide +kernel

def box30328_30_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram549_right.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
def box30328_30_gram563_run0 : Option (Grid 12) := box30328_30_gram563_run0Rows.map Grid.ofRows
theorem box30328_30_gram563_run0_eq : (box30328_30_gram549_right.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_30_gram563_run0 := by decide +kernel

theorem box30328_30_gram563_run : box30328_30_gram549_right.bind (run row30328Orientation.signs 2 0x61202150) = box30328_30_gram563_run0 :=
  box30328_30_gram563_run0_eq

def box30328_30_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram563_run0 0 0 0 7 (52331092921398) false).map Grid.toRows)
def box30328_30_gram563_left : Option (Grid 12) := box30328_30_gram563_leftRows.map Grid.ofRows
theorem box30328_30_gram563_left_eq : splitChild? row30328Orientation.signs box30328_30_gram563_run0 0 0 0 7 (52331092921398) false = box30328_30_gram563_left := by decide +kernel

def box30328_30_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram563_run0 0 0 0 7 (52331092921398) true).map Grid.toRows)
def box30328_30_gram563_right : Option (Grid 12) := box30328_30_gram563_rightRows.map Grid.ofRows
theorem box30328_30_gram563_right_eq : splitChild? row30328Orientation.signs box30328_30_gram563_run0 0 0 0 7 (52331092921398) true = box30328_30_gram563_right := by decide +kernel

theorem box30328_30_gram575_run : box30328_30_gram563_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram563_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram563_right

def box30328_30_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram563_right 0 0 5 7 (-150019060492472) false).map Grid.toRows)
def box30328_30_gram575_left : Option (Grid 12) := box30328_30_gram575_leftRows.map Grid.ofRows
theorem box30328_30_gram575_left_eq : splitChild? row30328Orientation.signs box30328_30_gram563_right 0 0 5 7 (-150019060492472) false = box30328_30_gram575_left := by decide +kernel

def box30328_30_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram563_right 0 0 5 7 (-150019060492472) true).map Grid.toRows)
def box30328_30_gram575_right : Option (Grid 12) := box30328_30_gram575_rightRows.map Grid.ofRows
theorem box30328_30_gram575_right_eq : splitChild? row30328Orientation.signs box30328_30_gram563_right 0 0 5 7 (-150019060492472) true = box30328_30_gram575_right := by decide +kernel

def box30328_30_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram575_right.bind (run row30328Orientation.signs 3 0xb2a6a6b7ba75))).map Grid.toRows)
def box30328_30_gram593_run0 : Option (Grid 12) := box30328_30_gram593_run0Rows.map Grid.ofRows
theorem box30328_30_gram593_run0_eq : (box30328_30_gram575_right.bind (run row30328Orientation.signs 3 0xb2a6a6b7ba75)) = box30328_30_gram593_run0 := by decide +kernel

theorem box30328_30_gram593_run : box30328_30_gram575_right.bind (run row30328Orientation.signs 3 0xb2a6a6b7ba75) = box30328_30_gram593_run0 :=
  box30328_30_gram593_run0_eq

def box30328_30_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram593_run0 0 0 0 5 (198286779212073) false).map Grid.toRows)
def box30328_30_gram593_left : Option (Grid 12) := box30328_30_gram593_leftRows.map Grid.ofRows
theorem box30328_30_gram593_left_eq : splitChild? row30328Orientation.signs box30328_30_gram593_run0 0 0 0 5 (198286779212073) false = box30328_30_gram593_left := by decide +kernel

def box30328_30_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram593_run0 0 0 0 5 (198286779212073) true).map Grid.toRows)
def box30328_30_gram593_right : Option (Grid 12) := box30328_30_gram593_rightRows.map Grid.ofRows
theorem box30328_30_gram593_right_eq : splitChild? row30328Orientation.signs box30328_30_gram593_run0 0 0 0 5 (198286779212073) true = box30328_30_gram593_right := by decide +kernel

def box30328_30_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram593_right.bind (run row30328Orientation.signs 6 0x721072a672b571a5a1522150))).map Grid.toRows)
def box30328_30_gram599_run0 : Option (Grid 12) := box30328_30_gram599_run0Rows.map Grid.ofRows
theorem box30328_30_gram599_run0_eq : (box30328_30_gram593_right.bind (run row30328Orientation.signs 6 0x721072a672b571a5a1522150)) = box30328_30_gram599_run0 := by decide +kernel

theorem box30328_30_gram599_run : box30328_30_gram593_right.bind (run row30328Orientation.signs 6 0x721072a672b571a5a1522150) = box30328_30_gram599_run0 :=
  box30328_30_gram599_run0_eq

def box30328_30_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram599_run0 0 0 0 7 (63558453405296) false).map Grid.toRows)
def box30328_30_gram599_left : Option (Grid 12) := box30328_30_gram599_leftRows.map Grid.ofRows
theorem box30328_30_gram599_left_eq : splitChild? row30328Orientation.signs box30328_30_gram599_run0 0 0 0 7 (63558453405296) false = box30328_30_gram599_left := by decide +kernel

def box30328_30_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram599_run0 0 0 0 7 (63558453405296) true).map Grid.toRows)
def box30328_30_gram599_right : Option (Grid 12) := box30328_30_gram599_rightRows.map Grid.ofRows
theorem box30328_30_gram599_right_eq : splitChild? row30328Orientation.signs box30328_30_gram599_run0 0 0 0 7 (63558453405296) true = box30328_30_gram599_right := by decide +kernel

def box30328_30_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram494_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_30_gram612_run0 : Option (Grid 12) := box30328_30_gram612_run0Rows.map Grid.ofRows
theorem box30328_30_gram612_run0_eq : (box30328_30_gram494_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_30_gram612_run0 := by decide +kernel

theorem box30328_30_gram612_run : box30328_30_gram494_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_30_gram612_run0 :=
  box30328_30_gram612_run0_eq

def box30328_30_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram612_run0 0 0 5 7 (-169850753560305) false).map Grid.toRows)
def box30328_30_gram612_left : Option (Grid 12) := box30328_30_gram612_leftRows.map Grid.ofRows
theorem box30328_30_gram612_left_eq : splitChild? row30328Orientation.signs box30328_30_gram612_run0 0 0 5 7 (-169850753560305) false = box30328_30_gram612_left := by decide +kernel

def box30328_30_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram612_run0 0 0 5 7 (-169850753560305) true).map Grid.toRows)
def box30328_30_gram612_right : Option (Grid 12) := box30328_30_gram612_rightRows.map Grid.ofRows
theorem box30328_30_gram612_right_eq : splitChild? row30328Orientation.signs box30328_30_gram612_run0 0 0 5 7 (-169850753560305) true = box30328_30_gram612_right := by decide +kernel

theorem box30328_30_gram626_run : box30328_30_gram612_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram612_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram612_right

def box30328_30_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram612_right 0 0 0 5 (187059418728175) false).map Grid.toRows)
def box30328_30_gram626_left : Option (Grid 12) := box30328_30_gram626_leftRows.map Grid.ofRows
theorem box30328_30_gram626_left_eq : splitChild? row30328Orientation.signs box30328_30_gram612_right 0 0 0 5 (187059418728175) false = box30328_30_gram626_left := by decide +kernel

def box30328_30_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram612_right 0 0 0 5 (187059418728175) true).map Grid.toRows)
def box30328_30_gram626_right : Option (Grid 12) := box30328_30_gram626_rightRows.map Grid.ofRows
theorem box30328_30_gram626_right_eq : splitChild? row30328Orientation.signs box30328_30_gram612_right 0 0 0 5 (187059418728175) true = box30328_30_gram626_right := by decide +kernel

theorem box30328_30_gram627_run : box30328_30_gram626_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram626_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram626_left

def box30328_30_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram626_left 0 0 0 7 (97240534856990) false).map Grid.toRows)
def box30328_30_gram627_left : Option (Grid 12) := box30328_30_gram627_leftRows.map Grid.ofRows
theorem box30328_30_gram627_left_eq : splitChild? row30328Orientation.signs box30328_30_gram626_left 0 0 0 7 (97240534856990) false = box30328_30_gram627_left := by decide +kernel

def box30328_30_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram626_left 0 0 0 7 (97240534856990) true).map Grid.toRows)
def box30328_30_gram627_right : Option (Grid 12) := box30328_30_gram627_rightRows.map Grid.ofRows
theorem box30328_30_gram627_right_eq : splitChild? row30328Orientation.signs box30328_30_gram626_left 0 0 0 7 (97240534856990) true = box30328_30_gram627_right := by decide +kernel

theorem box30328_30_gram628_run : box30328_30_gram627_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram627_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram627_left

def box30328_30_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram627_left 0 0 5 7 (-150019060492472) false).map Grid.toRows)
def box30328_30_gram628_left : Option (Grid 12) := box30328_30_gram628_leftRows.map Grid.ofRows
theorem box30328_30_gram628_left_eq : splitChild? row30328Orientation.signs box30328_30_gram627_left 0 0 5 7 (-150019060492472) false = box30328_30_gram628_left := by decide +kernel

def box30328_30_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram627_left 0 0 5 7 (-150019060492472) true).map Grid.toRows)
def box30328_30_gram628_right : Option (Grid 12) := box30328_30_gram628_rightRows.map Grid.ofRows
theorem box30328_30_gram628_right_eq : splitChild? row30328Orientation.signs box30328_30_gram627_left 0 0 5 7 (-150019060492472) true = box30328_30_gram628_right := by decide +kernel

def box30328_30_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram627_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_30_gram653_run0 : Option (Grid 12) := box30328_30_gram653_run0Rows.map Grid.ofRows
theorem box30328_30_gram653_run0_eq : (box30328_30_gram627_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_30_gram653_run0 := by decide +kernel

theorem box30328_30_gram653_run : box30328_30_gram627_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_30_gram653_run0 :=
  box30328_30_gram653_run0_eq

def box30328_30_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram653_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
def box30328_30_gram653_left : Option (Grid 12) := box30328_30_gram653_leftRows.map Grid.ofRows
theorem box30328_30_gram653_left_eq : splitChild? row30328Orientation.signs box30328_30_gram653_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram653_left := by decide +kernel

def box30328_30_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram653_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
def box30328_30_gram653_right : Option (Grid 12) := box30328_30_gram653_rightRows.map Grid.ofRows
theorem box30328_30_gram653_right_eq : splitChild? row30328Orientation.signs box30328_30_gram653_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram653_right := by decide +kernel

theorem box30328_30_gram676_run : box30328_30_gram626_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram626_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram626_right

def box30328_30_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram626_right 0 0 0 7 (97240534856990) false).map Grid.toRows)
def box30328_30_gram676_left : Option (Grid 12) := box30328_30_gram676_leftRows.map Grid.ofRows
theorem box30328_30_gram676_left_eq : splitChild? row30328Orientation.signs box30328_30_gram626_right 0 0 0 7 (97240534856990) false = box30328_30_gram676_left := by decide +kernel

def box30328_30_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram626_right 0 0 0 7 (97240534856990) true).map Grid.toRows)
def box30328_30_gram676_right : Option (Grid 12) := box30328_30_gram676_rightRows.map Grid.ofRows
theorem box30328_30_gram676_right_eq : splitChild? row30328Orientation.signs box30328_30_gram626_right 0 0 0 7 (97240534856990) true = box30328_30_gram676_right := by decide +kernel

theorem box30328_30_gram677_run : box30328_30_gram676_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram676_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram676_left

def box30328_30_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram676_left 0 0 5 7 (-150019060492472) false).map Grid.toRows)
def box30328_30_gram677_left : Option (Grid 12) := box30328_30_gram677_leftRows.map Grid.ofRows
theorem box30328_30_gram677_left_eq : splitChild? row30328Orientation.signs box30328_30_gram676_left 0 0 5 7 (-150019060492472) false = box30328_30_gram677_left := by decide +kernel

def box30328_30_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram676_left 0 0 5 7 (-150019060492472) true).map Grid.toRows)
def box30328_30_gram677_right : Option (Grid 12) := box30328_30_gram677_rightRows.map Grid.ofRows
theorem box30328_30_gram677_right_eq : splitChild? row30328Orientation.signs box30328_30_gram676_left 0 0 5 7 (-150019060492472) true = box30328_30_gram677_right := by decide +kernel

def box30328_30_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram677_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
def box30328_30_gram683_run0 : Option (Grid 12) := box30328_30_gram683_run0Rows.map Grid.ofRows
theorem box30328_30_gram683_run0_eq : (box30328_30_gram677_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_30_gram683_run0 := by decide +kernel

theorem box30328_30_gram683_run : box30328_30_gram677_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_30_gram683_run0 :=
  box30328_30_gram683_run0_eq

def box30328_30_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram683_run0 0 0 0 5 (198286779212073) false).map Grid.toRows)
def box30328_30_gram683_left : Option (Grid 12) := box30328_30_gram683_leftRows.map Grid.ofRows
theorem box30328_30_gram683_left_eq : splitChild? row30328Orientation.signs box30328_30_gram683_run0 0 0 0 5 (198286779212073) false = box30328_30_gram683_left := by decide +kernel

def box30328_30_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram683_run0 0 0 0 5 (198286779212073) true).map Grid.toRows)
def box30328_30_gram683_right : Option (Grid 12) := box30328_30_gram683_rightRows.map Grid.ofRows
theorem box30328_30_gram683_right_eq : splitChild? row30328Orientation.signs box30328_30_gram683_run0 0 0 0 5 (198286779212073) true = box30328_30_gram683_right := by decide +kernel

def box30328_30_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram247_right.bind (run row30328Orientation.signs 3 0x65b775a665a7))).map Grid.toRows)
def box30328_30_gram707_run0 : Option (Grid 12) := box30328_30_gram707_run0Rows.map Grid.ofRows
theorem box30328_30_gram707_run0_eq : (box30328_30_gram247_right.bind (run row30328Orientation.signs 3 0x65b775a665a7)) = box30328_30_gram707_run0 := by decide +kernel

theorem box30328_30_gram707_run : box30328_30_gram247_right.bind (run row30328Orientation.signs 3 0x65b775a665a7) = box30328_30_gram707_run0 :=
  box30328_30_gram707_run0_eq

def box30328_30_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram707_run0 0 0 0 5 (164604697760379) false).map Grid.toRows)
def box30328_30_gram707_left : Option (Grid 12) := box30328_30_gram707_leftRows.map Grid.ofRows
theorem box30328_30_gram707_left_eq : splitChild? row30328Orientation.signs box30328_30_gram707_run0 0 0 0 5 (164604697760379) false = box30328_30_gram707_left := by decide +kernel

def box30328_30_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram707_run0 0 0 0 5 (164604697760379) true).map Grid.toRows)
def box30328_30_gram707_right : Option (Grid 12) := box30328_30_gram707_rightRows.map Grid.ofRows
theorem box30328_30_gram707_right_eq : splitChild? row30328Orientation.signs box30328_30_gram707_run0 0 0 0 5 (164604697760379) true = box30328_30_gram707_right := by decide +kernel

theorem box30328_30_gram719_run : box30328_30_gram707_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram707_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram707_right

def box30328_30_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram707_right 0 0 0 7 (74785813889194) false).map Grid.toRows)
def box30328_30_gram719_left : Option (Grid 12) := box30328_30_gram719_leftRows.map Grid.ofRows
theorem box30328_30_gram719_left_eq : splitChild? row30328Orientation.signs box30328_30_gram707_right 0 0 0 7 (74785813889194) false = box30328_30_gram719_left := by decide +kernel

def box30328_30_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram707_right 0 0 0 7 (74785813889194) true).map Grid.toRows)
def box30328_30_gram719_right : Option (Grid 12) := box30328_30_gram719_rightRows.map Grid.ofRows
theorem box30328_30_gram719_right_eq : splitChild? row30328Orientation.signs box30328_30_gram707_right 0 0 0 7 (74785813889194) true = box30328_30_gram719_right := by decide +kernel

def box30328_30_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram719_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_30_gram737_run0 : Option (Grid 12) := box30328_30_gram737_run0Rows.map Grid.ofRows
theorem box30328_30_gram737_run0_eq : (box30328_30_gram719_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_30_gram737_run0 := by decide +kernel

theorem box30328_30_gram737_run : box30328_30_gram719_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_30_gram737_run0 :=
  box30328_30_gram737_run0_eq

def box30328_30_gram737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram737_run0 0 0 5 7 (-93275503996543) false).map Grid.toRows)
def box30328_30_gram737_left : Option (Grid 12) := box30328_30_gram737_leftRows.map Grid.ofRows
theorem box30328_30_gram737_left_eq : splitChild? row30328Orientation.signs box30328_30_gram737_run0 0 0 5 7 (-93275503996543) false = box30328_30_gram737_left := by decide +kernel

def box30328_30_gram737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram737_run0 0 0 5 7 (-93275503996543) true).map Grid.toRows)
def box30328_30_gram737_right : Option (Grid 12) := box30328_30_gram737_rightRows.map Grid.ofRows
theorem box30328_30_gram737_right_eq : splitChild? row30328Orientation.signs box30328_30_gram737_run0 0 0 5 7 (-93275503996543) true = box30328_30_gram737_right := by decide +kernel

def box30328_30_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram737_left.bind (run row30328Orientation.signs 4 0xb2a6a6b765b7ba75))).map Grid.toRows)
def box30328_30_gram738_run0 : Option (Grid 12) := box30328_30_gram738_run0Rows.map Grid.ofRows
theorem box30328_30_gram738_run0_eq : (box30328_30_gram737_left.bind (run row30328Orientation.signs 4 0xb2a6a6b765b7ba75)) = box30328_30_gram738_run0 := by decide +kernel

theorem box30328_30_gram738_run : box30328_30_gram737_left.bind (run row30328Orientation.signs 4 0xb2a6a6b765b7ba75) = box30328_30_gram738_run0 :=
  box30328_30_gram738_run0_eq

def box30328_30_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram738_run0 0 0 0 5 (187059418728175) false).map Grid.toRows)
def box30328_30_gram738_left : Option (Grid 12) := box30328_30_gram738_leftRows.map Grid.ofRows
theorem box30328_30_gram738_left_eq : splitChild? row30328Orientation.signs box30328_30_gram738_run0 0 0 0 5 (187059418728175) false = box30328_30_gram738_left := by decide +kernel

def box30328_30_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram738_run0 0 0 0 5 (187059418728175) true).map Grid.toRows)
def box30328_30_gram738_right : Option (Grid 12) := box30328_30_gram738_rightRows.map Grid.ofRows
theorem box30328_30_gram738_right_eq : splitChild? row30328Orientation.signs box30328_30_gram738_run0 0 0 0 5 (187059418728175) true = box30328_30_gram738_right := by decide +kernel

def box30328_30_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram246_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_30_gram770_run0 : Option (Grid 12) := box30328_30_gram770_run0Rows.map Grid.ofRows
theorem box30328_30_gram770_run0_eq : (box30328_30_gram246_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a0737230)) = box30328_30_gram770_run0 := by decide +kernel

theorem box30328_30_gram770_run : box30328_30_gram246_right.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a0737230) = box30328_30_gram770_run0 :=
  box30328_30_gram770_run0_eq

def box30328_30_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram770_run0 0 0 5 7 (-130187367424638) false).map Grid.toRows)
def box30328_30_gram770_left : Option (Grid 12) := box30328_30_gram770_leftRows.map Grid.ofRows
theorem box30328_30_gram770_left_eq : splitChild? row30328Orientation.signs box30328_30_gram770_run0 0 0 5 7 (-130187367424638) false = box30328_30_gram770_left := by decide +kernel

def box30328_30_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram770_run0 0 0 5 7 (-130187367424638) true).map Grid.toRows)
def box30328_30_gram770_right : Option (Grid 12) := box30328_30_gram770_rightRows.map Grid.ofRows
theorem box30328_30_gram770_right_eq : splitChild? row30328Orientation.signs box30328_30_gram770_run0 0 0 5 7 (-130187367424638) true = box30328_30_gram770_right := by decide +kernel

def box30328_30_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram770_left.bind (run row30328Orientation.signs 1 0x6572))).map Grid.toRows)
def box30328_30_gram771_run0 : Option (Grid 12) := box30328_30_gram771_run0Rows.map Grid.ofRows
theorem box30328_30_gram771_run0_eq : (box30328_30_gram770_left.bind (run row30328Orientation.signs 1 0x6572)) = box30328_30_gram771_run0 := by decide +kernel

theorem box30328_30_gram771_run : box30328_30_gram770_left.bind (run row30328Orientation.signs 1 0x6572) = box30328_30_gram771_run0 :=
  box30328_30_gram771_run0_eq

def box30328_30_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram771_run0 0 0 0 5 (164604697760379) false).map Grid.toRows)
def box30328_30_gram771_left : Option (Grid 12) := box30328_30_gram771_leftRows.map Grid.ofRows
theorem box30328_30_gram771_left_eq : splitChild? row30328Orientation.signs box30328_30_gram771_run0 0 0 0 5 (164604697760379) false = box30328_30_gram771_left := by decide +kernel

def box30328_30_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram771_run0 0 0 0 5 (164604697760379) true).map Grid.toRows)
def box30328_30_gram771_right : Option (Grid 12) := box30328_30_gram771_rightRows.map Grid.ofRows
theorem box30328_30_gram771_right_eq : splitChild? row30328Orientation.signs box30328_30_gram771_run0 0 0 0 5 (164604697760379) true = box30328_30_gram771_right := by decide +kernel

theorem box30328_30_gram772_run : box30328_30_gram771_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram771_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram771_left

def box30328_30_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram771_left 0 0 0 7 (164604697760379) false).map Grid.toRows)
def box30328_30_gram772_left : Option (Grid 12) := box30328_30_gram772_leftRows.map Grid.ofRows
theorem box30328_30_gram772_left_eq : splitChild? row30328Orientation.signs box30328_30_gram771_left 0 0 0 7 (164604697760379) false = box30328_30_gram772_left := by decide +kernel

def box30328_30_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram771_left 0 0 0 7 (164604697760379) true).map Grid.toRows)
def box30328_30_gram772_right : Option (Grid 12) := box30328_30_gram772_rightRows.map Grid.ofRows
theorem box30328_30_gram772_right_eq : splitChild? row30328Orientation.signs box30328_30_gram771_left 0 0 0 7 (164604697760379) true = box30328_30_gram772_right := by decide +kernel

def box30328_30_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram772_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_30_gram773_run0 : Option (Grid 12) := box30328_30_gram773_run0Rows.map Grid.ofRows
theorem box30328_30_gram773_run0_eq : (box30328_30_gram772_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_30_gram773_run0 := by decide +kernel

theorem box30328_30_gram773_run : box30328_30_gram772_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_30_gram773_run0 :=
  box30328_30_gram773_run0_eq

def box30328_30_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram773_run0 0 0 5 7 (-169850753560305) false).map Grid.toRows)
def box30328_30_gram773_left : Option (Grid 12) := box30328_30_gram773_leftRows.map Grid.ofRows
theorem box30328_30_gram773_left_eq : splitChild? row30328Orientation.signs box30328_30_gram773_run0 0 0 5 7 (-169850753560305) false = box30328_30_gram773_left := by decide +kernel

def box30328_30_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram773_run0 0 0 5 7 (-169850753560305) true).map Grid.toRows)
def box30328_30_gram773_right : Option (Grid 12) := box30328_30_gram773_rightRows.map Grid.ofRows
theorem box30328_30_gram773_right_eq : splitChild? row30328Orientation.signs box30328_30_gram773_run0 0 0 5 7 (-169850753560305) true = box30328_30_gram773_right := by decide +kernel

def box30328_30_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram773_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
def box30328_30_gram785_run0 : Option (Grid 12) := box30328_30_gram785_run0Rows.map Grid.ofRows
theorem box30328_30_gram785_run0_eq : (box30328_30_gram773_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_30_gram785_run0 := by decide +kernel

theorem box30328_30_gram785_run : box30328_30_gram773_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_30_gram785_run0 :=
  box30328_30_gram785_run0_eq

def box30328_30_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram785_run0 0 0 0 5 (142149976792583) false).map Grid.toRows)
def box30328_30_gram785_left : Option (Grid 12) := box30328_30_gram785_leftRows.map Grid.ofRows
theorem box30328_30_gram785_left_eq : splitChild? row30328Orientation.signs box30328_30_gram785_run0 0 0 0 5 (142149976792583) false = box30328_30_gram785_left := by decide +kernel

def box30328_30_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram785_run0 0 0 0 5 (142149976792583) true).map Grid.toRows)
def box30328_30_gram785_right : Option (Grid 12) := box30328_30_gram785_rightRows.map Grid.ofRows
theorem box30328_30_gram785_right_eq : splitChild? row30328Orientation.signs box30328_30_gram785_run0 0 0 0 5 (142149976792583) true = box30328_30_gram785_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
