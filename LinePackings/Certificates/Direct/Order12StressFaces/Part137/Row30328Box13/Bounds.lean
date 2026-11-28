module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (206189216533576, 206373934487043)))).map Grid.toRows)
def box30328_13_start : Option (Grid 12) := box30328_13_startRows.map Grid.ofRows
theorem box30328_13_start_eq : (some (angleStart row30328Pattern row30328Cuts (206189216533576, 206373934487043))) = box30328_13_start := by decide +kernel

theorem box30328_13_gram0_run : box30328_13_start.bind (run row30328Orientation.signs 0 0x0) = box30328_13_start :=
  run_from_zero row30328Orientation.signs 0 box30328_13_start

def box30328_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_start 0 0 0 5 (113489523412052) false).map Grid.toRows)
def box30328_13_gram0_left : Option (Grid 12) := box30328_13_gram0_leftRows.map Grid.ofRows
theorem box30328_13_gram0_left_eq : splitChild? row30328Orientation.signs box30328_13_start 0 0 0 5 (113489523412052) false = box30328_13_gram0_left := by decide +kernel

def box30328_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_start 0 0 0 5 (113489523412052) true).map Grid.toRows)
def box30328_13_gram0_right : Option (Grid 12) := box30328_13_gram0_rightRows.map Grid.ofRows
theorem box30328_13_gram0_right_eq : splitChild? row30328Orientation.signs box30328_13_start 0 0 0 5 (113489523412052) true = box30328_13_gram0_right := by decide +kernel

def box30328_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram0_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
def box30328_13_gram1_run0 : Option (Grid 12) := box30328_13_gram1_run0Rows.map Grid.ofRows
theorem box30328_13_gram1_run0_eq : (box30328_13_gram0_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_13_gram1_run0 := by decide +kernel

theorem box30328_13_gram1_run : box30328_13_gram0_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_13_gram1_run0 :=
  box30328_13_gram1_run0_eq

def box30328_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram1_run0 0 0 0 7 (113489523412052) false).map Grid.toRows)
def box30328_13_gram1_left : Option (Grid 12) := box30328_13_gram1_leftRows.map Grid.ofRows
theorem box30328_13_gram1_left_eq : splitChild? row30328Orientation.signs box30328_13_gram1_run0 0 0 0 7 (113489523412052) false = box30328_13_gram1_left := by decide +kernel

def box30328_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram1_run0 0 0 0 7 (113489523412052) true).map Grid.toRows)
def box30328_13_gram1_right : Option (Grid 12) := box30328_13_gram1_rightRows.map Grid.ofRows
theorem box30328_13_gram1_right_eq : splitChild? row30328Orientation.signs box30328_13_gram1_run0 0 0 0 7 (113489523412052) true = box30328_13_gram1_right := by decide +kernel

theorem box30328_13_gram2_run : box30328_13_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram1_left

def box30328_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram1_left 0 0 5 7 (-118623741222094) false).map Grid.toRows)
def box30328_13_gram2_left : Option (Grid 12) := box30328_13_gram2_leftRows.map Grid.ofRows
theorem box30328_13_gram2_left_eq : splitChild? row30328Orientation.signs box30328_13_gram1_left 0 0 5 7 (-118623741222094) false = box30328_13_gram2_left := by decide +kernel

def box30328_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram1_left 0 0 5 7 (-118623741222094) true).map Grid.toRows)
def box30328_13_gram2_right : Option (Grid 12) := box30328_13_gram2_rightRows.map Grid.ofRows
theorem box30328_13_gram2_right_eq : splitChild? row30328Orientation.signs box30328_13_gram1_left 0 0 5 7 (-118623741222094) true = box30328_13_gram2_right := by decide +kernel

theorem box30328_13_gram3_run : box30328_13_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram2_left

def box30328_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram2_left 0 0 0 5 (67047317874557) false).map Grid.toRows)
def box30328_13_gram3_left : Option (Grid 12) := box30328_13_gram3_leftRows.map Grid.ofRows
theorem box30328_13_gram3_left_eq : splitChild? row30328Orientation.signs box30328_13_gram2_left 0 0 0 5 (67047317874557) false = box30328_13_gram3_left := by decide +kernel

def box30328_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram2_left 0 0 0 5 (67047317874557) true).map Grid.toRows)
def box30328_13_gram3_right : Option (Grid 12) := box30328_13_gram3_rightRows.map Grid.ofRows
theorem box30328_13_gram3_right_eq : splitChild? row30328Orientation.signs box30328_13_gram2_left 0 0 0 5 (67047317874557) true = box30328_13_gram3_right := by decide +kernel

def box30328_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_13_gram53_run0 : Option (Grid 12) := box30328_13_gram53_run0Rows.map Grid.ofRows
theorem box30328_13_gram53_run0_eq : (box30328_13_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_13_gram53_run0 := by decide +kernel

theorem box30328_13_gram53_run : box30328_13_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_13_gram53_run0 :=
  box30328_13_gram53_run0_eq

def box30328_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram53_run0 0 0 5 7 (-118623741222094) false).map Grid.toRows)
def box30328_13_gram53_left : Option (Grid 12) := box30328_13_gram53_leftRows.map Grid.ofRows
theorem box30328_13_gram53_left_eq : splitChild? row30328Orientation.signs box30328_13_gram53_run0 0 0 5 7 (-118623741222094) false = box30328_13_gram53_left := by decide +kernel

def box30328_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram53_run0 0 0 5 7 (-118623741222094) true).map Grid.toRows)
def box30328_13_gram53_right : Option (Grid 12) := box30328_13_gram53_rightRows.map Grid.ofRows
theorem box30328_13_gram53_right_eq : splitChild? row30328Orientation.signs box30328_13_gram53_run0 0 0 5 7 (-118623741222094) true = box30328_13_gram53_right := by decide +kernel

def box30328_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram53_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_13_gram54_run0 : Option (Grid 12) := box30328_13_gram54_run0Rows.map Grid.ofRows
theorem box30328_13_gram54_run0_eq : (box30328_13_gram53_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_13_gram54_run0 := by decide +kernel

theorem box30328_13_gram54_run : box30328_13_gram53_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_13_gram54_run0 :=
  box30328_13_gram54_run0_eq

def box30328_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram54_run0 0 0 0 7 (159931728949547) false).map Grid.toRows)
def box30328_13_gram54_left : Option (Grid 12) := box30328_13_gram54_leftRows.map Grid.ofRows
theorem box30328_13_gram54_left_eq : splitChild? row30328Orientation.signs box30328_13_gram54_run0 0 0 0 7 (159931728949547) false = box30328_13_gram54_left := by decide +kernel

def box30328_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram54_run0 0 0 0 7 (159931728949547) true).map Grid.toRows)
def box30328_13_gram54_right : Option (Grid 12) := box30328_13_gram54_rightRows.map Grid.ofRows
theorem box30328_13_gram54_right_eq : splitChild? row30328Orientation.signs box30328_13_gram54_run0 0 0 0 7 (159931728949547) true = box30328_13_gram54_right := by decide +kernel

def box30328_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram54_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_13_gram55_run0 : Option (Grid 12) := box30328_13_gram55_run0Rows.map Grid.ofRows
theorem box30328_13_gram55_run0_eq : (box30328_13_gram54_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_13_gram55_run0 := by decide +kernel

theorem box30328_13_gram55_run : box30328_13_gram54_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_13_gram55_run0 :=
  box30328_13_gram55_run0_eq

def box30328_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram55_run0 0 0 0 5 (67047317874557) false).map Grid.toRows)
def box30328_13_gram55_left : Option (Grid 12) := box30328_13_gram55_leftRows.map Grid.ofRows
theorem box30328_13_gram55_left_eq : splitChild? row30328Orientation.signs box30328_13_gram55_run0 0 0 0 5 (67047317874557) false = box30328_13_gram55_left := by decide +kernel

def box30328_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram55_run0 0 0 0 5 (67047317874557) true).map Grid.toRows)
def box30328_13_gram55_right : Option (Grid 12) := box30328_13_gram55_rightRows.map Grid.ofRows
theorem box30328_13_gram55_right_eq : splitChild? row30328Orientation.signs box30328_13_gram55_run0 0 0 0 5 (67047317874557) true = box30328_13_gram55_right := by decide +kernel

theorem box30328_13_gram100_run : box30328_13_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram0_right

def box30328_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram0_right 0 0 0 7 (113489523412052) false).map Grid.toRows)
def box30328_13_gram100_left : Option (Grid 12) := box30328_13_gram100_leftRows.map Grid.ofRows
theorem box30328_13_gram100_left_eq : splitChild? row30328Orientation.signs box30328_13_gram0_right 0 0 0 7 (113489523412052) false = box30328_13_gram100_left := by decide +kernel

def box30328_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram0_right 0 0 0 7 (113489523412052) true).map Grid.toRows)
def box30328_13_gram100_right : Option (Grid 12) := box30328_13_gram100_rightRows.map Grid.ofRows
theorem box30328_13_gram100_right_eq : splitChild? row30328Orientation.signs box30328_13_gram0_right 0 0 0 7 (113489523412052) true = box30328_13_gram100_right := by decide +kernel

theorem box30328_13_gram101_run : box30328_13_gram100_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram100_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram100_left

def box30328_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram100_left 0 0 5 7 (-118623741222094) false).map Grid.toRows)
def box30328_13_gram101_left : Option (Grid 12) := box30328_13_gram101_leftRows.map Grid.ofRows
theorem box30328_13_gram101_left_eq : splitChild? row30328Orientation.signs box30328_13_gram100_left 0 0 5 7 (-118623741222094) false = box30328_13_gram101_left := by decide +kernel

def box30328_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram100_left 0 0 5 7 (-118623741222094) true).map Grid.toRows)
def box30328_13_gram101_right : Option (Grid 12) := box30328_13_gram101_rightRows.map Grid.ofRows
theorem box30328_13_gram101_right_eq : splitChild? row30328Orientation.signs box30328_13_gram100_left 0 0 5 7 (-118623741222094) true = box30328_13_gram101_right := by decide +kernel

theorem box30328_13_gram102_run : box30328_13_gram101_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram101_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram101_left

def box30328_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram101_left 0 0 0 5 (159931728949547) false).map Grid.toRows)
def box30328_13_gram102_left : Option (Grid 12) := box30328_13_gram102_leftRows.map Grid.ofRows
theorem box30328_13_gram102_left_eq : splitChild? row30328Orientation.signs box30328_13_gram101_left 0 0 0 5 (159931728949547) false = box30328_13_gram102_left := by decide +kernel

def box30328_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram101_left 0 0 0 5 (159931728949547) true).map Grid.toRows)
def box30328_13_gram102_right : Option (Grid 12) := box30328_13_gram102_rightRows.map Grid.ofRows
theorem box30328_13_gram102_right_eq : splitChild? row30328Orientation.signs box30328_13_gram101_left 0 0 0 5 (159931728949547) true = box30328_13_gram102_right := by decide +kernel

theorem box30328_13_gram103_run : box30328_13_gram102_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram102_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram102_left

def box30328_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram102_left 0 0 0 7 (67047317874557) false).map Grid.toRows)
def box30328_13_gram103_left : Option (Grid 12) := box30328_13_gram103_leftRows.map Grid.ofRows
theorem box30328_13_gram103_left_eq : splitChild? row30328Orientation.signs box30328_13_gram102_left 0 0 0 7 (67047317874557) false = box30328_13_gram103_left := by decide +kernel

def box30328_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram102_left 0 0 0 7 (67047317874557) true).map Grid.toRows)
def box30328_13_gram103_right : Option (Grid 12) := box30328_13_gram103_rightRows.map Grid.ofRows
theorem box30328_13_gram103_right_eq : splitChild? row30328Orientation.signs box30328_13_gram102_left 0 0 0 7 (67047317874557) true = box30328_13_gram103_right := by decide +kernel

theorem box30328_13_gram115_run : box30328_13_gram103_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram103_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram103_right

def box30328_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram103_right 0 0 5 7 (-162498837854569) false).map Grid.toRows)
def box30328_13_gram115_left : Option (Grid 12) := box30328_13_gram115_leftRows.map Grid.ofRows
theorem box30328_13_gram115_left_eq : splitChild? row30328Orientation.signs box30328_13_gram103_right 0 0 5 7 (-162498837854569) false = box30328_13_gram115_left := by decide +kernel

def box30328_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram103_right 0 0 5 7 (-162498837854569) true).map Grid.toRows)
def box30328_13_gram115_right : Option (Grid 12) := box30328_13_gram115_rightRows.map Grid.ofRows
theorem box30328_13_gram115_right_eq : splitChild? row30328Orientation.signs box30328_13_gram103_right 0 0 5 7 (-162498837854569) true = box30328_13_gram115_right := by decide +kernel

def box30328_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram115_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_13_gram116_run0 : Option (Grid 12) := box30328_13_gram116_run0Rows.map Grid.ofRows
theorem box30328_13_gram116_run0_eq : (box30328_13_gram115_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_13_gram116_run0 := by decide +kernel

theorem box30328_13_gram116_run : box30328_13_gram115_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_13_gram116_run0 :=
  box30328_13_gram116_run0_eq

def box30328_13_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram116_run0 0 0 0 5 (136710626180799) false).map Grid.toRows)
def box30328_13_gram116_left : Option (Grid 12) := box30328_13_gram116_leftRows.map Grid.ofRows
theorem box30328_13_gram116_left_eq : splitChild? row30328Orientation.signs box30328_13_gram116_run0 0 0 0 5 (136710626180799) false = box30328_13_gram116_left := by decide +kernel

def box30328_13_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram116_run0 0 0 0 5 (136710626180799) true).map Grid.toRows)
def box30328_13_gram116_right : Option (Grid 12) := box30328_13_gram116_rightRows.map Grid.ofRows
theorem box30328_13_gram116_right_eq : splitChild? row30328Orientation.signs box30328_13_gram116_run0 0 0 0 5 (136710626180799) true = box30328_13_gram116_right := by decide +kernel

def box30328_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram102_right.bind (run row30328Orientation.signs 2 0x61206052))).map Grid.toRows)
def box30328_13_gram182_run0 : Option (Grid 12) := box30328_13_gram182_run0Rows.map Grid.ofRows
theorem box30328_13_gram182_run0_eq : (box30328_13_gram102_right.bind (run row30328Orientation.signs 2 0x61206052)) = box30328_13_gram182_run0 := by decide +kernel

theorem box30328_13_gram182_run : box30328_13_gram102_right.bind (run row30328Orientation.signs 2 0x61206052) = box30328_13_gram182_run0 :=
  box30328_13_gram182_run0_eq

def box30328_13_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram182_run0 0 0 0 7 (67047317874557) false).map Grid.toRows)
def box30328_13_gram182_left : Option (Grid 12) := box30328_13_gram182_leftRows.map Grid.ofRows
theorem box30328_13_gram182_left_eq : splitChild? row30328Orientation.signs box30328_13_gram182_run0 0 0 0 7 (67047317874557) false = box30328_13_gram182_left := by decide +kernel

def box30328_13_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram182_run0 0 0 0 7 (67047317874557) true).map Grid.toRows)
def box30328_13_gram182_right : Option (Grid 12) := box30328_13_gram182_rightRows.map Grid.ofRows
theorem box30328_13_gram182_right_eq : splitChild? row30328Orientation.signs box30328_13_gram182_run0 0 0 0 7 (67047317874557) true = box30328_13_gram182_right := by decide +kernel

theorem box30328_13_gram183_run : box30328_13_gram182_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram182_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram182_left

def box30328_13_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram182_left 0 0 5 7 (-162498837854569) false).map Grid.toRows)
def box30328_13_gram183_left : Option (Grid 12) := box30328_13_gram183_leftRows.map Grid.ofRows
theorem box30328_13_gram183_left_eq : splitChild? row30328Orientation.signs box30328_13_gram182_left 0 0 5 7 (-162498837854569) false = box30328_13_gram183_left := by decide +kernel

def box30328_13_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram182_left 0 0 5 7 (-162498837854569) true).map Grid.toRows)
def box30328_13_gram183_right : Option (Grid 12) := box30328_13_gram183_rightRows.map Grid.ofRows
theorem box30328_13_gram183_right_eq : splitChild? row30328Orientation.signs box30328_13_gram182_left 0 0 5 7 (-162498837854569) true = box30328_13_gram183_right := by decide +kernel

def box30328_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram182_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_13_gram218_run0 : Option (Grid 12) := box30328_13_gram218_run0Rows.map Grid.ofRows
theorem box30328_13_gram218_run0_eq : (box30328_13_gram182_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_13_gram218_run0 := by decide +kernel

theorem box30328_13_gram218_run : box30328_13_gram182_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_13_gram218_run0 :=
  box30328_13_gram218_run0_eq

def box30328_13_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram218_run0 0 0 5 7 (-162498837854569) false).map Grid.toRows)
def box30328_13_gram218_left : Option (Grid 12) := box30328_13_gram218_leftRows.map Grid.ofRows
theorem box30328_13_gram218_left_eq : splitChild? row30328Orientation.signs box30328_13_gram218_run0 0 0 5 7 (-162498837854569) false = box30328_13_gram218_left := by decide +kernel

def box30328_13_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram218_run0 0 0 5 7 (-162498837854569) true).map Grid.toRows)
def box30328_13_gram218_right : Option (Grid 12) := box30328_13_gram218_rightRows.map Grid.ofRows
theorem box30328_13_gram218_right_eq : splitChild? row30328Orientation.signs box30328_13_gram218_run0 0 0 5 7 (-162498837854569) true = box30328_13_gram218_right := by decide +kernel

theorem box30328_13_gram242_run : box30328_13_gram218_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram218_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram218_right

def box30328_13_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram218_right 0 0 0 5 (183152831718295) false).map Grid.toRows)
def box30328_13_gram242_left : Option (Grid 12) := box30328_13_gram242_leftRows.map Grid.ofRows
theorem box30328_13_gram242_left_eq : splitChild? row30328Orientation.signs box30328_13_gram218_right 0 0 0 5 (183152831718295) false = box30328_13_gram242_left := by decide +kernel

def box30328_13_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram218_right 0 0 0 5 (183152831718295) true).map Grid.toRows)
def box30328_13_gram242_right : Option (Grid 12) := box30328_13_gram242_rightRows.map Grid.ofRows
theorem box30328_13_gram242_right_eq : splitChild? row30328Orientation.signs box30328_13_gram218_right 0 0 0 5 (183152831718295) true = box30328_13_gram242_right := by decide +kernel

def box30328_13_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram242_right.bind (run row30328Orientation.signs 2 0xb2512150))).map Grid.toRows)
def box30328_13_gram264_run0 : Option (Grid 12) := box30328_13_gram264_run0Rows.map Grid.ofRows
theorem box30328_13_gram264_run0_eq : (box30328_13_gram242_right.bind (run row30328Orientation.signs 2 0xb2512150)) = box30328_13_gram264_run0 := by decide +kernel

theorem box30328_13_gram264_run : box30328_13_gram242_right.bind (run row30328Orientation.signs 2 0xb2512150) = box30328_13_gram264_run0 :=
  box30328_13_gram264_run0_eq

def box30328_13_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram264_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
def box30328_13_gram264_left : Option (Grid 12) := box30328_13_gram264_leftRows.map Grid.ofRows
theorem box30328_13_gram264_left_eq : splitChild? row30328Orientation.signs box30328_13_gram264_run0 0 0 0 7 (90268420643304) false = box30328_13_gram264_left := by decide +kernel

def box30328_13_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram264_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
def box30328_13_gram264_right : Option (Grid 12) := box30328_13_gram264_rightRows.map Grid.ofRows
theorem box30328_13_gram264_right_eq : splitChild? row30328Orientation.signs box30328_13_gram264_run0 0 0 0 7 (90268420643304) true = box30328_13_gram264_right := by decide +kernel

def box30328_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram100_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_13_gram314_run0 : Option (Grid 12) := box30328_13_gram314_run0Rows.map Grid.ofRows
theorem box30328_13_gram314_run0_eq : (box30328_13_gram100_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_13_gram314_run0 := by decide +kernel

theorem box30328_13_gram314_run : box30328_13_gram100_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_13_gram314_run0 :=
  box30328_13_gram314_run0_eq

def box30328_13_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram314_run0 0 0 5 7 (-118623741222094) false).map Grid.toRows)
def box30328_13_gram314_left : Option (Grid 12) := box30328_13_gram314_leftRows.map Grid.ofRows
theorem box30328_13_gram314_left_eq : splitChild? row30328Orientation.signs box30328_13_gram314_run0 0 0 5 7 (-118623741222094) false = box30328_13_gram314_left := by decide +kernel

def box30328_13_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram314_run0 0 0 5 7 (-118623741222094) true).map Grid.toRows)
def box30328_13_gram314_right : Option (Grid 12) := box30328_13_gram314_rightRows.map Grid.ofRows
theorem box30328_13_gram314_right_eq : splitChild? row30328Orientation.signs box30328_13_gram314_run0 0 0 5 7 (-118623741222094) true = box30328_13_gram314_right := by decide +kernel

def box30328_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram314_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_13_gram315_run0 : Option (Grid 12) := box30328_13_gram315_run0Rows.map Grid.ofRows
theorem box30328_13_gram315_run0_eq : (box30328_13_gram314_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_13_gram315_run0 := by decide +kernel

theorem box30328_13_gram315_run : box30328_13_gram314_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_13_gram315_run0 :=
  box30328_13_gram315_run0_eq

def box30328_13_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram315_run0 0 0 0 5 (159931728949547) false).map Grid.toRows)
def box30328_13_gram315_left : Option (Grid 12) := box30328_13_gram315_leftRows.map Grid.ofRows
theorem box30328_13_gram315_left_eq : splitChild? row30328Orientation.signs box30328_13_gram315_run0 0 0 0 5 (159931728949547) false = box30328_13_gram315_left := by decide +kernel

def box30328_13_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram315_run0 0 0 0 5 (159931728949547) true).map Grid.toRows)
def box30328_13_gram315_right : Option (Grid 12) := box30328_13_gram315_rightRows.map Grid.ofRows
theorem box30328_13_gram315_right_eq : splitChild? row30328Orientation.signs box30328_13_gram315_run0 0 0 0 5 (159931728949547) true = box30328_13_gram315_right := by decide +kernel

theorem box30328_13_gram316_run : box30328_13_gram315_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram315_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram315_left

def box30328_13_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram315_left 0 0 0 7 (159931728949547) false).map Grid.toRows)
def box30328_13_gram316_left : Option (Grid 12) := box30328_13_gram316_leftRows.map Grid.ofRows
theorem box30328_13_gram316_left_eq : splitChild? row30328Orientation.signs box30328_13_gram315_left 0 0 0 7 (159931728949547) false = box30328_13_gram316_left := by decide +kernel

def box30328_13_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram315_left 0 0 0 7 (159931728949547) true).map Grid.toRows)
def box30328_13_gram316_right : Option (Grid 12) := box30328_13_gram316_rightRows.map Grid.ofRows
theorem box30328_13_gram316_right_eq : splitChild? row30328Orientation.signs box30328_13_gram315_left 0 0 0 7 (159931728949547) true = box30328_13_gram316_right := by decide +kernel

def box30328_13_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram316_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_13_gram317_run0 : Option (Grid 12) := box30328_13_gram317_run0Rows.map Grid.ofRows
theorem box30328_13_gram317_run0_eq : (box30328_13_gram316_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_13_gram317_run0 := by decide +kernel

theorem box30328_13_gram317_run : box30328_13_gram316_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_13_gram317_run0 :=
  box30328_13_gram317_run0_eq

def box30328_13_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram317_run0 0 0 5 7 (-162498837854569) false).map Grid.toRows)
def box30328_13_gram317_left : Option (Grid 12) := box30328_13_gram317_leftRows.map Grid.ofRows
theorem box30328_13_gram317_left_eq : splitChild? row30328Orientation.signs box30328_13_gram317_run0 0 0 5 7 (-162498837854569) false = box30328_13_gram317_left := by decide +kernel

def box30328_13_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram317_run0 0 0 5 7 (-162498837854569) true).map Grid.toRows)
def box30328_13_gram317_right : Option (Grid 12) := box30328_13_gram317_rightRows.map Grid.ofRows
theorem box30328_13_gram317_right_eq : splitChild? row30328Orientation.signs box30328_13_gram317_run0 0 0 5 7 (-162498837854569) true = box30328_13_gram317_right := by decide +kernel

def box30328_13_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram317_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_13_gram335_run0 : Option (Grid 12) := box30328_13_gram335_run0Rows.map Grid.ofRows
theorem box30328_13_gram335_run0_eq : (box30328_13_gram317_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_13_gram335_run0 := by decide +kernel

theorem box30328_13_gram335_run : box30328_13_gram317_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_13_gram335_run0 :=
  box30328_13_gram335_run0_eq

def box30328_13_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram335_run0 0 0 0 5 (136710626180799) false).map Grid.toRows)
def box30328_13_gram335_left : Option (Grid 12) := box30328_13_gram335_leftRows.map Grid.ofRows
theorem box30328_13_gram335_left_eq : splitChild? row30328Orientation.signs box30328_13_gram335_run0 0 0 0 5 (136710626180799) false = box30328_13_gram335_left := by decide +kernel

def box30328_13_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram335_run0 0 0 0 5 (136710626180799) true).map Grid.toRows)
def box30328_13_gram335_right : Option (Grid 12) := box30328_13_gram335_rightRows.map Grid.ofRows
theorem box30328_13_gram335_right_eq : splitChild? row30328Orientation.signs box30328_13_gram335_run0 0 0 0 5 (136710626180799) true = box30328_13_gram335_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
