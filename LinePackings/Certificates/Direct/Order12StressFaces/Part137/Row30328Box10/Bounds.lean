module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (205635062673177, 205819780626643)))).map Grid.toRows)
def box30328_10_start : Option (Grid 12) := box30328_10_startRows.map Grid.ofRows
theorem box30328_10_start_eq : (some (angleStart row30328Pattern row30328Cuts (205635062673177, 205819780626643))) = box30328_10_start := by decide +kernel

theorem box30328_10_gram0_run : box30328_10_start.bind (run row30328Orientation.signs 0 0x0) = box30328_10_start :=
  run_from_zero row30328Orientation.signs 0 box30328_10_start

def box30328_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_start 0 0 0 5 (112401667432164) false).map Grid.toRows)
def box30328_10_gram0_left : Option (Grid 12) := box30328_10_gram0_leftRows.map Grid.ofRows
theorem box30328_10_gram0_left_eq : splitChild? row30328Orientation.signs box30328_10_start 0 0 0 5 (112401667432164) false = box30328_10_gram0_left := by decide +kernel

def box30328_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_start 0 0 0 5 (112401667432164) true).map Grid.toRows)
def box30328_10_gram0_right : Option (Grid 12) := box30328_10_gram0_rightRows.map Grid.ofRows
theorem box30328_10_gram0_right_eq : splitChild? row30328Orientation.signs box30328_10_start 0 0 0 5 (112401667432164) true = box30328_10_gram0_right := by decide +kernel

def box30328_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150))).map Grid.toRows)
def box30328_10_gram1_run0 : Option (Grid 12) := box30328_10_gram1_run0Rows.map Grid.ofRows
theorem box30328_10_gram1_run0_eq : (box30328_10_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150)) = box30328_10_gram1_run0 := by decide +kernel

theorem box30328_10_gram1_run : box30328_10_gram0_left.bind (run row30328Orientation.signs 4 0x3120a052b0512150) = box30328_10_gram1_run0 :=
  box30328_10_gram1_run0_eq

def box30328_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram1_run0 0 0 0 7 (112401667432164) false).map Grid.toRows)
def box30328_10_gram1_left : Option (Grid 12) := box30328_10_gram1_leftRows.map Grid.ofRows
theorem box30328_10_gram1_left_eq : splitChild? row30328Orientation.signs box30328_10_gram1_run0 0 0 0 7 (112401667432164) false = box30328_10_gram1_left := by decide +kernel

def box30328_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram1_run0 0 0 0 7 (112401667432164) true).map Grid.toRows)
def box30328_10_gram1_right : Option (Grid 12) := box30328_10_gram1_rightRows.map Grid.ofRows
theorem box30328_10_gram1_right_eq : splitChild? row30328Orientation.signs box30328_10_gram1_run0 0 0 0 7 (112401667432164) true = box30328_10_gram1_right := by decide +kernel

def box30328_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_10_gram43_run0 : Option (Grid 12) := box30328_10_gram43_run0Rows.map Grid.ofRows
theorem box30328_10_gram43_run0_eq : (box30328_10_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_10_gram43_run0 := by decide +kernel

theorem box30328_10_gram43_run : box30328_10_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_10_gram43_run0 :=
  box30328_10_gram43_run0_eq

def box30328_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram43_run0 0 0 5 7 (-116802910961758) false).map Grid.toRows)
def box30328_10_gram43_left : Option (Grid 12) := box30328_10_gram43_leftRows.map Grid.ofRows
theorem box30328_10_gram43_left_eq : splitChild? row30328Orientation.signs box30328_10_gram43_run0 0 0 5 7 (-116802910961758) false = box30328_10_gram43_left := by decide +kernel

def box30328_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram43_run0 0 0 5 7 (-116802910961758) true).map Grid.toRows)
def box30328_10_gram43_right : Option (Grid 12) := box30328_10_gram43_rightRows.map Grid.ofRows
theorem box30328_10_gram43_right_eq : splitChild? row30328Orientation.signs box30328_10_gram43_run0 0 0 5 7 (-116802910961758) true = box30328_10_gram43_right := by decide +kernel

def box30328_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram43_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_10_gram44_run0 : Option (Grid 12) := box30328_10_gram44_run0Rows.map Grid.ofRows
theorem box30328_10_gram44_run0_eq : (box30328_10_gram43_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_10_gram44_run0 := by decide +kernel

theorem box30328_10_gram44_run : box30328_10_gram43_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_10_gram44_run0 :=
  box30328_10_gram44_run0_eq

def box30328_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram44_run0 0 0 0 7 (159110724029403) false).map Grid.toRows)
def box30328_10_gram44_left : Option (Grid 12) := box30328_10_gram44_leftRows.map Grid.ofRows
theorem box30328_10_gram44_left_eq : splitChild? row30328Orientation.signs box30328_10_gram44_run0 0 0 0 7 (159110724029403) false = box30328_10_gram44_left := by decide +kernel

def box30328_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram44_run0 0 0 0 7 (159110724029403) true).map Grid.toRows)
def box30328_10_gram44_right : Option (Grid 12) := box30328_10_gram44_rightRows.map Grid.ofRows
theorem box30328_10_gram44_right_eq : splitChild? row30328Orientation.signs box30328_10_gram44_run0 0 0 0 7 (159110724029403) true = box30328_10_gram44_right := by decide +kernel

theorem box30328_10_gram82_run : box30328_10_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram0_right

def box30328_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram0_right 0 0 0 7 (112401667432164) false).map Grid.toRows)
def box30328_10_gram82_left : Option (Grid 12) := box30328_10_gram82_leftRows.map Grid.ofRows
theorem box30328_10_gram82_left_eq : splitChild? row30328Orientation.signs box30328_10_gram0_right 0 0 0 7 (112401667432164) false = box30328_10_gram82_left := by decide +kernel

def box30328_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram0_right 0 0 0 7 (112401667432164) true).map Grid.toRows)
def box30328_10_gram82_right : Option (Grid 12) := box30328_10_gram82_rightRows.map Grid.ofRows
theorem box30328_10_gram82_right_eq : splitChild? row30328Orientation.signs box30328_10_gram0_right 0 0 0 7 (112401667432164) true = box30328_10_gram82_right := by decide +kernel

theorem box30328_10_gram83_run : box30328_10_gram82_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram82_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram82_left

def box30328_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram82_left 0 0 5 7 (-116802910961758) false).map Grid.toRows)
def box30328_10_gram83_left : Option (Grid 12) := box30328_10_gram83_leftRows.map Grid.ofRows
theorem box30328_10_gram83_left_eq : splitChild? row30328Orientation.signs box30328_10_gram82_left 0 0 5 7 (-116802910961758) false = box30328_10_gram83_left := by decide +kernel

def box30328_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram82_left 0 0 5 7 (-116802910961758) true).map Grid.toRows)
def box30328_10_gram83_right : Option (Grid 12) := box30328_10_gram83_rightRows.map Grid.ofRows
theorem box30328_10_gram83_right_eq : splitChild? row30328Orientation.signs box30328_10_gram82_left 0 0 5 7 (-116802910961758) true = box30328_10_gram83_right := by decide +kernel

theorem box30328_10_gram84_run : box30328_10_gram83_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram83_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram83_left

def box30328_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram83_left 0 0 0 5 (159110724029403) false).map Grid.toRows)
def box30328_10_gram84_left : Option (Grid 12) := box30328_10_gram84_leftRows.map Grid.ofRows
theorem box30328_10_gram84_left_eq : splitChild? row30328Orientation.signs box30328_10_gram83_left 0 0 0 5 (159110724029403) false = box30328_10_gram84_left := by decide +kernel

def box30328_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram83_left 0 0 0 5 (159110724029403) true).map Grid.toRows)
def box30328_10_gram84_right : Option (Grid 12) := box30328_10_gram84_rightRows.map Grid.ofRows
theorem box30328_10_gram84_right_eq : splitChild? row30328Orientation.signs box30328_10_gram83_left 0 0 0 5 (159110724029403) true = box30328_10_gram84_right := by decide +kernel

def box30328_10_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram84_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_10_gram85_run0 : Option (Grid 12) := box30328_10_gram85_run0Rows.map Grid.ofRows
theorem box30328_10_gram85_run0_eq : (box30328_10_gram84_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_10_gram85_run0 := by decide +kernel

theorem box30328_10_gram85_run : box30328_10_gram84_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_10_gram85_run0 :=
  box30328_10_gram85_run0_eq

def box30328_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram85_run0 0 0 0 7 (65692610834925) false).map Grid.toRows)
def box30328_10_gram85_left : Option (Grid 12) := box30328_10_gram85_leftRows.map Grid.ofRows
theorem box30328_10_gram85_left_eq : splitChild? row30328Orientation.signs box30328_10_gram85_run0 0 0 0 7 (65692610834925) false = box30328_10_gram85_left := by decide +kernel

def box30328_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram85_run0 0 0 0 7 (65692610834925) true).map Grid.toRows)
def box30328_10_gram85_right : Option (Grid 12) := box30328_10_gram85_rightRows.map Grid.ofRows
theorem box30328_10_gram85_right_eq : splitChild? row30328Orientation.signs box30328_10_gram85_run0 0 0 0 7 (65692610834925) true = box30328_10_gram85_right := by decide +kernel

theorem box30328_10_gram95_run : box30328_10_gram85_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram85_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram85_right

def box30328_10_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram85_right 0 0 5 7 (-161311345794201) false).map Grid.toRows)
def box30328_10_gram95_left : Option (Grid 12) := box30328_10_gram95_leftRows.map Grid.ofRows
theorem box30328_10_gram95_left_eq : splitChild? row30328Orientation.signs box30328_10_gram85_right 0 0 5 7 (-161311345794201) false = box30328_10_gram95_left := by decide +kernel

def box30328_10_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram85_right 0 0 5 7 (-161311345794201) true).map Grid.toRows)
def box30328_10_gram95_right : Option (Grid 12) := box30328_10_gram95_rightRows.map Grid.ofRows
theorem box30328_10_gram95_right_eq : splitChild? row30328Orientation.signs box30328_10_gram85_right 0 0 5 7 (-161311345794201) true = box30328_10_gram95_right := by decide +kernel

def box30328_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram95_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_10_gram96_run0 : Option (Grid 12) := box30328_10_gram96_run0Rows.map Grid.ofRows
theorem box30328_10_gram96_run0_eq : (box30328_10_gram95_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_10_gram96_run0 := by decide +kernel

theorem box30328_10_gram96_run : box30328_10_gram95_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_10_gram96_run0 :=
  box30328_10_gram96_run0_eq

def box30328_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram96_run0 0 0 0 5 (135756195730783) false).map Grid.toRows)
def box30328_10_gram96_left : Option (Grid 12) := box30328_10_gram96_leftRows.map Grid.ofRows
theorem box30328_10_gram96_left_eq : splitChild? row30328Orientation.signs box30328_10_gram96_run0 0 0 0 5 (135756195730783) false = box30328_10_gram96_left := by decide +kernel

def box30328_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram96_run0 0 0 0 5 (135756195730783) true).map Grid.toRows)
def box30328_10_gram96_right : Option (Grid 12) := box30328_10_gram96_rightRows.map Grid.ofRows
theorem box30328_10_gram96_right_eq : splitChild? row30328Orientation.signs box30328_10_gram96_run0 0 0 0 5 (135756195730783) true = box30328_10_gram96_right := by decide +kernel

theorem box30328_10_gram150_run : box30328_10_gram84_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram84_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram84_right

def box30328_10_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram84_right 0 0 0 7 (65692610834925) false).map Grid.toRows)
def box30328_10_gram150_left : Option (Grid 12) := box30328_10_gram150_leftRows.map Grid.ofRows
theorem box30328_10_gram150_left_eq : splitChild? row30328Orientation.signs box30328_10_gram84_right 0 0 0 7 (65692610834925) false = box30328_10_gram150_left := by decide +kernel

def box30328_10_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram84_right 0 0 0 7 (65692610834925) true).map Grid.toRows)
def box30328_10_gram150_right : Option (Grid 12) := box30328_10_gram150_rightRows.map Grid.ofRows
theorem box30328_10_gram150_right_eq : splitChild? row30328Orientation.signs box30328_10_gram84_right 0 0 0 7 (65692610834925) true = box30328_10_gram150_right := by decide +kernel

def box30328_10_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram150_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_10_gram182_run0 : Option (Grid 12) := box30328_10_gram182_run0Rows.map Grid.ofRows
theorem box30328_10_gram182_run0_eq : (box30328_10_gram150_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_10_gram182_run0 := by decide +kernel

theorem box30328_10_gram182_run : box30328_10_gram150_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_10_gram182_run0 :=
  box30328_10_gram182_run0_eq

def box30328_10_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram182_run0 0 0 5 7 (-161311345794201) false).map Grid.toRows)
def box30328_10_gram182_left : Option (Grid 12) := box30328_10_gram182_leftRows.map Grid.ofRows
theorem box30328_10_gram182_left_eq : splitChild? row30328Orientation.signs box30328_10_gram182_run0 0 0 5 7 (-161311345794201) false = box30328_10_gram182_left := by decide +kernel

def box30328_10_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram182_run0 0 0 5 7 (-161311345794201) true).map Grid.toRows)
def box30328_10_gram182_right : Option (Grid 12) := box30328_10_gram182_rightRows.map Grid.ofRows
theorem box30328_10_gram182_right_eq : splitChild? row30328Orientation.signs box30328_10_gram182_run0 0 0 5 7 (-161311345794201) true = box30328_10_gram182_right := by decide +kernel

theorem box30328_10_gram204_run : box30328_10_gram182_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram182_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram182_right

def box30328_10_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram182_right 0 0 0 5 (182465252328023) false).map Grid.toRows)
def box30328_10_gram204_left : Option (Grid 12) := box30328_10_gram204_leftRows.map Grid.ofRows
theorem box30328_10_gram204_left_eq : splitChild? row30328Orientation.signs box30328_10_gram182_right 0 0 0 5 (182465252328023) false = box30328_10_gram204_left := by decide +kernel

def box30328_10_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram182_right 0 0 0 5 (182465252328023) true).map Grid.toRows)
def box30328_10_gram204_right : Option (Grid 12) := box30328_10_gram204_rightRows.map Grid.ofRows
theorem box30328_10_gram204_right_eq : splitChild? row30328Orientation.signs box30328_10_gram182_right 0 0 0 5 (182465252328023) true = box30328_10_gram204_right := by decide +kernel

def box30328_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram204_right.bind (run row30328Orientation.signs 2 0xb2512150))).map Grid.toRows)
def box30328_10_gram224_run0 : Option (Grid 12) := box30328_10_gram224_run0Rows.map Grid.ofRows
theorem box30328_10_gram224_run0_eq : (box30328_10_gram204_right.bind (run row30328Orientation.signs 2 0xb2512150)) = box30328_10_gram224_run0 := by decide +kernel

theorem box30328_10_gram224_run : box30328_10_gram204_right.bind (run row30328Orientation.signs 2 0xb2512150) = box30328_10_gram224_run0 :=
  box30328_10_gram224_run0_eq

def box30328_10_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram224_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
def box30328_10_gram224_left : Option (Grid 12) := box30328_10_gram224_leftRows.map Grid.ofRows
theorem box30328_10_gram224_left_eq : splitChild? row30328Orientation.signs box30328_10_gram224_run0 0 0 0 7 (89047139133544) false = box30328_10_gram224_left := by decide +kernel

def box30328_10_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram224_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
def box30328_10_gram224_right : Option (Grid 12) := box30328_10_gram224_rightRows.map Grid.ofRows
theorem box30328_10_gram224_right_eq : splitChild? row30328Orientation.signs box30328_10_gram224_run0 0 0 0 7 (89047139133544) true = box30328_10_gram224_right := by decide +kernel

def box30328_10_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram82_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_10_gram264_run0 : Option (Grid 12) := box30328_10_gram264_run0Rows.map Grid.ofRows
theorem box30328_10_gram264_run0_eq : (box30328_10_gram82_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_10_gram264_run0 := by decide +kernel

theorem box30328_10_gram264_run : box30328_10_gram82_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_10_gram264_run0 :=
  box30328_10_gram264_run0_eq

def box30328_10_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram264_run0 0 0 5 7 (-116802910961758) false).map Grid.toRows)
def box30328_10_gram264_left : Option (Grid 12) := box30328_10_gram264_leftRows.map Grid.ofRows
theorem box30328_10_gram264_left_eq : splitChild? row30328Orientation.signs box30328_10_gram264_run0 0 0 5 7 (-116802910961758) false = box30328_10_gram264_left := by decide +kernel

def box30328_10_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram264_run0 0 0 5 7 (-116802910961758) true).map Grid.toRows)
def box30328_10_gram264_right : Option (Grid 12) := box30328_10_gram264_rightRows.map Grid.ofRows
theorem box30328_10_gram264_right_eq : splitChild? row30328Orientation.signs box30328_10_gram264_run0 0 0 5 7 (-116802910961758) true = box30328_10_gram264_right := by decide +kernel

def box30328_10_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram264_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_10_gram265_run0 : Option (Grid 12) := box30328_10_gram265_run0Rows.map Grid.ofRows
theorem box30328_10_gram265_run0_eq : (box30328_10_gram264_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_10_gram265_run0 := by decide +kernel

theorem box30328_10_gram265_run : box30328_10_gram264_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_10_gram265_run0 :=
  box30328_10_gram265_run0_eq

def box30328_10_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram265_run0 0 0 0 5 (159110724029403) false).map Grid.toRows)
def box30328_10_gram265_left : Option (Grid 12) := box30328_10_gram265_leftRows.map Grid.ofRows
theorem box30328_10_gram265_left_eq : splitChild? row30328Orientation.signs box30328_10_gram265_run0 0 0 0 5 (159110724029403) false = box30328_10_gram265_left := by decide +kernel

def box30328_10_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram265_run0 0 0 0 5 (159110724029403) true).map Grid.toRows)
def box30328_10_gram265_right : Option (Grid 12) := box30328_10_gram265_rightRows.map Grid.ofRows
theorem box30328_10_gram265_right_eq : splitChild? row30328Orientation.signs box30328_10_gram265_run0 0 0 0 5 (159110724029403) true = box30328_10_gram265_right := by decide +kernel

theorem box30328_10_gram266_run : box30328_10_gram265_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram265_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram265_left

def box30328_10_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram265_left 0 0 0 7 (159110724029403) false).map Grid.toRows)
def box30328_10_gram266_left : Option (Grid 12) := box30328_10_gram266_leftRows.map Grid.ofRows
theorem box30328_10_gram266_left_eq : splitChild? row30328Orientation.signs box30328_10_gram265_left 0 0 0 7 (159110724029403) false = box30328_10_gram266_left := by decide +kernel

def box30328_10_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram265_left 0 0 0 7 (159110724029403) true).map Grid.toRows)
def box30328_10_gram266_right : Option (Grid 12) := box30328_10_gram266_rightRows.map Grid.ofRows
theorem box30328_10_gram266_right_eq : splitChild? row30328Orientation.signs box30328_10_gram265_left 0 0 0 7 (159110724029403) true = box30328_10_gram266_right := by decide +kernel

def box30328_10_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram266_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_10_gram267_run0 : Option (Grid 12) := box30328_10_gram267_run0Rows.map Grid.ofRows
theorem box30328_10_gram267_run0_eq : (box30328_10_gram266_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_10_gram267_run0 := by decide +kernel

theorem box30328_10_gram267_run : box30328_10_gram266_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_10_gram267_run0 :=
  box30328_10_gram267_run0_eq

def box30328_10_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram267_run0 0 0 5 7 (-161311345794201) false).map Grid.toRows)
def box30328_10_gram267_left : Option (Grid 12) := box30328_10_gram267_leftRows.map Grid.ofRows
theorem box30328_10_gram267_left_eq : splitChild? row30328Orientation.signs box30328_10_gram267_run0 0 0 5 7 (-161311345794201) false = box30328_10_gram267_left := by decide +kernel

def box30328_10_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram267_run0 0 0 5 7 (-161311345794201) true).map Grid.toRows)
def box30328_10_gram267_right : Option (Grid 12) := box30328_10_gram267_rightRows.map Grid.ofRows
theorem box30328_10_gram267_right_eq : splitChild? row30328Orientation.signs box30328_10_gram267_run0 0 0 5 7 (-161311345794201) true = box30328_10_gram267_right := by decide +kernel

def box30328_10_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram267_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
def box30328_10_gram283_run0 : Option (Grid 12) := box30328_10_gram283_run0Rows.map Grid.ofRows
theorem box30328_10_gram283_run0_eq : (box30328_10_gram267_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_10_gram283_run0 := by decide +kernel

theorem box30328_10_gram283_run : box30328_10_gram267_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_10_gram283_run0 :=
  box30328_10_gram283_run0_eq

def box30328_10_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram283_run0 0 0 0 5 (135756195730783) false).map Grid.toRows)
def box30328_10_gram283_left : Option (Grid 12) := box30328_10_gram283_leftRows.map Grid.ofRows
theorem box30328_10_gram283_left_eq : splitChild? row30328Orientation.signs box30328_10_gram283_run0 0 0 0 5 (135756195730783) false = box30328_10_gram283_left := by decide +kernel

def box30328_10_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram283_run0 0 0 0 5 (135756195730783) true).map Grid.toRows)
def box30328_10_gram283_right : Option (Grid 12) := box30328_10_gram283_rightRows.map Grid.ofRows
theorem box30328_10_gram283_right_eq : splitChild? row30328Orientation.signs box30328_10_gram283_run0 0 0 0 5 (135756195730783) true = box30328_10_gram283_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
