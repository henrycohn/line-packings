module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_26_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (208590549928640, 208775267882106)))).map Grid.toRows)
def box30328_26_start : Option (Grid 12) := box30328_26_startRows.map Grid.ofRows
theorem box30328_26_start_eq : (some (angleStart row30328Pattern row30328Cuts (208590549928640, 208775267882106))) = box30328_26_start := by decide +kernel

def box30328_26_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_start.bind (run row30328Orientation.signs 3 0x65a263a254b1))).map Grid.toRows)
def box30328_26_gram0_run0 : Option (Grid 12) := box30328_26_gram0_run0Rows.map Grid.ofRows
theorem box30328_26_gram0_run0_eq : (box30328_26_start.bind (run row30328Orientation.signs 3 0x65a263a254b1)) = box30328_26_gram0_run0 := by decide +kernel

theorem box30328_26_gram0_run : box30328_26_start.bind (run row30328Orientation.signs 3 0x65a263a254b1) = box30328_26_gram0_run0 :=
  box30328_26_gram0_run0_eq

def box30328_26_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram0_run0 0 0 0 5 (118228779992217) false).map Grid.toRows)
def box30328_26_gram0_left : Option (Grid 12) := box30328_26_gram0_leftRows.map Grid.ofRows
theorem box30328_26_gram0_left_eq : splitChild? row30328Orientation.signs box30328_26_gram0_run0 0 0 0 5 (118228779992217) false = box30328_26_gram0_left := by decide +kernel

def box30328_26_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram0_run0 0 0 0 5 (118228779992217) true).map Grid.toRows)
def box30328_26_gram0_right : Option (Grid 12) := box30328_26_gram0_rightRows.map Grid.ofRows
theorem box30328_26_gram0_right_eq : splitChild? row30328Orientation.signs box30328_26_gram0_run0 0 0 0 5 (118228779992217) true = box30328_26_gram0_right := by decide +kernel

theorem box30328_26_gram1_run : box30328_26_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram0_left

def box30328_26_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram0_left 0 0 0 7 (118228779992217) false).map Grid.toRows)
def box30328_26_gram1_left : Option (Grid 12) := box30328_26_gram1_leftRows.map Grid.ofRows
theorem box30328_26_gram1_left_eq : splitChild? row30328Orientation.signs box30328_26_gram0_left 0 0 0 7 (118228779992217) false = box30328_26_gram1_left := by decide +kernel

def box30328_26_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram0_left 0 0 0 7 (118228779992217) true).map Grid.toRows)
def box30328_26_gram1_right : Option (Grid 12) := box30328_26_gram1_rightRows.map Grid.ofRows
theorem box30328_26_gram1_right_eq : splitChild? row30328Orientation.signs box30328_26_gram0_left 0 0 0 7 (118228779992217) true = box30328_26_gram1_right := by decide +kernel

theorem box30328_26_gram2_run : box30328_26_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram1_left

def box30328_26_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram1_left 0 0 5 7 (-127269343145437) false).map Grid.toRows)
def box30328_26_gram2_left : Option (Grid 12) := box30328_26_gram2_leftRows.map Grid.ofRows
theorem box30328_26_gram2_left_eq : splitChild? row30328Orientation.signs box30328_26_gram1_left 0 0 5 7 (-127269343145437) false = box30328_26_gram2_left := by decide +kernel

def box30328_26_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram1_left 0 0 5 7 (-127269343145437) true).map Grid.toRows)
def box30328_26_gram2_right : Option (Grid 12) := box30328_26_gram2_rightRows.map Grid.ofRows
theorem box30328_26_gram2_right_eq : splitChild? row30328Orientation.signs box30328_26_gram1_left 0 0 5 7 (-127269343145437) true = box30328_26_gram2_right := by decide +kernel

theorem box30328_26_gram3_run : box30328_26_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram2_left

def box30328_26_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram2_left 0 0 0 5 (72955536047272) false).map Grid.toRows)
def box30328_26_gram3_left : Option (Grid 12) := box30328_26_gram3_leftRows.map Grid.ofRows
theorem box30328_26_gram3_left_eq : splitChild? row30328Orientation.signs box30328_26_gram2_left 0 0 0 5 (72955536047272) false = box30328_26_gram3_left := by decide +kernel

def box30328_26_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram2_left 0 0 0 5 (72955536047272) true).map Grid.toRows)
def box30328_26_gram3_right : Option (Grid 12) := box30328_26_gram3_rightRows.map Grid.ofRows
theorem box30328_26_gram3_right_eq : splitChild? row30328Orientation.signs box30328_26_gram2_left 0 0 0 5 (72955536047272) true = box30328_26_gram3_right := by decide +kernel

def box30328_26_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram3_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_26_gram5_run0 : Option (Grid 12) := box30328_26_gram5_run0Rows.map Grid.ofRows
theorem box30328_26_gram5_run0_eq : (box30328_26_gram3_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram5_run0 := by decide +kernel

theorem box30328_26_gram5_run : box30328_26_gram3_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram5_run0 :=
  box30328_26_gram5_run0_eq

def box30328_26_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram5_run0 0 0 0 7 (72955536047272) false).map Grid.toRows)
def box30328_26_gram5_left : Option (Grid 12) := box30328_26_gram5_leftRows.map Grid.ofRows
theorem box30328_26_gram5_left_eq : splitChild? row30328Orientation.signs box30328_26_gram5_run0 0 0 0 7 (72955536047272) false = box30328_26_gram5_left := by decide +kernel

def box30328_26_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram5_run0 0 0 0 7 (72955536047272) true).map Grid.toRows)
def box30328_26_gram5_right : Option (Grid 12) := box30328_26_gram5_rightRows.map Grid.ofRows
theorem box30328_26_gram5_right_eq : splitChild? row30328Orientation.signs box30328_26_gram5_run0 0 0 0 7 (72955536047272) true = box30328_26_gram5_right := by decide +kernel

def box30328_26_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram5_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_26_gram13_run0 : Option (Grid 12) := box30328_26_gram13_run0Rows.map Grid.ofRows
theorem box30328_26_gram13_run0_eq : (box30328_26_gram5_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_26_gram13_run0 := by decide +kernel

theorem box30328_26_gram13_run : box30328_26_gram5_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_26_gram13_run0 :=
  box30328_26_gram13_run0_eq

def box30328_26_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram13_run0 0 0 5 7 (-168022305513772) false).map Grid.toRows)
def box30328_26_gram13_left : Option (Grid 12) := box30328_26_gram13_leftRows.map Grid.ofRows
theorem box30328_26_gram13_left_eq : splitChild? row30328Orientation.signs box30328_26_gram13_run0 0 0 5 7 (-168022305513772) false = box30328_26_gram13_left := by decide +kernel

def box30328_26_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram13_run0 0 0 5 7 (-168022305513772) true).map Grid.toRows)
def box30328_26_gram13_right : Option (Grid 12) := box30328_26_gram13_rightRows.map Grid.ofRows
theorem box30328_26_gram13_right_eq : splitChild? row30328Orientation.signs box30328_26_gram13_run0 0 0 5 7 (-168022305513772) true = box30328_26_gram13_right := by decide +kernel

def box30328_26_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram13_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_26_gram14_run0 : Option (Grid 12) := box30328_26_gram14_run0Rows.map Grid.ofRows
theorem box30328_26_gram14_run0_eq : (box30328_26_gram13_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_26_gram14_run0 := by decide +kernel

theorem box30328_26_gram14_run : box30328_26_gram13_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_26_gram14_run0 :=
  box30328_26_gram14_run0_eq

def box30328_26_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram14_run0 0 0 0 5 (95592158019744) false).map Grid.toRows)
def box30328_26_gram14_left : Option (Grid 12) := box30328_26_gram14_leftRows.map Grid.ofRows
theorem box30328_26_gram14_left_eq : splitChild? row30328Orientation.signs box30328_26_gram14_run0 0 0 0 5 (95592158019744) false = box30328_26_gram14_left := by decide +kernel

def box30328_26_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram14_run0 0 0 0 5 (95592158019744) true).map Grid.toRows)
def box30328_26_gram14_right : Option (Grid 12) := box30328_26_gram14_rightRows.map Grid.ofRows
theorem box30328_26_gram14_right_eq : splitChild? row30328Orientation.signs box30328_26_gram14_run0 0 0 0 5 (95592158019744) true = box30328_26_gram14_right := by decide +kernel

def box30328_26_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram14_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
def box30328_26_gram36_run0 : Option (Grid 12) := box30328_26_gram36_run0Rows.map Grid.ofRows
theorem box30328_26_gram36_run0_eq : (box30328_26_gram14_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_26_gram36_run0 := by decide +kernel

theorem box30328_26_gram36_run : box30328_26_gram14_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_26_gram36_run0 :=
  box30328_26_gram36_run0_eq

def box30328_26_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram36_run0 0 0 0 7 (95592158019744) false).map Grid.toRows)
def box30328_26_gram36_left : Option (Grid 12) := box30328_26_gram36_leftRows.map Grid.ofRows
theorem box30328_26_gram36_left_eq : splitChild? row30328Orientation.signs box30328_26_gram36_run0 0 0 0 7 (95592158019744) false = box30328_26_gram36_left := by decide +kernel

def box30328_26_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram36_run0 0 0 0 7 (95592158019744) true).map Grid.toRows)
def box30328_26_gram36_right : Option (Grid 12) := box30328_26_gram36_rightRows.map Grid.ofRows
theorem box30328_26_gram36_right_eq : splitChild? row30328Orientation.signs box30328_26_gram36_run0 0 0 0 7 (95592158019744) true = box30328_26_gram36_right := by decide +kernel

def box30328_26_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram36_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_26_gram52_run0 : Option (Grid 12) := box30328_26_gram52_run0Rows.map Grid.ofRows
theorem box30328_26_gram52_run0_eq : (box30328_26_gram36_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_26_gram52_run0 := by decide +kernel

theorem box30328_26_gram52_run : box30328_26_gram36_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_26_gram52_run0 :=
  box30328_26_gram52_run0_eq

def box30328_26_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram52_run0 0 0 5 7 (-188398786697939) false).map Grid.toRows)
def box30328_26_gram52_left : Option (Grid 12) := box30328_26_gram52_leftRows.map Grid.ofRows
theorem box30328_26_gram52_left_eq : splitChild? row30328Orientation.signs box30328_26_gram52_run0 0 0 5 7 (-188398786697939) false = box30328_26_gram52_left := by decide +kernel

def box30328_26_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram52_run0 0 0 5 7 (-188398786697939) true).map Grid.toRows)
def box30328_26_gram52_right : Option (Grid 12) := box30328_26_gram52_rightRows.map Grid.ofRows
theorem box30328_26_gram52_right_eq : splitChild? row30328Orientation.signs box30328_26_gram52_run0 0 0 5 7 (-188398786697939) true = box30328_26_gram52_right := by decide +kernel

def box30328_26_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram52_left.bind (run row30328Orientation.signs 9 0x6372b3a772b5a1b5b2a5ba75a37232707250))).map Grid.toRows)
def box30328_26_gram53_run0 : Option (Grid 12) := box30328_26_gram53_run0Rows.map Grid.ofRows
theorem box30328_26_gram53_run0_eq : (box30328_26_gram52_left.bind (run row30328Orientation.signs 9 0x6372b3a772b5a1b5b2a5ba75a37232707250)) = box30328_26_gram53_run0 := by decide +kernel

theorem box30328_26_gram53_run : box30328_26_gram52_left.bind (run row30328Orientation.signs 9 0x6372b3a772b5a1b5b2a5ba75a37232707250) = box30328_26_gram53_run0 :=
  box30328_26_gram53_run0_eq

def box30328_26_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram53_run0 0 0 0 5 (106910469005980) false).map Grid.toRows)
def box30328_26_gram53_left : Option (Grid 12) := box30328_26_gram53_leftRows.map Grid.ofRows
theorem box30328_26_gram53_left_eq : splitChild? row30328Orientation.signs box30328_26_gram53_run0 0 0 0 5 (106910469005980) false = box30328_26_gram53_left := by decide +kernel

def box30328_26_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram53_run0 0 0 0 5 (106910469005980) true).map Grid.toRows)
def box30328_26_gram53_right : Option (Grid 12) := box30328_26_gram53_rightRows.map Grid.ofRows
theorem box30328_26_gram53_right_eq : splitChild? row30328Orientation.signs box30328_26_gram53_run0 0 0 0 5 (106910469005980) true = box30328_26_gram53_right := by decide +kernel

def box30328_26_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_26_gram105_run0 : Option (Grid 12) := box30328_26_gram105_run0Rows.map Grid.ofRows
theorem box30328_26_gram105_run0_eq : (box30328_26_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_26_gram105_run0 := by decide +kernel

theorem box30328_26_gram105_run : box30328_26_gram1_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_26_gram105_run0 :=
  box30328_26_gram105_run0_eq

def box30328_26_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram105_run0 0 0 5 7 (-127269343145437) false).map Grid.toRows)
def box30328_26_gram105_left : Option (Grid 12) := box30328_26_gram105_leftRows.map Grid.ofRows
theorem box30328_26_gram105_left_eq : splitChild? row30328Orientation.signs box30328_26_gram105_run0 0 0 5 7 (-127269343145437) false = box30328_26_gram105_left := by decide +kernel

def box30328_26_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram105_run0 0 0 5 7 (-127269343145437) true).map Grid.toRows)
def box30328_26_gram105_right : Option (Grid 12) := box30328_26_gram105_rightRows.map Grid.ofRows
theorem box30328_26_gram105_right_eq : splitChild? row30328Orientation.signs box30328_26_gram105_run0 0 0 5 7 (-127269343145437) true = box30328_26_gram105_right := by decide +kernel

theorem box30328_26_gram106_run : box30328_26_gram105_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram105_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram105_left

def box30328_26_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram105_left 0 0 0 5 (72955536047272) false).map Grid.toRows)
def box30328_26_gram106_left : Option (Grid 12) := box30328_26_gram106_leftRows.map Grid.ofRows
theorem box30328_26_gram106_left_eq : splitChild? row30328Orientation.signs box30328_26_gram105_left 0 0 0 5 (72955536047272) false = box30328_26_gram106_left := by decide +kernel

def box30328_26_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram105_left 0 0 0 5 (72955536047272) true).map Grid.toRows)
def box30328_26_gram106_right : Option (Grid 12) := box30328_26_gram106_rightRows.map Grid.ofRows
theorem box30328_26_gram106_right_eq : splitChild? row30328Orientation.signs box30328_26_gram105_left 0 0 0 5 (72955536047272) true = box30328_26_gram106_right := by decide +kernel

theorem box30328_26_gram108_run : box30328_26_gram106_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram106_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram106_right

def box30328_26_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram106_right 0 0 0 7 (163502023937161) false).map Grid.toRows)
def box30328_26_gram108_left : Option (Grid 12) := box30328_26_gram108_leftRows.map Grid.ofRows
theorem box30328_26_gram108_left_eq : splitChild? row30328Orientation.signs box30328_26_gram106_right 0 0 0 7 (163502023937161) false = box30328_26_gram108_left := by decide +kernel

def box30328_26_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram106_right 0 0 0 7 (163502023937161) true).map Grid.toRows)
def box30328_26_gram108_right : Option (Grid 12) := box30328_26_gram108_rightRows.map Grid.ofRows
theorem box30328_26_gram108_right_eq : splitChild? row30328Orientation.signs box30328_26_gram106_right 0 0 0 7 (163502023937161) true = box30328_26_gram108_right := by decide +kernel

def box30328_26_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram108_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_26_gram109_run0 : Option (Grid 12) := box30328_26_gram109_run0Rows.map Grid.ofRows
theorem box30328_26_gram109_run0_eq : (box30328_26_gram108_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_26_gram109_run0 := by decide +kernel

theorem box30328_26_gram109_run : box30328_26_gram108_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_26_gram109_run0 :=
  box30328_26_gram109_run0_eq

def box30328_26_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram109_run0 0 0 5 7 (-168022305513772) false).map Grid.toRows)
def box30328_26_gram109_left : Option (Grid 12) := box30328_26_gram109_leftRows.map Grid.ofRows
theorem box30328_26_gram109_left_eq : splitChild? row30328Orientation.signs box30328_26_gram109_run0 0 0 5 7 (-168022305513772) false = box30328_26_gram109_left := by decide +kernel

def box30328_26_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram109_run0 0 0 5 7 (-168022305513772) true).map Grid.toRows)
def box30328_26_gram109_right : Option (Grid 12) := box30328_26_gram109_rightRows.map Grid.ofRows
theorem box30328_26_gram109_right_eq : splitChild? row30328Orientation.signs box30328_26_gram109_run0 0 0 5 7 (-168022305513772) true = box30328_26_gram109_right := by decide +kernel

def box30328_26_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_26_gram174_run0 : Option (Grid 12) := box30328_26_gram174_run0Rows.map Grid.ofRows
theorem box30328_26_gram174_run0_eq : (box30328_26_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_26_gram174_run0 := by decide +kernel

theorem box30328_26_gram174_run : box30328_26_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_26_gram174_run0 :=
  box30328_26_gram174_run0_eq

def box30328_26_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram174_run0 0 0 0 7 (118228779992217) false).map Grid.toRows)
def box30328_26_gram174_left : Option (Grid 12) := box30328_26_gram174_leftRows.map Grid.ofRows
theorem box30328_26_gram174_left_eq : splitChild? row30328Orientation.signs box30328_26_gram174_run0 0 0 0 7 (118228779992217) false = box30328_26_gram174_left := by decide +kernel

def box30328_26_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram174_run0 0 0 0 7 (118228779992217) true).map Grid.toRows)
def box30328_26_gram174_right : Option (Grid 12) := box30328_26_gram174_rightRows.map Grid.ofRows
theorem box30328_26_gram174_right_eq : splitChild? row30328Orientation.signs box30328_26_gram174_run0 0 0 0 7 (118228779992217) true = box30328_26_gram174_right := by decide +kernel

theorem box30328_26_gram175_run : box30328_26_gram174_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram174_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram174_left

def box30328_26_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram174_left 0 0 5 7 (-127269343145437) false).map Grid.toRows)
def box30328_26_gram175_left : Option (Grid 12) := box30328_26_gram175_leftRows.map Grid.ofRows
theorem box30328_26_gram175_left_eq : splitChild? row30328Orientation.signs box30328_26_gram174_left 0 0 5 7 (-127269343145437) false = box30328_26_gram175_left := by decide +kernel

def box30328_26_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram174_left 0 0 5 7 (-127269343145437) true).map Grid.toRows)
def box30328_26_gram175_right : Option (Grid 12) := box30328_26_gram175_rightRows.map Grid.ofRows
theorem box30328_26_gram175_right_eq : splitChild? row30328Orientation.signs box30328_26_gram174_left 0 0 5 7 (-127269343145437) true = box30328_26_gram175_right := by decide +kernel

theorem box30328_26_gram176_run : box30328_26_gram175_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram175_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram175_left

def box30328_26_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram175_left 0 0 0 5 (163502023937161) false).map Grid.toRows)
def box30328_26_gram176_left : Option (Grid 12) := box30328_26_gram176_leftRows.map Grid.ofRows
theorem box30328_26_gram176_left_eq : splitChild? row30328Orientation.signs box30328_26_gram175_left 0 0 0 5 (163502023937161) false = box30328_26_gram176_left := by decide +kernel

def box30328_26_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram175_left 0 0 0 5 (163502023937161) true).map Grid.toRows)
def box30328_26_gram176_right : Option (Grid 12) := box30328_26_gram176_rightRows.map Grid.ofRows
theorem box30328_26_gram176_right_eq : splitChild? row30328Orientation.signs box30328_26_gram175_left 0 0 0 5 (163502023937161) true = box30328_26_gram176_right := by decide +kernel

theorem box30328_26_gram177_run : box30328_26_gram176_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram176_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram176_left

def box30328_26_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram176_left 0 0 0 7 (72955536047272) false).map Grid.toRows)
def box30328_26_gram177_left : Option (Grid 12) := box30328_26_gram177_leftRows.map Grid.ofRows
theorem box30328_26_gram177_left_eq : splitChild? row30328Orientation.signs box30328_26_gram176_left 0 0 0 7 (72955536047272) false = box30328_26_gram177_left := by decide +kernel

def box30328_26_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram176_left 0 0 0 7 (72955536047272) true).map Grid.toRows)
def box30328_26_gram177_right : Option (Grid 12) := box30328_26_gram177_rightRows.map Grid.ofRows
theorem box30328_26_gram177_right_eq : splitChild? row30328Orientation.signs box30328_26_gram176_left 0 0 0 7 (72955536047272) true = box30328_26_gram177_right := by decide +kernel

theorem box30328_26_gram178_run : box30328_26_gram177_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram177_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram177_left

def box30328_26_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram177_left 0 0 5 7 (-168022305513772) false).map Grid.toRows)
def box30328_26_gram178_left : Option (Grid 12) := box30328_26_gram178_leftRows.map Grid.ofRows
theorem box30328_26_gram178_left_eq : splitChild? row30328Orientation.signs box30328_26_gram177_left 0 0 5 7 (-168022305513772) false = box30328_26_gram178_left := by decide +kernel

def box30328_26_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram177_left 0 0 5 7 (-168022305513772) true).map Grid.toRows)
def box30328_26_gram178_right : Option (Grid 12) := box30328_26_gram178_rightRows.map Grid.ofRows
theorem box30328_26_gram178_right_eq : splitChild? row30328Orientation.signs box30328_26_gram177_left 0 0 5 7 (-168022305513772) true = box30328_26_gram178_right := by decide +kernel

def box30328_26_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram178_left.bind (run row30328Orientation.signs 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_26_gram179_run0 : Option (Grid 12) := box30328_26_gram179_run0Rows.map Grid.ofRows
theorem box30328_26_gram179_run0_eq : (box30328_26_gram178_left.bind (run row30328Orientation.signs 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75)) = box30328_26_gram179_run0 := by decide +kernel

theorem box30328_26_gram179_run : box30328_26_gram178_left.bind (run row30328Orientation.signs 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75) = box30328_26_gram179_run0 :=
  box30328_26_gram179_run0_eq

def box30328_26_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram179_run0 0 0 0 5 (140865401964689) false).map Grid.toRows)
def box30328_26_gram179_left : Option (Grid 12) := box30328_26_gram179_leftRows.map Grid.ofRows
theorem box30328_26_gram179_left_eq : splitChild? row30328Orientation.signs box30328_26_gram179_run0 0 0 0 5 (140865401964689) false = box30328_26_gram179_left := by decide +kernel

def box30328_26_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram179_run0 0 0 0 5 (140865401964689) true).map Grid.toRows)
def box30328_26_gram179_right : Option (Grid 12) := box30328_26_gram179_rightRows.map Grid.ofRows
theorem box30328_26_gram179_right_eq : splitChild? row30328Orientation.signs box30328_26_gram179_run0 0 0 0 5 (140865401964689) true = box30328_26_gram179_right := by decide +kernel

theorem box30328_26_gram211_run : box30328_26_gram177_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram177_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram177_right

def box30328_26_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram177_right 0 0 5 7 (-168022305513772) false).map Grid.toRows)
def box30328_26_gram211_left : Option (Grid 12) := box30328_26_gram211_leftRows.map Grid.ofRows
theorem box30328_26_gram211_left_eq : splitChild? row30328Orientation.signs box30328_26_gram177_right 0 0 5 7 (-168022305513772) false = box30328_26_gram211_left := by decide +kernel

def box30328_26_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram177_right 0 0 5 7 (-168022305513772) true).map Grid.toRows)
def box30328_26_gram211_right : Option (Grid 12) := box30328_26_gram211_rightRows.map Grid.ofRows
theorem box30328_26_gram211_right_eq : splitChild? row30328Orientation.signs box30328_26_gram177_right 0 0 5 7 (-168022305513772) true = box30328_26_gram211_right := by decide +kernel

theorem box30328_26_gram212_run : box30328_26_gram211_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram211_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram211_left

def box30328_26_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram211_left 0 0 0 7 (95592158019744) false).map Grid.toRows)
def box30328_26_gram212_left : Option (Grid 12) := box30328_26_gram212_leftRows.map Grid.ofRows
theorem box30328_26_gram212_left_eq : splitChild? row30328Orientation.signs box30328_26_gram211_left 0 0 0 7 (95592158019744) false = box30328_26_gram212_left := by decide +kernel

def box30328_26_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram211_left 0 0 0 7 (95592158019744) true).map Grid.toRows)
def box30328_26_gram212_right : Option (Grid 12) := box30328_26_gram212_rightRows.map Grid.ofRows
theorem box30328_26_gram212_right_eq : splitChild? row30328Orientation.signs box30328_26_gram211_left 0 0 0 7 (95592158019744) true = box30328_26_gram212_right := by decide +kernel

theorem box30328_26_gram213_run : box30328_26_gram212_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram212_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram212_left

def box30328_26_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram212_left 0 0 0 5 (140865401964689) false).map Grid.toRows)
def box30328_26_gram213_left : Option (Grid 12) := box30328_26_gram213_leftRows.map Grid.ofRows
theorem box30328_26_gram213_left_eq : splitChild? row30328Orientation.signs box30328_26_gram212_left 0 0 0 5 (140865401964689) false = box30328_26_gram213_left := by decide +kernel

def box30328_26_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram212_left 0 0 0 5 (140865401964689) true).map Grid.toRows)
def box30328_26_gram213_right : Option (Grid 12) := box30328_26_gram213_rightRows.map Grid.ofRows
theorem box30328_26_gram213_right_eq : splitChild? row30328Orientation.signs box30328_26_gram212_left 0 0 0 5 (140865401964689) true = box30328_26_gram213_right := by decide +kernel

def box30328_26_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram213_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_26_gram214_run0 : Option (Grid 12) := box30328_26_gram214_run0Rows.map Grid.ofRows
theorem box30328_26_gram214_run0_eq : (box30328_26_gram213_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram214_run0 := by decide +kernel

theorem box30328_26_gram214_run : box30328_26_gram213_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram214_run0 :=
  box30328_26_gram214_run0_eq

def box30328_26_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram214_run0 0 0 5 7 (-188398786697939) false).map Grid.toRows)
def box30328_26_gram214_left : Option (Grid 12) := box30328_26_gram214_leftRows.map Grid.ofRows
theorem box30328_26_gram214_left_eq : splitChild? row30328Orientation.signs box30328_26_gram214_run0 0 0 5 7 (-188398786697939) false = box30328_26_gram214_left := by decide +kernel

def box30328_26_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram214_run0 0 0 5 7 (-188398786697939) true).map Grid.toRows)
def box30328_26_gram214_right : Option (Grid 12) := box30328_26_gram214_rightRows.map Grid.ofRows
theorem box30328_26_gram214_right_eq : splitChild? row30328Orientation.signs box30328_26_gram214_run0 0 0 5 7 (-188398786697939) true = box30328_26_gram214_right := by decide +kernel

def box30328_26_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram214_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_26_gram215_run0 : Option (Grid 12) := box30328_26_gram215_run0Rows.map Grid.ofRows
theorem box30328_26_gram215_run0_eq : (box30328_26_gram214_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_26_gram215_run0 := by decide +kernel

theorem box30328_26_gram215_run : box30328_26_gram214_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_26_gram215_run0 :=
  box30328_26_gram215_run0_eq

def box30328_26_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram215_run0 0 0 0 5 (129547090978453) false).map Grid.toRows)
def box30328_26_gram215_left : Option (Grid 12) := box30328_26_gram215_leftRows.map Grid.ofRows
theorem box30328_26_gram215_left_eq : splitChild? row30328Orientation.signs box30328_26_gram215_run0 0 0 0 5 (129547090978453) false = box30328_26_gram215_left := by decide +kernel

def box30328_26_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram215_run0 0 0 0 5 (129547090978453) true).map Grid.toRows)
def box30328_26_gram215_right : Option (Grid 12) := box30328_26_gram215_rightRows.map Grid.ofRows
theorem box30328_26_gram215_right_eq : splitChild? row30328Orientation.signs box30328_26_gram215_run0 0 0 0 5 (129547090978453) true = box30328_26_gram215_right := by decide +kernel

def box30328_26_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram213_right.bind (run row30328Orientation.signs 2 0x61522150))).map Grid.toRows)
def box30328_26_gram245_run0 : Option (Grid 12) := box30328_26_gram245_run0Rows.map Grid.ofRows
theorem box30328_26_gram245_run0_eq : (box30328_26_gram213_right.bind (run row30328Orientation.signs 2 0x61522150)) = box30328_26_gram245_run0 := by decide +kernel

theorem box30328_26_gram245_run : box30328_26_gram213_right.bind (run row30328Orientation.signs 2 0x61522150) = box30328_26_gram245_run0 :=
  box30328_26_gram245_run0_eq

def box30328_26_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram245_run0 0 0 5 7 (-188398786697939) false).map Grid.toRows)
def box30328_26_gram245_left : Option (Grid 12) := box30328_26_gram245_leftRows.map Grid.ofRows
theorem box30328_26_gram245_left_eq : splitChild? row30328Orientation.signs box30328_26_gram245_run0 0 0 5 7 (-188398786697939) false = box30328_26_gram245_left := by decide +kernel

def box30328_26_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram245_run0 0 0 5 7 (-188398786697939) true).map Grid.toRows)
def box30328_26_gram245_right : Option (Grid 12) := box30328_26_gram245_rightRows.map Grid.ofRows
theorem box30328_26_gram245_right_eq : splitChild? row30328Orientation.signs box30328_26_gram245_run0 0 0 5 7 (-188398786697939) true = box30328_26_gram245_right := by decide +kernel

def box30328_26_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram212_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_26_gram266_run0 : Option (Grid 12) := box30328_26_gram266_run0Rows.map Grid.ofRows
theorem box30328_26_gram266_run0_eq : (box30328_26_gram212_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_26_gram266_run0 := by decide +kernel

theorem box30328_26_gram266_run : box30328_26_gram212_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_26_gram266_run0 :=
  box30328_26_gram266_run0_eq

def box30328_26_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram266_run0 0 0 0 5 (140865401964689) false).map Grid.toRows)
def box30328_26_gram266_left : Option (Grid 12) := box30328_26_gram266_leftRows.map Grid.ofRows
theorem box30328_26_gram266_left_eq : splitChild? row30328Orientation.signs box30328_26_gram266_run0 0 0 0 5 (140865401964689) false = box30328_26_gram266_left := by decide +kernel

def box30328_26_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram266_run0 0 0 0 5 (140865401964689) true).map Grid.toRows)
def box30328_26_gram266_right : Option (Grid 12) := box30328_26_gram266_rightRows.map Grid.ofRows
theorem box30328_26_gram266_right_eq : splitChild? row30328Orientation.signs box30328_26_gram266_run0 0 0 0 5 (140865401964689) true = box30328_26_gram266_right := by decide +kernel

def box30328_26_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram266_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_26_gram267_run0 : Option (Grid 12) := box30328_26_gram267_run0Rows.map Grid.ofRows
theorem box30328_26_gram267_run0_eq : (box30328_26_gram266_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram267_run0 := by decide +kernel

theorem box30328_26_gram267_run : box30328_26_gram266_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram267_run0 :=
  box30328_26_gram267_run0_eq

def box30328_26_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram267_run0 0 0 5 7 (-188398786697939) false).map Grid.toRows)
def box30328_26_gram267_left : Option (Grid 12) := box30328_26_gram267_leftRows.map Grid.ofRows
theorem box30328_26_gram267_left_eq : splitChild? row30328Orientation.signs box30328_26_gram267_run0 0 0 5 7 (-188398786697939) false = box30328_26_gram267_left := by decide +kernel

def box30328_26_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram267_run0 0 0 5 7 (-188398786697939) true).map Grid.toRows)
def box30328_26_gram267_right : Option (Grid 12) := box30328_26_gram267_rightRows.map Grid.ofRows
theorem box30328_26_gram267_right_eq : splitChild? row30328Orientation.signs box30328_26_gram267_run0 0 0 5 7 (-188398786697939) true = box30328_26_gram267_right := by decide +kernel

def box30328_26_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram211_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_26_gram319_run0 : Option (Grid 12) := box30328_26_gram319_run0Rows.map Grid.ofRows
theorem box30328_26_gram319_run0_eq : (box30328_26_gram211_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_26_gram319_run0 := by decide +kernel

theorem box30328_26_gram319_run : box30328_26_gram211_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_26_gram319_run0 :=
  box30328_26_gram319_run0_eq

def box30328_26_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram319_run0 0 0 0 7 (95592158019744) false).map Grid.toRows)
def box30328_26_gram319_left : Option (Grid 12) := box30328_26_gram319_leftRows.map Grid.ofRows
theorem box30328_26_gram319_left_eq : splitChild? row30328Orientation.signs box30328_26_gram319_run0 0 0 0 7 (95592158019744) false = box30328_26_gram319_left := by decide +kernel

def box30328_26_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram319_run0 0 0 0 7 (95592158019744) true).map Grid.toRows)
def box30328_26_gram319_right : Option (Grid 12) := box30328_26_gram319_rightRows.map Grid.ofRows
theorem box30328_26_gram319_right_eq : splitChild? row30328Orientation.signs box30328_26_gram319_run0 0 0 0 7 (95592158019744) true = box30328_26_gram319_right := by decide +kernel

def box30328_26_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram319_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_26_gram329_run0 : Option (Grid 12) := box30328_26_gram329_run0Rows.map Grid.ofRows
theorem box30328_26_gram329_run0_eq : (box30328_26_gram319_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_26_gram329_run0 := by decide +kernel

theorem box30328_26_gram329_run : box30328_26_gram319_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_26_gram329_run0 :=
  box30328_26_gram329_run0_eq

def box30328_26_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram329_run0 0 0 0 5 (140865401964689) false).map Grid.toRows)
def box30328_26_gram329_left : Option (Grid 12) := box30328_26_gram329_leftRows.map Grid.ofRows
theorem box30328_26_gram329_left_eq : splitChild? row30328Orientation.signs box30328_26_gram329_run0 0 0 0 5 (140865401964689) false = box30328_26_gram329_left := by decide +kernel

def box30328_26_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram329_run0 0 0 0 5 (140865401964689) true).map Grid.toRows)
def box30328_26_gram329_right : Option (Grid 12) := box30328_26_gram329_rightRows.map Grid.ofRows
theorem box30328_26_gram329_right_eq : splitChild? row30328Orientation.signs box30328_26_gram329_run0 0 0 0 5 (140865401964689) true = box30328_26_gram329_right := by decide +kernel

theorem box30328_26_gram343_run : box30328_26_gram329_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram329_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram329_right

def box30328_26_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram329_right 0 0 5 7 (-147645824329605) false).map Grid.toRows)
def box30328_26_gram343_left : Option (Grid 12) := box30328_26_gram343_leftRows.map Grid.ofRows
theorem box30328_26_gram343_left_eq : splitChild? row30328Orientation.signs box30328_26_gram329_right 0 0 5 7 (-147645824329605) false = box30328_26_gram343_left := by decide +kernel

def box30328_26_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram329_right 0 0 5 7 (-147645824329605) true).map Grid.toRows)
def box30328_26_gram343_right : Option (Grid 12) := box30328_26_gram343_rightRows.map Grid.ofRows
theorem box30328_26_gram343_right_eq : splitChild? row30328Orientation.signs box30328_26_gram329_right 0 0 5 7 (-147645824329605) true = box30328_26_gram343_right := by decide +kernel

theorem box30328_26_gram368_run : box30328_26_gram176_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram176_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram176_right

def box30328_26_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram176_right 0 0 0 7 (72955536047272) false).map Grid.toRows)
def box30328_26_gram368_left : Option (Grid 12) := box30328_26_gram368_leftRows.map Grid.ofRows
theorem box30328_26_gram368_left_eq : splitChild? row30328Orientation.signs box30328_26_gram176_right 0 0 0 7 (72955536047272) false = box30328_26_gram368_left := by decide +kernel

def box30328_26_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram176_right 0 0 0 7 (72955536047272) true).map Grid.toRows)
def box30328_26_gram368_right : Option (Grid 12) := box30328_26_gram368_rightRows.map Grid.ofRows
theorem box30328_26_gram368_right_eq : splitChild? row30328Orientation.signs box30328_26_gram176_right 0 0 0 7 (72955536047272) true = box30328_26_gram368_right := by decide +kernel

theorem box30328_26_gram369_run : box30328_26_gram368_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram368_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram368_left

def box30328_26_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram368_left 0 0 5 7 (-168022305513772) false).map Grid.toRows)
def box30328_26_gram369_left : Option (Grid 12) := box30328_26_gram369_leftRows.map Grid.ofRows
theorem box30328_26_gram369_left_eq : splitChild? row30328Orientation.signs box30328_26_gram368_left 0 0 5 7 (-168022305513772) false = box30328_26_gram369_left := by decide +kernel

def box30328_26_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram368_left 0 0 5 7 (-168022305513772) true).map Grid.toRows)
def box30328_26_gram369_right : Option (Grid 12) := box30328_26_gram369_rightRows.map Grid.ofRows
theorem box30328_26_gram369_right_eq : splitChild? row30328Orientation.signs box30328_26_gram368_left 0 0 5 7 (-168022305513772) true = box30328_26_gram369_right := by decide +kernel

def box30328_26_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram369_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_26_gram370_run0 : Option (Grid 12) := box30328_26_gram370_run0Rows.map Grid.ofRows
theorem box30328_26_gram370_run0_eq : (box30328_26_gram369_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_26_gram370_run0 := by decide +kernel

theorem box30328_26_gram370_run : box30328_26_gram369_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_26_gram370_run0 :=
  box30328_26_gram370_run0_eq

def box30328_26_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram370_run0 0 0 0 5 (186138645909633) false).map Grid.toRows)
def box30328_26_gram370_left : Option (Grid 12) := box30328_26_gram370_leftRows.map Grid.ofRows
theorem box30328_26_gram370_left_eq : splitChild? row30328Orientation.signs box30328_26_gram370_run0 0 0 0 5 (186138645909633) false = box30328_26_gram370_left := by decide +kernel

def box30328_26_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram370_run0 0 0 0 5 (186138645909633) true).map Grid.toRows)
def box30328_26_gram370_right : Option (Grid 12) := box30328_26_gram370_rightRows.map Grid.ofRows
theorem box30328_26_gram370_right_eq : splitChild? row30328Orientation.signs box30328_26_gram370_run0 0 0 0 5 (186138645909633) true = box30328_26_gram370_right := by decide +kernel

def box30328_26_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram370_left.bind (run row30328Orientation.signs 3 0x6120a0512150))).map Grid.toRows)
def box30328_26_gram371_run0 : Option (Grid 12) := box30328_26_gram371_run0Rows.map Grid.ofRows
theorem box30328_26_gram371_run0_eq : (box30328_26_gram370_left.bind (run row30328Orientation.signs 3 0x6120a0512150)) = box30328_26_gram371_run0 := by decide +kernel

theorem box30328_26_gram371_run : box30328_26_gram370_left.bind (run row30328Orientation.signs 3 0x6120a0512150) = box30328_26_gram371_run0 :=
  box30328_26_gram371_run0_eq

def box30328_26_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram371_run0 0 0 0 7 (50318914074800) false).map Grid.toRows)
def box30328_26_gram371_left : Option (Grid 12) := box30328_26_gram371_leftRows.map Grid.ofRows
theorem box30328_26_gram371_left_eq : splitChild? row30328Orientation.signs box30328_26_gram371_run0 0 0 0 7 (50318914074800) false = box30328_26_gram371_left := by decide +kernel

def box30328_26_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram371_run0 0 0 0 7 (50318914074800) true).map Grid.toRows)
def box30328_26_gram371_right : Option (Grid 12) := box30328_26_gram371_rightRows.map Grid.ofRows
theorem box30328_26_gram371_right_eq : splitChild? row30328Orientation.signs box30328_26_gram371_run0 0 0 0 7 (50318914074800) true = box30328_26_gram371_right := by decide +kernel

def box30328_26_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram369_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
def box30328_26_gram411_run0 : Option (Grid 12) := box30328_26_gram411_run0Rows.map Grid.ofRows
theorem box30328_26_gram411_run0_eq : (box30328_26_gram369_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_26_gram411_run0 := by decide +kernel

theorem box30328_26_gram411_run : box30328_26_gram369_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_26_gram411_run0 :=
  box30328_26_gram411_run0_eq

def box30328_26_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram411_run0 0 0 0 5 (186138645909633) false).map Grid.toRows)
def box30328_26_gram411_left : Option (Grid 12) := box30328_26_gram411_leftRows.map Grid.ofRows
theorem box30328_26_gram411_left_eq : splitChild? row30328Orientation.signs box30328_26_gram411_run0 0 0 0 5 (186138645909633) false = box30328_26_gram411_left := by decide +kernel

def box30328_26_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram411_run0 0 0 0 5 (186138645909633) true).map Grid.toRows)
def box30328_26_gram411_right : Option (Grid 12) := box30328_26_gram411_rightRows.map Grid.ofRows
theorem box30328_26_gram411_right_eq : splitChild? row30328Orientation.signs box30328_26_gram411_run0 0 0 0 5 (186138645909633) true = box30328_26_gram411_right := by decide +kernel

def box30328_26_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram411_right.bind (run row30328Orientation.signs 2 0xa1522150))).map Grid.toRows)
def box30328_26_gram421_run0 : Option (Grid 12) := box30328_26_gram421_run0Rows.map Grid.ofRows
theorem box30328_26_gram421_run0_eq : (box30328_26_gram411_right.bind (run row30328Orientation.signs 2 0xa1522150)) = box30328_26_gram421_run0 := by decide +kernel

theorem box30328_26_gram421_run : box30328_26_gram411_right.bind (run row30328Orientation.signs 2 0xa1522150) = box30328_26_gram421_run0 :=
  box30328_26_gram421_run0_eq

def box30328_26_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram421_run0 0 0 0 7 (50318914074800) false).map Grid.toRows)
def box30328_26_gram421_left : Option (Grid 12) := box30328_26_gram421_leftRows.map Grid.ofRows
theorem box30328_26_gram421_left_eq : splitChild? row30328Orientation.signs box30328_26_gram421_run0 0 0 0 7 (50318914074800) false = box30328_26_gram421_left := by decide +kernel

def box30328_26_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram421_run0 0 0 0 7 (50318914074800) true).map Grid.toRows)
def box30328_26_gram421_right : Option (Grid 12) := box30328_26_gram421_rightRows.map Grid.ofRows
theorem box30328_26_gram421_right_eq : splitChild? row30328Orientation.signs box30328_26_gram421_run0 0 0 0 7 (50318914074800) true = box30328_26_gram421_right := by decide +kernel

theorem box30328_26_gram429_run : box30328_26_gram421_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram421_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram421_right

def box30328_26_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram421_right 0 0 5 7 (-147645824329605) false).map Grid.toRows)
def box30328_26_gram429_left : Option (Grid 12) := box30328_26_gram429_leftRows.map Grid.ofRows
theorem box30328_26_gram429_left_eq : splitChild? row30328Orientation.signs box30328_26_gram421_right 0 0 5 7 (-147645824329605) false = box30328_26_gram429_left := by decide +kernel

def box30328_26_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram421_right 0 0 5 7 (-147645824329605) true).map Grid.toRows)
def box30328_26_gram429_right : Option (Grid 12) := box30328_26_gram429_rightRows.map Grid.ofRows
theorem box30328_26_gram429_right_eq : splitChild? row30328Orientation.signs box30328_26_gram421_right 0 0 5 7 (-147645824329605) true = box30328_26_gram429_right := by decide +kernel

def box30328_26_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram429_left.bind (run row30328Orientation.signs 2 0x6120ba75))).map Grid.toRows)
def box30328_26_gram430_run0 : Option (Grid 12) := box30328_26_gram430_run0Rows.map Grid.ofRows
theorem box30328_26_gram430_run0_eq : (box30328_26_gram429_left.bind (run row30328Orientation.signs 2 0x6120ba75)) = box30328_26_gram430_run0 := by decide +kernel

theorem box30328_26_gram430_run : box30328_26_gram429_left.bind (run row30328Orientation.signs 2 0x6120ba75) = box30328_26_gram430_run0 :=
  box30328_26_gram430_run0_eq

def box30328_26_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram430_run0 0 0 0 5 (197456956895869) false).map Grid.toRows)
def box30328_26_gram430_left : Option (Grid 12) := box30328_26_gram430_leftRows.map Grid.ofRows
theorem box30328_26_gram430_left_eq : splitChild? row30328Orientation.signs box30328_26_gram430_run0 0 0 0 5 (197456956895869) false = box30328_26_gram430_left := by decide +kernel

def box30328_26_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram430_run0 0 0 0 5 (197456956895869) true).map Grid.toRows)
def box30328_26_gram430_right : Option (Grid 12) := box30328_26_gram430_rightRows.map Grid.ofRows
theorem box30328_26_gram430_right_eq : splitChild? row30328Orientation.signs box30328_26_gram430_run0 0 0 0 5 (197456956895869) true = box30328_26_gram430_right := by decide +kernel

def box30328_26_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram368_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_26_gram452_run0 : Option (Grid 12) := box30328_26_gram452_run0Rows.map Grid.ofRows
theorem box30328_26_gram452_run0_eq : (box30328_26_gram368_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_26_gram452_run0 := by decide +kernel

theorem box30328_26_gram452_run : box30328_26_gram368_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_26_gram452_run0 :=
  box30328_26_gram452_run0_eq

def box30328_26_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram452_run0 0 0 5 7 (-168022305513772) false).map Grid.toRows)
def box30328_26_gram452_left : Option (Grid 12) := box30328_26_gram452_leftRows.map Grid.ofRows
theorem box30328_26_gram452_left_eq : splitChild? row30328Orientation.signs box30328_26_gram452_run0 0 0 5 7 (-168022305513772) false = box30328_26_gram452_left := by decide +kernel

def box30328_26_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram452_run0 0 0 5 7 (-168022305513772) true).map Grid.toRows)
def box30328_26_gram452_right : Option (Grid 12) := box30328_26_gram452_rightRows.map Grid.ofRows
theorem box30328_26_gram452_right_eq : splitChild? row30328Orientation.signs box30328_26_gram452_run0 0 0 5 7 (-168022305513772) true = box30328_26_gram452_right := by decide +kernel

theorem box30328_26_gram466_run : box30328_26_gram452_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram452_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram452_right

def box30328_26_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram452_right 0 0 0 5 (186138645909633) false).map Grid.toRows)
def box30328_26_gram466_left : Option (Grid 12) := box30328_26_gram466_leftRows.map Grid.ofRows
theorem box30328_26_gram466_left_eq : splitChild? row30328Orientation.signs box30328_26_gram452_right 0 0 0 5 (186138645909633) false = box30328_26_gram466_left := by decide +kernel

def box30328_26_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram452_right 0 0 0 5 (186138645909633) true).map Grid.toRows)
def box30328_26_gram466_right : Option (Grid 12) := box30328_26_gram466_rightRows.map Grid.ofRows
theorem box30328_26_gram466_right_eq : splitChild? row30328Orientation.signs box30328_26_gram452_right 0 0 0 5 (186138645909633) true = box30328_26_gram466_right := by decide +kernel

def box30328_26_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram466_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
def box30328_26_gram467_run0 : Option (Grid 12) := box30328_26_gram467_run0Rows.map Grid.ofRows
theorem box30328_26_gram467_run0_eq : (box30328_26_gram466_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_26_gram467_run0 := by decide +kernel

theorem box30328_26_gram467_run : box30328_26_gram466_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_26_gram467_run0 :=
  box30328_26_gram467_run0_eq

def box30328_26_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram467_run0 0 0 0 7 (95592158019744) false).map Grid.toRows)
def box30328_26_gram467_left : Option (Grid 12) := box30328_26_gram467_leftRows.map Grid.ofRows
theorem box30328_26_gram467_left_eq : splitChild? row30328Orientation.signs box30328_26_gram467_run0 0 0 0 7 (95592158019744) false = box30328_26_gram467_left := by decide +kernel

def box30328_26_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram467_run0 0 0 0 7 (95592158019744) true).map Grid.toRows)
def box30328_26_gram467_right : Option (Grid 12) := box30328_26_gram467_rightRows.map Grid.ofRows
theorem box30328_26_gram467_right_eq : splitChild? row30328Orientation.signs box30328_26_gram467_run0 0 0 0 7 (95592158019744) true = box30328_26_gram467_right := by decide +kernel

theorem box30328_26_gram468_run : box30328_26_gram467_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram467_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram467_left

def box30328_26_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram467_left 0 0 5 7 (-147645824329605) false).map Grid.toRows)
def box30328_26_gram468_left : Option (Grid 12) := box30328_26_gram468_leftRows.map Grid.ofRows
theorem box30328_26_gram468_left_eq : splitChild? row30328Orientation.signs box30328_26_gram467_left 0 0 5 7 (-147645824329605) false = box30328_26_gram468_left := by decide +kernel

def box30328_26_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram467_left 0 0 5 7 (-147645824329605) true).map Grid.toRows)
def box30328_26_gram468_right : Option (Grid 12) := box30328_26_gram468_rightRows.map Grid.ofRows
theorem box30328_26_gram468_right_eq : splitChild? row30328Orientation.signs box30328_26_gram467_left 0 0 5 7 (-147645824329605) true = box30328_26_gram468_right := by decide +kernel

theorem box30328_26_gram504_run : box30328_26_gram466_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram466_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram466_right

def box30328_26_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram466_right 0 0 0 7 (95592158019744) false).map Grid.toRows)
def box30328_26_gram504_left : Option (Grid 12) := box30328_26_gram504_leftRows.map Grid.ofRows
theorem box30328_26_gram504_left_eq : splitChild? row30328Orientation.signs box30328_26_gram466_right 0 0 0 7 (95592158019744) false = box30328_26_gram504_left := by decide +kernel

def box30328_26_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram466_right 0 0 0 7 (95592158019744) true).map Grid.toRows)
def box30328_26_gram504_right : Option (Grid 12) := box30328_26_gram504_rightRows.map Grid.ofRows
theorem box30328_26_gram504_right_eq : splitChild? row30328Orientation.signs box30328_26_gram466_right 0 0 0 7 (95592158019744) true = box30328_26_gram504_right := by decide +kernel

theorem box30328_26_gram505_run : box30328_26_gram504_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram504_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram504_left

def box30328_26_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram504_left 0 0 5 7 (-147645824329605) false).map Grid.toRows)
def box30328_26_gram505_left : Option (Grid 12) := box30328_26_gram505_leftRows.map Grid.ofRows
theorem box30328_26_gram505_left_eq : splitChild? row30328Orientation.signs box30328_26_gram504_left 0 0 5 7 (-147645824329605) false = box30328_26_gram505_left := by decide +kernel

def box30328_26_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram504_left 0 0 5 7 (-147645824329605) true).map Grid.toRows)
def box30328_26_gram505_right : Option (Grid 12) := box30328_26_gram505_rightRows.map Grid.ofRows
theorem box30328_26_gram505_right_eq : splitChild? row30328Orientation.signs box30328_26_gram504_left 0 0 5 7 (-147645824329605) true = box30328_26_gram505_right := by decide +kernel

def box30328_26_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram505_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
def box30328_26_gram513_run0 : Option (Grid 12) := box30328_26_gram513_run0Rows.map Grid.ofRows
theorem box30328_26_gram513_run0_eq : (box30328_26_gram505_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_26_gram513_run0 := by decide +kernel

theorem box30328_26_gram513_run : box30328_26_gram505_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_26_gram513_run0 :=
  box30328_26_gram513_run0_eq

def box30328_26_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram513_run0 0 0 0 5 (197456956895869) false).map Grid.toRows)
def box30328_26_gram513_left : Option (Grid 12) := box30328_26_gram513_leftRows.map Grid.ofRows
theorem box30328_26_gram513_left_eq : splitChild? row30328Orientation.signs box30328_26_gram513_run0 0 0 0 5 (197456956895869) false = box30328_26_gram513_left := by decide +kernel

def box30328_26_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram513_run0 0 0 0 5 (197456956895869) true).map Grid.toRows)
def box30328_26_gram513_right : Option (Grid 12) := box30328_26_gram513_rightRows.map Grid.ofRows
theorem box30328_26_gram513_right_eq : splitChild? row30328Orientation.signs box30328_26_gram513_run0 0 0 0 5 (197456956895869) true = box30328_26_gram513_right := by decide +kernel

def box30328_26_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram174_right.bind (run row30328Orientation.signs 8 0xa67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_26_gram584_run0 : Option (Grid 12) := box30328_26_gram584_run0Rows.map Grid.ofRows
theorem box30328_26_gram584_run0_eq : (box30328_26_gram174_right.bind (run row30328Orientation.signs 8 0xa67272a6a67272a6a67272a6a0737230)) = box30328_26_gram584_run0 := by decide +kernel

theorem box30328_26_gram584_run : box30328_26_gram174_right.bind (run row30328Orientation.signs 8 0xa67272a6a67272a6a67272a6a0737230) = box30328_26_gram584_run0 :=
  box30328_26_gram584_run0_eq

def box30328_26_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram584_run0 0 0 5 7 (-127269343145437) false).map Grid.toRows)
def box30328_26_gram584_left : Option (Grid 12) := box30328_26_gram584_leftRows.map Grid.ofRows
theorem box30328_26_gram584_left_eq : splitChild? row30328Orientation.signs box30328_26_gram584_run0 0 0 5 7 (-127269343145437) false = box30328_26_gram584_left := by decide +kernel

def box30328_26_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram584_run0 0 0 5 7 (-127269343145437) true).map Grid.toRows)
def box30328_26_gram584_right : Option (Grid 12) := box30328_26_gram584_rightRows.map Grid.ofRows
theorem box30328_26_gram584_right_eq : splitChild? row30328Orientation.signs box30328_26_gram584_run0 0 0 5 7 (-127269343145437) true = box30328_26_gram584_right := by decide +kernel

theorem box30328_26_gram585_run : box30328_26_gram584_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram584_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram584_left

def box30328_26_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram584_left 0 0 0 5 (163502023937161) false).map Grid.toRows)
def box30328_26_gram585_left : Option (Grid 12) := box30328_26_gram585_leftRows.map Grid.ofRows
theorem box30328_26_gram585_left_eq : splitChild? row30328Orientation.signs box30328_26_gram584_left 0 0 0 5 (163502023937161) false = box30328_26_gram585_left := by decide +kernel

def box30328_26_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram584_left 0 0 0 5 (163502023937161) true).map Grid.toRows)
def box30328_26_gram585_right : Option (Grid 12) := box30328_26_gram585_rightRows.map Grid.ofRows
theorem box30328_26_gram585_right_eq : splitChild? row30328Orientation.signs box30328_26_gram584_left 0 0 0 5 (163502023937161) true = box30328_26_gram585_right := by decide +kernel

theorem box30328_26_gram586_run : box30328_26_gram585_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram585_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram585_left

def box30328_26_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram585_left 0 0 0 7 (163502023937161) false).map Grid.toRows)
def box30328_26_gram586_left : Option (Grid 12) := box30328_26_gram586_leftRows.map Grid.ofRows
theorem box30328_26_gram586_left_eq : splitChild? row30328Orientation.signs box30328_26_gram585_left 0 0 0 7 (163502023937161) false = box30328_26_gram586_left := by decide +kernel

def box30328_26_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram585_left 0 0 0 7 (163502023937161) true).map Grid.toRows)
def box30328_26_gram586_right : Option (Grid 12) := box30328_26_gram586_rightRows.map Grid.ofRows
theorem box30328_26_gram586_right_eq : splitChild? row30328Orientation.signs box30328_26_gram585_left 0 0 0 7 (163502023937161) true = box30328_26_gram586_right := by decide +kernel

theorem box30328_26_gram587_run : box30328_26_gram586_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram586_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram586_left

def box30328_26_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram586_left 0 0 5 7 (-168022305513772) false).map Grid.toRows)
def box30328_26_gram587_left : Option (Grid 12) := box30328_26_gram587_leftRows.map Grid.ofRows
theorem box30328_26_gram587_left_eq : splitChild? row30328Orientation.signs box30328_26_gram586_left 0 0 5 7 (-168022305513772) false = box30328_26_gram587_left := by decide +kernel

def box30328_26_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram586_left 0 0 5 7 (-168022305513772) true).map Grid.toRows)
def box30328_26_gram587_right : Option (Grid 12) := box30328_26_gram587_rightRows.map Grid.ofRows
theorem box30328_26_gram587_right_eq : splitChild? row30328Orientation.signs box30328_26_gram586_left 0 0 5 7 (-168022305513772) true = box30328_26_gram587_right := by decide +kernel

def box30328_26_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram587_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_26_gram601_run0 : Option (Grid 12) := box30328_26_gram601_run0Rows.map Grid.ofRows
theorem box30328_26_gram601_run0_eq : (box30328_26_gram587_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_26_gram601_run0 := by decide +kernel

theorem box30328_26_gram601_run : box30328_26_gram587_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_26_gram601_run0 :=
  box30328_26_gram601_run0_eq

def box30328_26_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram601_run0 0 0 0 5 (140865401964689) false).map Grid.toRows)
def box30328_26_gram601_left : Option (Grid 12) := box30328_26_gram601_leftRows.map Grid.ofRows
theorem box30328_26_gram601_left_eq : splitChild? row30328Orientation.signs box30328_26_gram601_run0 0 0 0 5 (140865401964689) false = box30328_26_gram601_left := by decide +kernel

def box30328_26_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram601_run0 0 0 0 5 (140865401964689) true).map Grid.toRows)
def box30328_26_gram601_right : Option (Grid 12) := box30328_26_gram601_rightRows.map Grid.ofRows
theorem box30328_26_gram601_right_eq : splitChild? row30328Orientation.signs box30328_26_gram601_run0 0 0 0 5 (140865401964689) true = box30328_26_gram601_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
