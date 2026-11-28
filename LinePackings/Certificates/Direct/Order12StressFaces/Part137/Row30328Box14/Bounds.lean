module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (206373934487043, 206558652440509)))).map Grid.toRows)
def box30328_14_start : Option (Grid 12) := box30328_14_startRows.map Grid.ofRows
theorem box30328_14_start_eq : (some (angleStart row30328Pattern row30328Cuts (206373934487043, 206558652440509))) = box30328_14_start := by decide +kernel

def box30328_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_start.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
def box30328_14_gram0_run0 : Option (Grid 12) := box30328_14_gram0_run0Rows.map Grid.ofRows
theorem box30328_14_gram0_run0_eq : (box30328_14_start.bind (run row30328Orientation.signs 1 0x6320)) = box30328_14_gram0_run0 := by decide +kernel

theorem box30328_14_gram0_run : box30328_14_start.bind (run row30328Orientation.signs 1 0x6320) = box30328_14_gram0_run0 :=
  box30328_14_gram0_run0_eq

def box30328_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram0_run0 0 0 0 5 (113852626956644) false).map Grid.toRows)
def box30328_14_gram0_left : Option (Grid 12) := box30328_14_gram0_leftRows.map Grid.ofRows
theorem box30328_14_gram0_left_eq : splitChild? row30328Orientation.signs box30328_14_gram0_run0 0 0 0 5 (113852626956644) false = box30328_14_gram0_left := by decide +kernel

def box30328_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram0_run0 0 0 0 5 (113852626956644) true).map Grid.toRows)
def box30328_14_gram0_right : Option (Grid 12) := box30328_14_gram0_rightRows.map Grid.ofRows
theorem box30328_14_gram0_right_eq : splitChild? row30328Orientation.signs box30328_14_gram0_run0 0 0 0 5 (113852626956644) true = box30328_14_gram0_right := by decide +kernel

theorem box30328_14_gram1_run : box30328_14_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram0_left

def box30328_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram0_left 0 0 0 7 (113852626956644) false).map Grid.toRows)
def box30328_14_gram1_left : Option (Grid 12) := box30328_14_gram1_leftRows.map Grid.ofRows
theorem box30328_14_gram1_left_eq : splitChild? row30328Orientation.signs box30328_14_gram0_left 0 0 0 7 (113852626956644) false = box30328_14_gram1_left := by decide +kernel

def box30328_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram0_left 0 0 0 7 (113852626956644) true).map Grid.toRows)
def box30328_14_gram1_right : Option (Grid 12) := box30328_14_gram1_rightRows.map Grid.ofRows
theorem box30328_14_gram1_right_eq : splitChild? row30328Orientation.signs box30328_14_gram0_left 0 0 0 7 (113852626956644) true = box30328_14_gram1_right := by decide +kernel

theorem box30328_14_gram2_run : box30328_14_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram1_left

def box30328_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram1_left 0 0 5 7 (-119244841520135) false).map Grid.toRows)
def box30328_14_gram2_left : Option (Grid 12) := box30328_14_gram2_leftRows.map Grid.ofRows
theorem box30328_14_gram2_left_eq : splitChild? row30328Orientation.signs box30328_14_gram1_left 0 0 5 7 (-119244841520135) false = box30328_14_gram2_left := by decide +kernel

def box30328_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram1_left 0 0 5 7 (-119244841520135) true).map Grid.toRows)
def box30328_14_gram2_right : Option (Grid 12) := box30328_14_gram2_rightRows.map Grid.ofRows
theorem box30328_14_gram2_right_eq : splitChild? row30328Orientation.signs box30328_14_gram1_left 0 0 5 7 (-119244841520135) true = box30328_14_gram2_right := by decide +kernel

theorem box30328_14_gram3_run : box30328_14_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram2_left

def box30328_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram2_left 0 0 0 5 (67499614214712) false).map Grid.toRows)
def box30328_14_gram3_left : Option (Grid 12) := box30328_14_gram3_leftRows.map Grid.ofRows
theorem box30328_14_gram3_left_eq : splitChild? row30328Orientation.signs box30328_14_gram2_left 0 0 0 5 (67499614214712) false = box30328_14_gram3_left := by decide +kernel

def box30328_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram2_left 0 0 0 5 (67499614214712) true).map Grid.toRows)
def box30328_14_gram3_right : Option (Grid 12) := box30328_14_gram3_rightRows.map Grid.ofRows
theorem box30328_14_gram3_right_eq : splitChild? row30328Orientation.signs box30328_14_gram2_left 0 0 0 5 (67499614214712) true = box30328_14_gram3_right := by decide +kernel

def box30328_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
def box30328_14_gram13_run0 : Option (Grid 12) := box30328_14_gram13_run0Rows.map Grid.ofRows
theorem box30328_14_gram13_run0_eq : (box30328_14_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_14_gram13_run0 := by decide +kernel

theorem box30328_14_gram13_run : box30328_14_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_14_gram13_run0 :=
  box30328_14_gram13_run0_eq

def box30328_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram13_run0 0 0 0 7 (67499614214712) false).map Grid.toRows)
def box30328_14_gram13_left : Option (Grid 12) := box30328_14_gram13_leftRows.map Grid.ofRows
theorem box30328_14_gram13_left_eq : splitChild? row30328Orientation.signs box30328_14_gram13_run0 0 0 0 7 (67499614214712) false = box30328_14_gram13_left := by decide +kernel

def box30328_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram13_run0 0 0 0 7 (67499614214712) true).map Grid.toRows)
def box30328_14_gram13_right : Option (Grid 12) := box30328_14_gram13_rightRows.map Grid.ofRows
theorem box30328_14_gram13_right_eq : splitChild? row30328Orientation.signs box30328_14_gram13_run0 0 0 0 7 (67499614214712) true = box30328_14_gram13_right := by decide +kernel

theorem box30328_14_gram17_run : box30328_14_gram13_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram13_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram13_right

def box30328_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram13_right 0 0 5 7 (-162901746980322) false).map Grid.toRows)
def box30328_14_gram17_left : Option (Grid 12) := box30328_14_gram17_leftRows.map Grid.ofRows
theorem box30328_14_gram17_left_eq : splitChild? row30328Orientation.signs box30328_14_gram13_right 0 0 5 7 (-162901746980322) false = box30328_14_gram17_left := by decide +kernel

def box30328_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram13_right 0 0 5 7 (-162901746980322) true).map Grid.toRows)
def box30328_14_gram17_right : Option (Grid 12) := box30328_14_gram17_rightRows.map Grid.ofRows
theorem box30328_14_gram17_right_eq : splitChild? row30328Orientation.signs box30328_14_gram13_right 0 0 5 7 (-162901746980322) true = box30328_14_gram17_right := by decide +kernel

def box30328_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram17_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_14_gram18_run0 : Option (Grid 12) := box30328_14_gram18_run0Rows.map Grid.ofRows
theorem box30328_14_gram18_run0_eq : (box30328_14_gram17_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_14_gram18_run0 := by decide +kernel

theorem box30328_14_gram18_run : box30328_14_gram17_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_14_gram18_run0 :=
  box30328_14_gram18_run0_eq

def box30328_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram18_run0 0 0 0 5 (90676120585678) false).map Grid.toRows)
def box30328_14_gram18_left : Option (Grid 12) := box30328_14_gram18_leftRows.map Grid.ofRows
theorem box30328_14_gram18_left_eq : splitChild? row30328Orientation.signs box30328_14_gram18_run0 0 0 0 5 (90676120585678) false = box30328_14_gram18_left := by decide +kernel

def box30328_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram18_run0 0 0 0 5 (90676120585678) true).map Grid.toRows)
def box30328_14_gram18_right : Option (Grid 12) := box30328_14_gram18_rightRows.map Grid.ofRows
theorem box30328_14_gram18_right_eq : splitChild? row30328Orientation.signs box30328_14_gram18_run0 0 0 0 5 (90676120585678) true = box30328_14_gram18_right := by decide +kernel

def box30328_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_14_gram59_run0 : Option (Grid 12) := box30328_14_gram59_run0Rows.map Grid.ofRows
theorem box30328_14_gram59_run0_eq : (box30328_14_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_14_gram59_run0 := by decide +kernel

theorem box30328_14_gram59_run : box30328_14_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_14_gram59_run0 :=
  box30328_14_gram59_run0_eq

def box30328_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram59_run0 0 0 5 7 (-119244841520135) false).map Grid.toRows)
def box30328_14_gram59_left : Option (Grid 12) := box30328_14_gram59_leftRows.map Grid.ofRows
theorem box30328_14_gram59_left_eq : splitChild? row30328Orientation.signs box30328_14_gram59_run0 0 0 5 7 (-119244841520135) false = box30328_14_gram59_left := by decide +kernel

def box30328_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram59_run0 0 0 5 7 (-119244841520135) true).map Grid.toRows)
def box30328_14_gram59_right : Option (Grid 12) := box30328_14_gram59_rightRows.map Grid.ofRows
theorem box30328_14_gram59_right_eq : splitChild? row30328Orientation.signs box30328_14_gram59_run0 0 0 5 7 (-119244841520135) true = box30328_14_gram59_right := by decide +kernel

def box30328_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram59_left.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a67272a5))).map Grid.toRows)
def box30328_14_gram60_run0 : Option (Grid 12) := box30328_14_gram60_run0Rows.map Grid.ofRows
theorem box30328_14_gram60_run0_eq : (box30328_14_gram59_left.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a67272a5)) = box30328_14_gram60_run0 := by decide +kernel

theorem box30328_14_gram60_run : box30328_14_gram59_left.bind (run row30328Orientation.signs 7 0x72a6a67272a6a67272a6a67272a5) = box30328_14_gram60_run0 :=
  box30328_14_gram60_run0_eq

def box30328_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram60_run0 0 0 0 7 (160205639698576) false).map Grid.toRows)
def box30328_14_gram60_left : Option (Grid 12) := box30328_14_gram60_leftRows.map Grid.ofRows
theorem box30328_14_gram60_left_eq : splitChild? row30328Orientation.signs box30328_14_gram60_run0 0 0 0 7 (160205639698576) false = box30328_14_gram60_left := by decide +kernel

def box30328_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram60_run0 0 0 0 7 (160205639698576) true).map Grid.toRows)
def box30328_14_gram60_right : Option (Grid 12) := box30328_14_gram60_rightRows.map Grid.ofRows
theorem box30328_14_gram60_right_eq : splitChild? row30328Orientation.signs box30328_14_gram60_run0 0 0 0 7 (160205639698576) true = box30328_14_gram60_right := by decide +kernel

def box30328_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram60_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_14_gram61_run0 : Option (Grid 12) := box30328_14_gram61_run0Rows.map Grid.ofRows
theorem box30328_14_gram61_run0_eq : (box30328_14_gram60_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_14_gram61_run0 := by decide +kernel

theorem box30328_14_gram61_run : box30328_14_gram60_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_14_gram61_run0 :=
  box30328_14_gram61_run0_eq

def box30328_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram61_run0 0 0 0 5 (67499614214712) false).map Grid.toRows)
def box30328_14_gram61_left : Option (Grid 12) := box30328_14_gram61_leftRows.map Grid.ofRows
theorem box30328_14_gram61_left_eq : splitChild? row30328Orientation.signs box30328_14_gram61_run0 0 0 0 5 (67499614214712) false = box30328_14_gram61_left := by decide +kernel

def box30328_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram61_run0 0 0 0 5 (67499614214712) true).map Grid.toRows)
def box30328_14_gram61_right : Option (Grid 12) := box30328_14_gram61_rightRows.map Grid.ofRows
theorem box30328_14_gram61_right_eq : splitChild? row30328Orientation.signs box30328_14_gram61_run0 0 0 0 5 (67499614214712) true = box30328_14_gram61_right := by decide +kernel

theorem box30328_14_gram69_run : box30328_14_gram61_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram61_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram61_right

def box30328_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram61_right 0 0 5 7 (-162901746980322) false).map Grid.toRows)
def box30328_14_gram69_left : Option (Grid 12) := box30328_14_gram69_leftRows.map Grid.ofRows
theorem box30328_14_gram69_left_eq : splitChild? row30328Orientation.signs box30328_14_gram61_right 0 0 5 7 (-162901746980322) false = box30328_14_gram69_left := by decide +kernel

def box30328_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram61_right 0 0 5 7 (-162901746980322) true).map Grid.toRows)
def box30328_14_gram69_right : Option (Grid 12) := box30328_14_gram69_rightRows.map Grid.ofRows
theorem box30328_14_gram69_right_eq : splitChild? row30328Orientation.signs box30328_14_gram61_right 0 0 5 7 (-162901746980322) true = box30328_14_gram69_right := by decide +kernel

theorem box30328_14_gram108_run : box30328_14_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram0_right

def box30328_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram0_right 0 0 0 7 (113852626956644) false).map Grid.toRows)
def box30328_14_gram108_left : Option (Grid 12) := box30328_14_gram108_leftRows.map Grid.ofRows
theorem box30328_14_gram108_left_eq : splitChild? row30328Orientation.signs box30328_14_gram0_right 0 0 0 7 (113852626956644) false = box30328_14_gram108_left := by decide +kernel

def box30328_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram0_right 0 0 0 7 (113852626956644) true).map Grid.toRows)
def box30328_14_gram108_right : Option (Grid 12) := box30328_14_gram108_rightRows.map Grid.ofRows
theorem box30328_14_gram108_right_eq : splitChild? row30328Orientation.signs box30328_14_gram0_right 0 0 0 7 (113852626956644) true = box30328_14_gram108_right := by decide +kernel

theorem box30328_14_gram109_run : box30328_14_gram108_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram108_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram108_left

def box30328_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram108_left 0 0 5 7 (-119244841520135) false).map Grid.toRows)
def box30328_14_gram109_left : Option (Grid 12) := box30328_14_gram109_leftRows.map Grid.ofRows
theorem box30328_14_gram109_left_eq : splitChild? row30328Orientation.signs box30328_14_gram108_left 0 0 5 7 (-119244841520135) false = box30328_14_gram109_left := by decide +kernel

def box30328_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram108_left 0 0 5 7 (-119244841520135) true).map Grid.toRows)
def box30328_14_gram109_right : Option (Grid 12) := box30328_14_gram109_rightRows.map Grid.ofRows
theorem box30328_14_gram109_right_eq : splitChild? row30328Orientation.signs box30328_14_gram108_left 0 0 5 7 (-119244841520135) true = box30328_14_gram109_right := by decide +kernel

theorem box30328_14_gram110_run : box30328_14_gram109_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram109_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram109_left

def box30328_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram109_left 0 0 0 5 (160205639698576) false).map Grid.toRows)
def box30328_14_gram110_left : Option (Grid 12) := box30328_14_gram110_leftRows.map Grid.ofRows
theorem box30328_14_gram110_left_eq : splitChild? row30328Orientation.signs box30328_14_gram109_left 0 0 0 5 (160205639698576) false = box30328_14_gram110_left := by decide +kernel

def box30328_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram109_left 0 0 0 5 (160205639698576) true).map Grid.toRows)
def box30328_14_gram110_right : Option (Grid 12) := box30328_14_gram110_rightRows.map Grid.ofRows
theorem box30328_14_gram110_right_eq : splitChild? row30328Orientation.signs box30328_14_gram109_left 0 0 0 5 (160205639698576) true = box30328_14_gram110_right := by decide +kernel

theorem box30328_14_gram111_run : box30328_14_gram110_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram110_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram110_left

def box30328_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram110_left 0 0 0 7 (67499614214712) false).map Grid.toRows)
def box30328_14_gram111_left : Option (Grid 12) := box30328_14_gram111_leftRows.map Grid.ofRows
theorem box30328_14_gram111_left_eq : splitChild? row30328Orientation.signs box30328_14_gram110_left 0 0 0 7 (67499614214712) false = box30328_14_gram111_left := by decide +kernel

def box30328_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram110_left 0 0 0 7 (67499614214712) true).map Grid.toRows)
def box30328_14_gram111_right : Option (Grid 12) := box30328_14_gram111_rightRows.map Grid.ofRows
theorem box30328_14_gram111_right_eq : splitChild? row30328Orientation.signs box30328_14_gram110_left 0 0 0 7 (67499614214712) true = box30328_14_gram111_right := by decide +kernel

theorem box30328_14_gram123_run : box30328_14_gram111_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram111_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram111_right

def box30328_14_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram111_right 0 0 5 7 (-162901746980322) false).map Grid.toRows)
def box30328_14_gram123_left : Option (Grid 12) := box30328_14_gram123_leftRows.map Grid.ofRows
theorem box30328_14_gram123_left_eq : splitChild? row30328Orientation.signs box30328_14_gram111_right 0 0 5 7 (-162901746980322) false = box30328_14_gram123_left := by decide +kernel

def box30328_14_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram111_right 0 0 5 7 (-162901746980322) true).map Grid.toRows)
def box30328_14_gram123_right : Option (Grid 12) := box30328_14_gram123_rightRows.map Grid.ofRows
theorem box30328_14_gram123_right_eq : splitChild? row30328Orientation.signs box30328_14_gram111_right 0 0 5 7 (-162901746980322) true = box30328_14_gram123_right := by decide +kernel

def box30328_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram123_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_14_gram124_run0 : Option (Grid 12) := box30328_14_gram124_run0Rows.map Grid.ofRows
theorem box30328_14_gram124_run0_eq : (box30328_14_gram123_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_14_gram124_run0 := by decide +kernel

theorem box30328_14_gram124_run : box30328_14_gram123_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_14_gram124_run0 :=
  box30328_14_gram124_run0_eq

def box30328_14_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram124_run0 0 0 0 5 (137029133327610) false).map Grid.toRows)
def box30328_14_gram124_left : Option (Grid 12) := box30328_14_gram124_leftRows.map Grid.ofRows
theorem box30328_14_gram124_left_eq : splitChild? row30328Orientation.signs box30328_14_gram124_run0 0 0 0 5 (137029133327610) false = box30328_14_gram124_left := by decide +kernel

def box30328_14_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram124_run0 0 0 0 5 (137029133327610) true).map Grid.toRows)
def box30328_14_gram124_right : Option (Grid 12) := box30328_14_gram124_rightRows.map Grid.ofRows
theorem box30328_14_gram124_right_eq : splitChild? row30328Orientation.signs box30328_14_gram124_run0 0 0 0 5 (137029133327610) true = box30328_14_gram124_right := by decide +kernel

theorem box30328_14_gram196_run : box30328_14_gram110_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram110_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram110_right

def box30328_14_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram110_right 0 0 0 7 (67499614214712) false).map Grid.toRows)
def box30328_14_gram196_left : Option (Grid 12) := box30328_14_gram196_leftRows.map Grid.ofRows
theorem box30328_14_gram196_left_eq : splitChild? row30328Orientation.signs box30328_14_gram110_right 0 0 0 7 (67499614214712) false = box30328_14_gram196_left := by decide +kernel

def box30328_14_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram110_right 0 0 0 7 (67499614214712) true).map Grid.toRows)
def box30328_14_gram196_right : Option (Grid 12) := box30328_14_gram196_rightRows.map Grid.ofRows
theorem box30328_14_gram196_right_eq : splitChild? row30328Orientation.signs box30328_14_gram110_right 0 0 0 7 (67499614214712) true = box30328_14_gram196_right := by decide +kernel

theorem box30328_14_gram197_run : box30328_14_gram196_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram196_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram196_left

def box30328_14_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram196_left 0 0 5 7 (-162901746980322) false).map Grid.toRows)
def box30328_14_gram197_left : Option (Grid 12) := box30328_14_gram197_leftRows.map Grid.ofRows
theorem box30328_14_gram197_left_eq : splitChild? row30328Orientation.signs box30328_14_gram196_left 0 0 5 7 (-162901746980322) false = box30328_14_gram197_left := by decide +kernel

def box30328_14_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram196_left 0 0 5 7 (-162901746980322) true).map Grid.toRows)
def box30328_14_gram197_right : Option (Grid 12) := box30328_14_gram197_rightRows.map Grid.ofRows
theorem box30328_14_gram197_right_eq : splitChild? row30328Orientation.signs box30328_14_gram196_left 0 0 5 7 (-162901746980322) true = box30328_14_gram197_right := by decide +kernel

def box30328_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram196_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_14_gram232_run0 : Option (Grid 12) := box30328_14_gram232_run0Rows.map Grid.ofRows
theorem box30328_14_gram232_run0_eq : (box30328_14_gram196_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_14_gram232_run0 := by decide +kernel

theorem box30328_14_gram232_run : box30328_14_gram196_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_14_gram232_run0 :=
  box30328_14_gram232_run0_eq

def box30328_14_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram232_run0 0 0 5 7 (-162901746980322) false).map Grid.toRows)
def box30328_14_gram232_left : Option (Grid 12) := box30328_14_gram232_leftRows.map Grid.ofRows
theorem box30328_14_gram232_left_eq : splitChild? row30328Orientation.signs box30328_14_gram232_run0 0 0 5 7 (-162901746980322) false = box30328_14_gram232_left := by decide +kernel

def box30328_14_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram232_run0 0 0 5 7 (-162901746980322) true).map Grid.toRows)
def box30328_14_gram232_right : Option (Grid 12) := box30328_14_gram232_rightRows.map Grid.ofRows
theorem box30328_14_gram232_right_eq : splitChild? row30328Orientation.signs box30328_14_gram232_run0 0 0 5 7 (-162901746980322) true = box30328_14_gram232_right := by decide +kernel

theorem box30328_14_gram254_run : box30328_14_gram232_right.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram232_right :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram232_right

def box30328_14_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram232_right 0 0 0 5 (183382146069542) false).map Grid.toRows)
def box30328_14_gram254_left : Option (Grid 12) := box30328_14_gram254_leftRows.map Grid.ofRows
theorem box30328_14_gram254_left_eq : splitChild? row30328Orientation.signs box30328_14_gram232_right 0 0 0 5 (183382146069542) false = box30328_14_gram254_left := by decide +kernel

def box30328_14_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram232_right 0 0 0 5 (183382146069542) true).map Grid.toRows)
def box30328_14_gram254_right : Option (Grid 12) := box30328_14_gram254_rightRows.map Grid.ofRows
theorem box30328_14_gram254_right_eq : splitChild? row30328Orientation.signs box30328_14_gram232_right 0 0 0 5 (183382146069542) true = box30328_14_gram254_right := by decide +kernel

def box30328_14_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram254_right.bind (run row30328Orientation.signs 2 0xb2512150))).map Grid.toRows)
def box30328_14_gram276_run0 : Option (Grid 12) := box30328_14_gram276_run0Rows.map Grid.ofRows
theorem box30328_14_gram276_run0_eq : (box30328_14_gram254_right.bind (run row30328Orientation.signs 2 0xb2512150)) = box30328_14_gram276_run0 := by decide +kernel

theorem box30328_14_gram276_run : box30328_14_gram254_right.bind (run row30328Orientation.signs 2 0xb2512150) = box30328_14_gram276_run0 :=
  box30328_14_gram276_run0_eq

def box30328_14_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram276_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
def box30328_14_gram276_left : Option (Grid 12) := box30328_14_gram276_leftRows.map Grid.ofRows
theorem box30328_14_gram276_left_eq : splitChild? row30328Orientation.signs box30328_14_gram276_run0 0 0 0 7 (90676120585678) false = box30328_14_gram276_left := by decide +kernel

def box30328_14_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram276_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
def box30328_14_gram276_right : Option (Grid 12) := box30328_14_gram276_rightRows.map Grid.ofRows
theorem box30328_14_gram276_right_eq : splitChild? row30328Orientation.signs box30328_14_gram276_run0 0 0 0 7 (90676120585678) true = box30328_14_gram276_right := by decide +kernel

def box30328_14_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram108_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_14_gram326_run0 : Option (Grid 12) := box30328_14_gram326_run0Rows.map Grid.ofRows
theorem box30328_14_gram326_run0_eq : (box30328_14_gram108_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_14_gram326_run0 := by decide +kernel

theorem box30328_14_gram326_run : box30328_14_gram108_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_14_gram326_run0 :=
  box30328_14_gram326_run0_eq

def box30328_14_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram326_run0 0 0 5 7 (-119244841520135) false).map Grid.toRows)
def box30328_14_gram326_left : Option (Grid 12) := box30328_14_gram326_leftRows.map Grid.ofRows
theorem box30328_14_gram326_left_eq : splitChild? row30328Orientation.signs box30328_14_gram326_run0 0 0 5 7 (-119244841520135) false = box30328_14_gram326_left := by decide +kernel

def box30328_14_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram326_run0 0 0 5 7 (-119244841520135) true).map Grid.toRows)
def box30328_14_gram326_right : Option (Grid 12) := box30328_14_gram326_rightRows.map Grid.ofRows
theorem box30328_14_gram326_right_eq : splitChild? row30328Orientation.signs box30328_14_gram326_run0 0 0 5 7 (-119244841520135) true = box30328_14_gram326_right := by decide +kernel

def box30328_14_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram326_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_14_gram327_run0 : Option (Grid 12) := box30328_14_gram327_run0Rows.map Grid.ofRows
theorem box30328_14_gram327_run0_eq : (box30328_14_gram326_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_14_gram327_run0 := by decide +kernel

theorem box30328_14_gram327_run : box30328_14_gram326_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_14_gram327_run0 :=
  box30328_14_gram327_run0_eq

def box30328_14_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram327_run0 0 0 0 5 (160205639698576) false).map Grid.toRows)
def box30328_14_gram327_left : Option (Grid 12) := box30328_14_gram327_leftRows.map Grid.ofRows
theorem box30328_14_gram327_left_eq : splitChild? row30328Orientation.signs box30328_14_gram327_run0 0 0 0 5 (160205639698576) false = box30328_14_gram327_left := by decide +kernel

def box30328_14_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram327_run0 0 0 0 5 (160205639698576) true).map Grid.toRows)
def box30328_14_gram327_right : Option (Grid 12) := box30328_14_gram327_rightRows.map Grid.ofRows
theorem box30328_14_gram327_right_eq : splitChild? row30328Orientation.signs box30328_14_gram327_run0 0 0 0 5 (160205639698576) true = box30328_14_gram327_right := by decide +kernel

theorem box30328_14_gram328_run : box30328_14_gram327_left.bind (run row30328Orientation.signs 0 0x0) = box30328_14_gram327_left :=
  run_from_zero row30328Orientation.signs 0 box30328_14_gram327_left

def box30328_14_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram327_left 0 0 0 7 (160205639698576) false).map Grid.toRows)
def box30328_14_gram328_left : Option (Grid 12) := box30328_14_gram328_leftRows.map Grid.ofRows
theorem box30328_14_gram328_left_eq : splitChild? row30328Orientation.signs box30328_14_gram327_left 0 0 0 7 (160205639698576) false = box30328_14_gram328_left := by decide +kernel

def box30328_14_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram327_left 0 0 0 7 (160205639698576) true).map Grid.toRows)
def box30328_14_gram328_right : Option (Grid 12) := box30328_14_gram328_rightRows.map Grid.ofRows
theorem box30328_14_gram328_right_eq : splitChild? row30328Orientation.signs box30328_14_gram327_left 0 0 0 7 (160205639698576) true = box30328_14_gram328_right := by decide +kernel

def box30328_14_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram328_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_14_gram329_run0 : Option (Grid 12) := box30328_14_gram329_run0Rows.map Grid.ofRows
theorem box30328_14_gram329_run0_eq : (box30328_14_gram328_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_14_gram329_run0 := by decide +kernel

theorem box30328_14_gram329_run : box30328_14_gram328_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_14_gram329_run0 :=
  box30328_14_gram329_run0_eq

def box30328_14_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram329_run0 0 0 5 7 (-162901746980322) false).map Grid.toRows)
def box30328_14_gram329_left : Option (Grid 12) := box30328_14_gram329_leftRows.map Grid.ofRows
theorem box30328_14_gram329_left_eq : splitChild? row30328Orientation.signs box30328_14_gram329_run0 0 0 5 7 (-162901746980322) false = box30328_14_gram329_left := by decide +kernel

def box30328_14_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram329_run0 0 0 5 7 (-162901746980322) true).map Grid.toRows)
def box30328_14_gram329_right : Option (Grid 12) := box30328_14_gram329_rightRows.map Grid.ofRows
theorem box30328_14_gram329_right_eq : splitChild? row30328Orientation.signs box30328_14_gram329_run0 0 0 5 7 (-162901746980322) true = box30328_14_gram329_right := by decide +kernel

def box30328_14_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram329_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_14_gram347_run0 : Option (Grid 12) := box30328_14_gram347_run0Rows.map Grid.ofRows
theorem box30328_14_gram347_run0_eq : (box30328_14_gram329_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_14_gram347_run0 := by decide +kernel

theorem box30328_14_gram347_run : box30328_14_gram329_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_14_gram347_run0 :=
  box30328_14_gram347_run0_eq

def box30328_14_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram347_run0 0 0 0 5 (137029133327610) false).map Grid.toRows)
def box30328_14_gram347_left : Option (Grid 12) := box30328_14_gram347_leftRows.map Grid.ofRows
theorem box30328_14_gram347_left_eq : splitChild? row30328Orientation.signs box30328_14_gram347_run0 0 0 0 5 (137029133327610) false = box30328_14_gram347_left := by decide +kernel

def box30328_14_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram347_run0 0 0 0 5 (137029133327610) true).map Grid.toRows)
def box30328_14_gram347_right : Option (Grid 12) := box30328_14_gram347_rightRows.map Grid.ofRows
theorem box30328_14_gram347_right_eq : splitChild? row30328Orientation.signs box30328_14_gram347_run0 0 0 0 5 (137029133327610) true = box30328_14_gram347_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
