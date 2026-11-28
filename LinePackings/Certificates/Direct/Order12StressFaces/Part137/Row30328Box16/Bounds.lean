module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_16_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (206743370393976, 206928088347442)))).map Grid.toRows)
def box30328_16_start : Option (Grid 12) := box30328_16_startRows.map Grid.ofRows
theorem box30328_16_start_eq : (some (angleStart row30328Pattern row30328Cuts (206743370393976, 206928088347442))) = box30328_16_start := by decide +kernel

def box30328_16_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_start.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
def box30328_16_gram0_run0 : Option (Grid 12) := box30328_16_gram0_run0Rows.map Grid.ofRows
theorem box30328_16_gram0_run0_eq : (box30328_16_start.bind (run row30328Orientation.signs 1 0x6320)) = box30328_16_gram0_run0 := by decide +kernel

theorem box30328_16_gram0_run : box30328_16_start.bind (run row30328Orientation.signs 1 0x6320) = box30328_16_gram0_run0 :=
  box30328_16_gram0_run0_eq

def box30328_16_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram0_run0 0 0 0 5 (114579561372767) false).map Grid.toRows)
def box30328_16_gram0_left : Option (Grid 12) := box30328_16_gram0_leftRows.map Grid.ofRows
theorem box30328_16_gram0_left_eq : splitChild? row30328Orientation.signs box30328_16_gram0_run0 0 0 0 5 (114579561372767) false = box30328_16_gram0_left := by decide +kernel

def box30328_16_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram0_run0 0 0 0 5 (114579561372767) true).map Grid.toRows)
def box30328_16_gram0_right : Option (Grid 12) := box30328_16_gram0_rightRows.map Grid.ofRows
theorem box30328_16_gram0_right_eq : splitChild? row30328Orientation.signs box30328_16_gram0_run0 0 0 0 5 (114579561372767) true = box30328_16_gram0_right := by decide +kernel

def box30328_16_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram0_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
def box30328_16_gram1_run0 : Option (Grid 12) := box30328_16_gram1_run0Rows.map Grid.ofRows
theorem box30328_16_gram1_run0_eq : (box30328_16_gram0_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_16_gram1_run0 := by decide +kernel

theorem box30328_16_gram1_run : box30328_16_gram0_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_16_gram1_run0 :=
  box30328_16_gram1_run0_eq

def box30328_16_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram1_run0 0 0 0 7 (114579561372767) false).map Grid.toRows)
def box30328_16_gram1_left : Option (Grid 12) := box30328_16_gram1_leftRows.map Grid.ofRows
theorem box30328_16_gram1_left_eq : splitChild? row30328Orientation.signs box30328_16_gram1_run0 0 0 0 7 (114579561372767) false = box30328_16_gram1_left := by decide +kernel

def box30328_16_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram1_run0 0 0 0 7 (114579561372767) true).map Grid.toRows)
def box30328_16_gram1_right : Option (Grid 12) := box30328_16_gram1_rightRows.map Grid.ofRows
theorem box30328_16_gram1_right_eq : splitChild? row30328Orientation.signs box30328_16_gram1_run0 0 0 0 7 (114579561372767) true = box30328_16_gram1_right := by decide +kernel

theorem box30328_16_gram2_run : box30328_16_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram1_left

def box30328_16_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram1_left 0 0 5 7 (-120508546852452) false).map Grid.toRows)
def box30328_16_gram2_left : Option (Grid 12) := box30328_16_gram2_leftRows.map Grid.ofRows
theorem box30328_16_gram2_left_eq : splitChild? row30328Orientation.signs box30328_16_gram1_left 0 0 5 7 (-120508546852452) false = box30328_16_gram2_left := by decide +kernel

def box30328_16_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram1_left 0 0 5 7 (-120508546852452) true).map Grid.toRows)
def box30328_16_gram2_right : Option (Grid 12) := box30328_16_gram2_rightRows.map Grid.ofRows
theorem box30328_16_gram2_right_eq : splitChild? row30328Orientation.signs box30328_16_gram1_left 0 0 5 7 (-120508546852452) true = box30328_16_gram2_right := by decide +kernel

theorem box30328_16_gram3_run : box30328_16_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram2_left

def box30328_16_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram2_left 0 0 0 5 (68405297885429) false).map Grid.toRows)
def box30328_16_gram3_left : Option (Grid 12) := box30328_16_gram3_leftRows.map Grid.ofRows
theorem box30328_16_gram3_left_eq : splitChild? row30328Orientation.signs box30328_16_gram2_left 0 0 0 5 (68405297885429) false = box30328_16_gram3_left := by decide +kernel

def box30328_16_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram2_left 0 0 0 5 (68405297885429) true).map Grid.toRows)
def box30328_16_gram3_right : Option (Grid 12) := box30328_16_gram3_rightRows.map Grid.ofRows
theorem box30328_16_gram3_right_eq : splitChild? row30328Orientation.signs box30328_16_gram2_left 0 0 0 5 (68405297885429) true = box30328_16_gram3_right := by decide +kernel

def box30328_16_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
def box30328_16_gram5_run0 : Option (Grid 12) := box30328_16_gram5_run0Rows.map Grid.ofRows
theorem box30328_16_gram5_run0_eq : (box30328_16_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_16_gram5_run0 := by decide +kernel

theorem box30328_16_gram5_run : box30328_16_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_16_gram5_run0 :=
  box30328_16_gram5_run0_eq

def box30328_16_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram5_run0 0 0 0 7 (68405297885429) false).map Grid.toRows)
def box30328_16_gram5_left : Option (Grid 12) := box30328_16_gram5_leftRows.map Grid.ofRows
theorem box30328_16_gram5_left_eq : splitChild? row30328Orientation.signs box30328_16_gram5_run0 0 0 0 7 (68405297885429) false = box30328_16_gram5_left := by decide +kernel

def box30328_16_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram5_run0 0 0 0 7 (68405297885429) true).map Grid.toRows)
def box30328_16_gram5_right : Option (Grid 12) := box30328_16_gram5_rightRows.map Grid.ofRows
theorem box30328_16_gram5_right_eq : splitChild? row30328Orientation.signs box30328_16_gram5_run0 0 0 0 7 (68405297885429) true = box30328_16_gram5_right := by decide +kernel

def box30328_16_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram1_right.bind (run row30328Orientation.signs 3 0x72a0a0737230))).map Grid.toRows)
def box30328_16_gram55_run0 : Option (Grid 12) := box30328_16_gram55_run0Rows.map Grid.ofRows
theorem box30328_16_gram55_run0_eq : (box30328_16_gram1_right.bind (run row30328Orientation.signs 3 0x72a0a0737230)) = box30328_16_gram55_run0 := by decide +kernel

theorem box30328_16_gram55_run : box30328_16_gram1_right.bind (run row30328Orientation.signs 3 0x72a0a0737230) = box30328_16_gram55_run0 :=
  box30328_16_gram55_run0_eq

def box30328_16_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram55_run0 0 0 5 7 (-120508546852452) false).map Grid.toRows)
def box30328_16_gram55_left : Option (Grid 12) := box30328_16_gram55_leftRows.map Grid.ofRows
theorem box30328_16_gram55_left_eq : splitChild? row30328Orientation.signs box30328_16_gram55_run0 0 0 5 7 (-120508546852452) false = box30328_16_gram55_left := by decide +kernel

def box30328_16_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram55_run0 0 0 5 7 (-120508546852452) true).map Grid.toRows)
def box30328_16_gram55_right : Option (Grid 12) := box30328_16_gram55_rightRows.map Grid.ofRows
theorem box30328_16_gram55_right_eq : splitChild? row30328Orientation.signs box30328_16_gram55_run0 0 0 5 7 (-120508546852452) true = box30328_16_gram55_right := by decide +kernel

def box30328_16_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram55_left.bind (run row30328Orientation.signs 14 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a672))).map Grid.toRows)
def box30328_16_gram56_run0 : Option (Grid 12) := box30328_16_gram56_run0Rows.map Grid.ofRows
theorem box30328_16_gram56_run0_eq : (box30328_16_gram55_left.bind (run row30328Orientation.signs 14 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a672)) = box30328_16_gram56_run0 := by decide +kernel

theorem box30328_16_gram56_run : box30328_16_gram55_left.bind (run row30328Orientation.signs 14 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a672) = box30328_16_gram56_run0 :=
  box30328_16_gram56_run0_eq

def box30328_16_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram56_run0 0 0 0 5 (68405297885429) false).map Grid.toRows)
def box30328_16_gram56_left : Option (Grid 12) := box30328_16_gram56_leftRows.map Grid.ofRows
theorem box30328_16_gram56_left_eq : splitChild? row30328Orientation.signs box30328_16_gram56_run0 0 0 0 5 (68405297885429) false = box30328_16_gram56_left := by decide +kernel

def box30328_16_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram56_run0 0 0 0 5 (68405297885429) true).map Grid.toRows)
def box30328_16_gram56_right : Option (Grid 12) := box30328_16_gram56_rightRows.map Grid.ofRows
theorem box30328_16_gram56_right_eq : splitChild? row30328Orientation.signs box30328_16_gram56_run0 0 0 0 5 (68405297885429) true = box30328_16_gram56_right := by decide +kernel

theorem box30328_16_gram58_run : box30328_16_gram56_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram56_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram56_right

def box30328_16_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram56_right 0 0 0 7 (160753824860104) false).map Grid.toRows)
def box30328_16_gram58_left : Option (Grid 12) := box30328_16_gram58_leftRows.map Grid.ofRows
theorem box30328_16_gram58_left_eq : splitChild? row30328Orientation.signs box30328_16_gram56_right 0 0 0 7 (160753824860104) false = box30328_16_gram58_left := by decide +kernel

def box30328_16_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram56_right 0 0 0 7 (160753824860104) true).map Grid.toRows)
def box30328_16_gram58_right : Option (Grid 12) := box30328_16_gram58_rightRows.map Grid.ofRows
theorem box30328_16_gram58_right_eq : splitChild? row30328Orientation.signs box30328_16_gram56_right 0 0 0 7 (160753824860104) true = box30328_16_gram58_right := by decide +kernel

def box30328_16_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram58_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_16_gram59_run0 : Option (Grid 12) := box30328_16_gram59_run0Rows.map Grid.ofRows
theorem box30328_16_gram59_run0_eq : (box30328_16_gram58_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_16_gram59_run0 := by decide +kernel

theorem box30328_16_gram59_run : box30328_16_gram58_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_16_gram59_run0 :=
  box30328_16_gram59_run0_eq

def box30328_16_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram59_run0 0 0 5 7 (-163718317599947) false).map Grid.toRows)
def box30328_16_gram59_left : Option (Grid 12) := box30328_16_gram59_leftRows.map Grid.ofRows
theorem box30328_16_gram59_left_eq : splitChild? row30328Orientation.signs box30328_16_gram59_run0 0 0 5 7 (-163718317599947) false = box30328_16_gram59_left := by decide +kernel

def box30328_16_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram59_run0 0 0 5 7 (-163718317599947) true).map Grid.toRows)
def box30328_16_gram59_right : Option (Grid 12) := box30328_16_gram59_rightRows.map Grid.ofRows
theorem box30328_16_gram59_right_eq : splitChild? row30328Orientation.signs box30328_16_gram59_run0 0 0 5 7 (-163718317599947) true = box30328_16_gram59_right := by decide +kernel

theorem box30328_16_gram102_run : box30328_16_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram0_right

def box30328_16_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram0_right 0 0 0 7 (114579561372767) false).map Grid.toRows)
def box30328_16_gram102_left : Option (Grid 12) := box30328_16_gram102_leftRows.map Grid.ofRows
theorem box30328_16_gram102_left_eq : splitChild? row30328Orientation.signs box30328_16_gram0_right 0 0 0 7 (114579561372767) false = box30328_16_gram102_left := by decide +kernel

def box30328_16_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram0_right 0 0 0 7 (114579561372767) true).map Grid.toRows)
def box30328_16_gram102_right : Option (Grid 12) := box30328_16_gram102_rightRows.map Grid.ofRows
theorem box30328_16_gram102_right_eq : splitChild? row30328Orientation.signs box30328_16_gram0_right 0 0 0 7 (114579561372767) true = box30328_16_gram102_right := by decide +kernel

theorem box30328_16_gram103_run : box30328_16_gram102_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram102_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram102_left

def box30328_16_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram102_left 0 0 5 7 (-120508546852452) false).map Grid.toRows)
def box30328_16_gram103_left : Option (Grid 12) := box30328_16_gram103_leftRows.map Grid.ofRows
theorem box30328_16_gram103_left_eq : splitChild? row30328Orientation.signs box30328_16_gram102_left 0 0 5 7 (-120508546852452) false = box30328_16_gram103_left := by decide +kernel

def box30328_16_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram102_left 0 0 5 7 (-120508546852452) true).map Grid.toRows)
def box30328_16_gram103_right : Option (Grid 12) := box30328_16_gram103_rightRows.map Grid.ofRows
theorem box30328_16_gram103_right_eq : splitChild? row30328Orientation.signs box30328_16_gram102_left 0 0 5 7 (-120508546852452) true = box30328_16_gram103_right := by decide +kernel

theorem box30328_16_gram104_run : box30328_16_gram103_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram103_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram103_left

def box30328_16_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram103_left 0 0 0 5 (160753824860104) false).map Grid.toRows)
def box30328_16_gram104_left : Option (Grid 12) := box30328_16_gram104_leftRows.map Grid.ofRows
theorem box30328_16_gram104_left_eq : splitChild? row30328Orientation.signs box30328_16_gram103_left 0 0 0 5 (160753824860104) false = box30328_16_gram104_left := by decide +kernel

def box30328_16_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram103_left 0 0 0 5 (160753824860104) true).map Grid.toRows)
def box30328_16_gram104_right : Option (Grid 12) := box30328_16_gram104_rightRows.map Grid.ofRows
theorem box30328_16_gram104_right_eq : splitChild? row30328Orientation.signs box30328_16_gram103_left 0 0 0 5 (160753824860104) true = box30328_16_gram104_right := by decide +kernel

theorem box30328_16_gram105_run : box30328_16_gram104_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram104_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram104_left

def box30328_16_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram104_left 0 0 0 7 (68405297885429) false).map Grid.toRows)
def box30328_16_gram105_left : Option (Grid 12) := box30328_16_gram105_leftRows.map Grid.ofRows
theorem box30328_16_gram105_left_eq : splitChild? row30328Orientation.signs box30328_16_gram104_left 0 0 0 7 (68405297885429) false = box30328_16_gram105_left := by decide +kernel

def box30328_16_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram104_left 0 0 0 7 (68405297885429) true).map Grid.toRows)
def box30328_16_gram105_right : Option (Grid 12) := box30328_16_gram105_rightRows.map Grid.ofRows
theorem box30328_16_gram105_right_eq : splitChild? row30328Orientation.signs box30328_16_gram104_left 0 0 0 7 (68405297885429) true = box30328_16_gram105_right := by decide +kernel

theorem box30328_16_gram119_run : box30328_16_gram105_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram105_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram105_right

def box30328_16_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram105_right 0 0 5 7 (-163718317599947) false).map Grid.toRows)
def box30328_16_gram119_left : Option (Grid 12) := box30328_16_gram119_leftRows.map Grid.ofRows
theorem box30328_16_gram119_left_eq : splitChild? row30328Orientation.signs box30328_16_gram105_right 0 0 5 7 (-163718317599947) false = box30328_16_gram119_left := by decide +kernel

def box30328_16_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram105_right 0 0 5 7 (-163718317599947) true).map Grid.toRows)
def box30328_16_gram119_right : Option (Grid 12) := box30328_16_gram119_rightRows.map Grid.ofRows
theorem box30328_16_gram119_right_eq : splitChild? row30328Orientation.signs box30328_16_gram105_right 0 0 5 7 (-163718317599947) true = box30328_16_gram119_right := by decide +kernel

def box30328_16_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram119_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_16_gram120_run0 : Option (Grid 12) := box30328_16_gram120_run0Rows.map Grid.ofRows
theorem box30328_16_gram120_run0_eq : (box30328_16_gram119_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_16_gram120_run0 := by decide +kernel

theorem box30328_16_gram120_run : box30328_16_gram119_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_16_gram120_run0 :=
  box30328_16_gram120_run0_eq

def box30328_16_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram120_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
def box30328_16_gram120_left : Option (Grid 12) := box30328_16_gram120_leftRows.map Grid.ofRows
theorem box30328_16_gram120_left_eq : splitChild? row30328Orientation.signs box30328_16_gram120_run0 0 0 0 7 (91492429629098) false = box30328_16_gram120_left := by decide +kernel

def box30328_16_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram120_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
def box30328_16_gram120_right : Option (Grid 12) := box30328_16_gram120_rightRows.map Grid.ofRows
theorem box30328_16_gram120_right_eq : splitChild? row30328Orientation.signs box30328_16_gram120_run0 0 0 0 7 (91492429629098) true = box30328_16_gram120_right := by decide +kernel

def box30328_16_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram120_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_16_gram140_run0 : Option (Grid 12) := box30328_16_gram140_run0Rows.map Grid.ofRows
theorem box30328_16_gram140_run0_eq : (box30328_16_gram120_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_16_gram140_run0 := by decide +kernel

theorem box30328_16_gram140_run : box30328_16_gram120_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_16_gram140_run0 :=
  box30328_16_gram140_run0_eq

def box30328_16_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram140_run0 0 0 0 5 (137666693116435) false).map Grid.toRows)
def box30328_16_gram140_left : Option (Grid 12) := box30328_16_gram140_leftRows.map Grid.ofRows
theorem box30328_16_gram140_left_eq : splitChild? row30328Orientation.signs box30328_16_gram140_run0 0 0 0 5 (137666693116435) false = box30328_16_gram140_left := by decide +kernel

def box30328_16_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram140_run0 0 0 0 5 (137666693116435) true).map Grid.toRows)
def box30328_16_gram140_right : Option (Grid 12) := box30328_16_gram140_rightRows.map Grid.ofRows
theorem box30328_16_gram140_right_eq : splitChild? row30328Orientation.signs box30328_16_gram140_run0 0 0 0 5 (137666693116435) true = box30328_16_gram140_right := by decide +kernel

theorem box30328_16_gram200_run : box30328_16_gram104_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram104_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram104_right

def box30328_16_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram104_right 0 0 0 7 (68405297885429) false).map Grid.toRows)
def box30328_16_gram200_left : Option (Grid 12) := box30328_16_gram200_leftRows.map Grid.ofRows
theorem box30328_16_gram200_left_eq : splitChild? row30328Orientation.signs box30328_16_gram104_right 0 0 0 7 (68405297885429) false = box30328_16_gram200_left := by decide +kernel

def box30328_16_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram104_right 0 0 0 7 (68405297885429) true).map Grid.toRows)
def box30328_16_gram200_right : Option (Grid 12) := box30328_16_gram200_rightRows.map Grid.ofRows
theorem box30328_16_gram200_right_eq : splitChild? row30328Orientation.signs box30328_16_gram104_right 0 0 0 7 (68405297885429) true = box30328_16_gram200_right := by decide +kernel

theorem box30328_16_gram201_run : box30328_16_gram200_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram200_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram200_left

def box30328_16_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram200_left 0 0 5 7 (-163718317599947) false).map Grid.toRows)
def box30328_16_gram201_left : Option (Grid 12) := box30328_16_gram201_leftRows.map Grid.ofRows
theorem box30328_16_gram201_left_eq : splitChild? row30328Orientation.signs box30328_16_gram200_left 0 0 5 7 (-163718317599947) false = box30328_16_gram201_left := by decide +kernel

def box30328_16_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram200_left 0 0 5 7 (-163718317599947) true).map Grid.toRows)
def box30328_16_gram201_right : Option (Grid 12) := box30328_16_gram201_rightRows.map Grid.ofRows
theorem box30328_16_gram201_right_eq : splitChild? row30328Orientation.signs box30328_16_gram200_left 0 0 5 7 (-163718317599947) true = box30328_16_gram201_right := by decide +kernel

def box30328_16_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram201_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_16_gram202_run0 : Option (Grid 12) := box30328_16_gram202_run0Rows.map Grid.ofRows
theorem box30328_16_gram202_run0_eq : (box30328_16_gram201_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_16_gram202_run0 := by decide +kernel

theorem box30328_16_gram202_run : box30328_16_gram201_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_16_gram202_run0 :=
  box30328_16_gram202_run0_eq

def box30328_16_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram202_run0 0 0 0 5 (183840956603773) false).map Grid.toRows)
def box30328_16_gram202_left : Option (Grid 12) := box30328_16_gram202_leftRows.map Grid.ofRows
theorem box30328_16_gram202_left_eq : splitChild? row30328Orientation.signs box30328_16_gram202_run0 0 0 0 5 (183840956603773) false = box30328_16_gram202_left := by decide +kernel

def box30328_16_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram202_run0 0 0 0 5 (183840956603773) true).map Grid.toRows)
def box30328_16_gram202_right : Option (Grid 12) := box30328_16_gram202_rightRows.map Grid.ofRows
theorem box30328_16_gram202_right_eq : splitChild? row30328Orientation.signs box30328_16_gram202_run0 0 0 0 5 (183840956603773) true = box30328_16_gram202_right := by decide +kernel

def box30328_16_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram200_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_16_gram238_run0 : Option (Grid 12) := box30328_16_gram238_run0Rows.map Grid.ofRows
theorem box30328_16_gram238_run0_eq : (box30328_16_gram200_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_16_gram238_run0 := by decide +kernel

theorem box30328_16_gram238_run : box30328_16_gram200_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_16_gram238_run0 :=
  box30328_16_gram238_run0_eq

def box30328_16_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram238_run0 0 0 5 7 (-163718317599947) false).map Grid.toRows)
def box30328_16_gram238_left : Option (Grid 12) := box30328_16_gram238_leftRows.map Grid.ofRows
theorem box30328_16_gram238_left_eq : splitChild? row30328Orientation.signs box30328_16_gram238_run0 0 0 5 7 (-163718317599947) false = box30328_16_gram238_left := by decide +kernel

def box30328_16_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram238_run0 0 0 5 7 (-163718317599947) true).map Grid.toRows)
def box30328_16_gram238_right : Option (Grid 12) := box30328_16_gram238_rightRows.map Grid.ofRows
theorem box30328_16_gram238_right_eq : splitChild? row30328Orientation.signs box30328_16_gram238_run0 0 0 5 7 (-163718317599947) true = box30328_16_gram238_right := by decide +kernel

theorem box30328_16_gram256_run : box30328_16_gram238_right.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram238_right :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram238_right

def box30328_16_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram238_right 0 0 0 5 (183840956603773) false).map Grid.toRows)
def box30328_16_gram256_left : Option (Grid 12) := box30328_16_gram256_leftRows.map Grid.ofRows
theorem box30328_16_gram256_left_eq : splitChild? row30328Orientation.signs box30328_16_gram238_right 0 0 0 5 (183840956603773) false = box30328_16_gram256_left := by decide +kernel

def box30328_16_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram238_right 0 0 0 5 (183840956603773) true).map Grid.toRows)
def box30328_16_gram256_right : Option (Grid 12) := box30328_16_gram256_rightRows.map Grid.ofRows
theorem box30328_16_gram256_right_eq : splitChild? row30328Orientation.signs box30328_16_gram238_right 0 0 0 5 (183840956603773) true = box30328_16_gram256_right := by decide +kernel

theorem box30328_16_gram257_run : box30328_16_gram256_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram256_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram256_left

def box30328_16_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram256_left 0 0 0 7 (91492429629098) false).map Grid.toRows)
def box30328_16_gram257_left : Option (Grid 12) := box30328_16_gram257_leftRows.map Grid.ofRows
theorem box30328_16_gram257_left_eq : splitChild? row30328Orientation.signs box30328_16_gram256_left 0 0 0 7 (91492429629098) false = box30328_16_gram257_left := by decide +kernel

def box30328_16_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram256_left 0 0 0 7 (91492429629098) true).map Grid.toRows)
def box30328_16_gram257_right : Option (Grid 12) := box30328_16_gram257_rightRows.map Grid.ofRows
theorem box30328_16_gram257_right_eq : splitChild? row30328Orientation.signs box30328_16_gram256_left 0 0 0 7 (91492429629098) true = box30328_16_gram257_right := by decide +kernel

def box30328_16_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram256_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
def box30328_16_gram280_run0 : Option (Grid 12) := box30328_16_gram280_run0Rows.map Grid.ofRows
theorem box30328_16_gram280_run0_eq : (box30328_16_gram256_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_16_gram280_run0 := by decide +kernel

theorem box30328_16_gram280_run : box30328_16_gram256_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_16_gram280_run0 :=
  box30328_16_gram280_run0_eq

def box30328_16_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram280_run0 0 0 0 7 (91492429629098) false).map Grid.toRows)
def box30328_16_gram280_left : Option (Grid 12) := box30328_16_gram280_leftRows.map Grid.ofRows
theorem box30328_16_gram280_left_eq : splitChild? row30328Orientation.signs box30328_16_gram280_run0 0 0 0 7 (91492429629098) false = box30328_16_gram280_left := by decide +kernel

def box30328_16_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram280_run0 0 0 0 7 (91492429629098) true).map Grid.toRows)
def box30328_16_gram280_right : Option (Grid 12) := box30328_16_gram280_rightRows.map Grid.ofRows
theorem box30328_16_gram280_right_eq : splitChild? row30328Orientation.signs box30328_16_gram280_run0 0 0 0 7 (91492429629098) true = box30328_16_gram280_right := by decide +kernel

def box30328_16_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram102_right.bind (run row30328Orientation.signs 3 0x72a0a0737230))).map Grid.toRows)
def box30328_16_gram338_run0 : Option (Grid 12) := box30328_16_gram338_run0Rows.map Grid.ofRows
theorem box30328_16_gram338_run0_eq : (box30328_16_gram102_right.bind (run row30328Orientation.signs 3 0x72a0a0737230)) = box30328_16_gram338_run0 := by decide +kernel

theorem box30328_16_gram338_run : box30328_16_gram102_right.bind (run row30328Orientation.signs 3 0x72a0a0737230) = box30328_16_gram338_run0 :=
  box30328_16_gram338_run0_eq

def box30328_16_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram338_run0 0 0 5 7 (-120508546852452) false).map Grid.toRows)
def box30328_16_gram338_left : Option (Grid 12) := box30328_16_gram338_leftRows.map Grid.ofRows
theorem box30328_16_gram338_left_eq : splitChild? row30328Orientation.signs box30328_16_gram338_run0 0 0 5 7 (-120508546852452) false = box30328_16_gram338_left := by decide +kernel

def box30328_16_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram338_run0 0 0 5 7 (-120508546852452) true).map Grid.toRows)
def box30328_16_gram338_right : Option (Grid 12) := box30328_16_gram338_rightRows.map Grid.ofRows
theorem box30328_16_gram338_right_eq : splitChild? row30328Orientation.signs box30328_16_gram338_run0 0 0 5 7 (-120508546852452) true = box30328_16_gram338_right := by decide +kernel

def box30328_16_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram338_left.bind (run row30328Orientation.signs 14 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a672))).map Grid.toRows)
def box30328_16_gram339_run0 : Option (Grid 12) := box30328_16_gram339_run0Rows.map Grid.ofRows
theorem box30328_16_gram339_run0_eq : (box30328_16_gram338_left.bind (run row30328Orientation.signs 14 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a672)) = box30328_16_gram339_run0 := by decide +kernel

theorem box30328_16_gram339_run : box30328_16_gram338_left.bind (run row30328Orientation.signs 14 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a672) = box30328_16_gram339_run0 :=
  box30328_16_gram339_run0_eq

def box30328_16_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram339_run0 0 0 0 5 (160753824860104) false).map Grid.toRows)
def box30328_16_gram339_left : Option (Grid 12) := box30328_16_gram339_leftRows.map Grid.ofRows
theorem box30328_16_gram339_left_eq : splitChild? row30328Orientation.signs box30328_16_gram339_run0 0 0 0 5 (160753824860104) false = box30328_16_gram339_left := by decide +kernel

def box30328_16_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram339_run0 0 0 0 5 (160753824860104) true).map Grid.toRows)
def box30328_16_gram339_right : Option (Grid 12) := box30328_16_gram339_rightRows.map Grid.ofRows
theorem box30328_16_gram339_right_eq : splitChild? row30328Orientation.signs box30328_16_gram339_run0 0 0 0 5 (160753824860104) true = box30328_16_gram339_right := by decide +kernel

theorem box30328_16_gram340_run : box30328_16_gram339_left.bind (run row30328Orientation.signs 0 0x0) = box30328_16_gram339_left :=
  run_from_zero row30328Orientation.signs 0 box30328_16_gram339_left

def box30328_16_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram339_left 0 0 0 7 (160753824860104) false).map Grid.toRows)
def box30328_16_gram340_left : Option (Grid 12) := box30328_16_gram340_leftRows.map Grid.ofRows
theorem box30328_16_gram340_left_eq : splitChild? row30328Orientation.signs box30328_16_gram339_left 0 0 0 7 (160753824860104) false = box30328_16_gram340_left := by decide +kernel

def box30328_16_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram339_left 0 0 0 7 (160753824860104) true).map Grid.toRows)
def box30328_16_gram340_right : Option (Grid 12) := box30328_16_gram340_rightRows.map Grid.ofRows
theorem box30328_16_gram340_right_eq : splitChild? row30328Orientation.signs box30328_16_gram339_left 0 0 0 7 (160753824860104) true = box30328_16_gram340_right := by decide +kernel

def box30328_16_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram340_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_16_gram341_run0 : Option (Grid 12) := box30328_16_gram341_run0Rows.map Grid.ofRows
theorem box30328_16_gram341_run0_eq : (box30328_16_gram340_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_16_gram341_run0 := by decide +kernel

theorem box30328_16_gram341_run : box30328_16_gram340_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_16_gram341_run0 :=
  box30328_16_gram341_run0_eq

def box30328_16_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram341_run0 0 0 5 7 (-163718317599947) false).map Grid.toRows)
def box30328_16_gram341_left : Option (Grid 12) := box30328_16_gram341_leftRows.map Grid.ofRows
theorem box30328_16_gram341_left_eq : splitChild? row30328Orientation.signs box30328_16_gram341_run0 0 0 5 7 (-163718317599947) false = box30328_16_gram341_left := by decide +kernel

def box30328_16_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram341_run0 0 0 5 7 (-163718317599947) true).map Grid.toRows)
def box30328_16_gram341_right : Option (Grid 12) := box30328_16_gram341_rightRows.map Grid.ofRows
theorem box30328_16_gram341_right_eq : splitChild? row30328Orientation.signs box30328_16_gram341_run0 0 0 5 7 (-163718317599947) true = box30328_16_gram341_right := by decide +kernel

def box30328_16_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_16_gram341_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_16_gram359_run0 : Option (Grid 12) := box30328_16_gram359_run0Rows.map Grid.ofRows
theorem box30328_16_gram359_run0_eq : (box30328_16_gram341_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_16_gram359_run0 := by decide +kernel

theorem box30328_16_gram359_run : box30328_16_gram341_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_16_gram359_run0 :=
  box30328_16_gram359_run0_eq

def box30328_16_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram359_run0 0 0 0 5 (137666693116435) false).map Grid.toRows)
def box30328_16_gram359_left : Option (Grid 12) := box30328_16_gram359_leftRows.map Grid.ofRows
theorem box30328_16_gram359_left_eq : splitChild? row30328Orientation.signs box30328_16_gram359_run0 0 0 0 5 (137666693116435) false = box30328_16_gram359_left := by decide +kernel

def box30328_16_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_16_gram359_run0 0 0 0 5 (137666693116435) true).map Grid.toRows)
def box30328_16_gram359_right : Option (Grid 12) := box30328_16_gram359_rightRows.map Grid.ofRows
theorem box30328_16_gram359_right_eq : splitChild? row30328Orientation.signs box30328_16_gram359_run0 0 0 0 5 (137666693116435) true = box30328_16_gram359_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
