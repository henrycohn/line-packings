module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_18_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (207112806300908, 207297524254374)))).map Grid.toRows)
def box30328_18_start : Option (Grid 12) := box30328_18_startRows.map Grid.ofRows
theorem box30328_18_start_eq : (some (angleStart row30328Pattern row30328Cuts (207112806300908, 207297524254374))) = box30328_18_start := by decide +kernel

def box30328_18_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_start.bind (run row30328Orientation.signs 4 0x729692a665a26320))).map Grid.toRows)
def box30328_18_gram0_run0 : Option (Grid 12) := box30328_18_gram0_run0Rows.map Grid.ofRows
theorem box30328_18_gram0_run0_eq : (box30328_18_start.bind (run row30328Orientation.signs 4 0x729692a665a26320)) = box30328_18_gram0_run0 := by decide +kernel

theorem box30328_18_gram0_run : box30328_18_start.bind (run row30328Orientation.signs 4 0x729692a665a26320) = box30328_18_gram0_run0 :=
  box30328_18_gram0_run0_eq

def box30328_18_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram0_run0 0 0 0 5 (115307465558144) false).map Grid.toRows)
def box30328_18_gram0_left : Option (Grid 12) := box30328_18_gram0_leftRows.map Grid.ofRows
theorem box30328_18_gram0_left_eq : splitChild? row30328Orientation.signs box30328_18_gram0_run0 0 0 0 5 (115307465558144) false = box30328_18_gram0_left := by decide +kernel

def box30328_18_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram0_run0 0 0 0 5 (115307465558144) true).map Grid.toRows)
def box30328_18_gram0_right : Option (Grid 12) := box30328_18_gram0_rightRows.map Grid.ofRows
theorem box30328_18_gram0_right_eq : splitChild? row30328Orientation.signs box30328_18_gram0_run0 0 0 0 5 (115307465558144) true = box30328_18_gram0_right := by decide +kernel

def box30328_18_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram0_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
def box30328_18_gram1_run0 : Option (Grid 12) := box30328_18_gram1_run0Rows.map Grid.ofRows
theorem box30328_18_gram1_run0_eq : (box30328_18_gram0_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_18_gram1_run0 := by decide +kernel

theorem box30328_18_gram1_run : box30328_18_gram0_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_18_gram1_run0 :=
  box30328_18_gram1_run0_eq

def box30328_18_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram1_run0 0 0 0 7 (115307465558144) false).map Grid.toRows)
def box30328_18_gram1_left : Option (Grid 12) := box30328_18_gram1_leftRows.map Grid.ofRows
theorem box30328_18_gram1_left_eq : splitChild? row30328Orientation.signs box30328_18_gram1_run0 0 0 0 7 (115307465558144) false = box30328_18_gram1_left := by decide +kernel

def box30328_18_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram1_run0 0 0 0 7 (115307465558144) true).map Grid.toRows)
def box30328_18_gram1_right : Option (Grid 12) := box30328_18_gram1_rightRows.map Grid.ofRows
theorem box30328_18_gram1_right_eq : splitChild? row30328Orientation.signs box30328_18_gram1_run0 0 0 0 7 (115307465558144) true = box30328_18_gram1_right := by decide +kernel

theorem box30328_18_gram2_run : box30328_18_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram1_left

def box30328_18_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram1_left 0 0 5 7 (-121801230807441) false).map Grid.toRows)
def box30328_18_gram2_left : Option (Grid 12) := box30328_18_gram2_leftRows.map Grid.ofRows
theorem box30328_18_gram2_left_eq : splitChild? row30328Orientation.signs box30328_18_gram1_left 0 0 5 7 (-121801230807441) false = box30328_18_gram2_left := by decide +kernel

def box30328_18_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram1_left 0 0 5 7 (-121801230807441) true).map Grid.toRows)
def box30328_18_gram2_right : Option (Grid 12) := box30328_18_gram2_rightRows.map Grid.ofRows
theorem box30328_18_gram2_right_eq : splitChild? row30328Orientation.signs box30328_18_gram1_left 0 0 5 7 (-121801230807441) true = box30328_18_gram2_right := by decide +kernel

theorem box30328_18_gram3_run : box30328_18_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram2_left

def box30328_18_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram2_left 0 0 0 5 (69312436210029) false).map Grid.toRows)
def box30328_18_gram3_left : Option (Grid 12) := box30328_18_gram3_leftRows.map Grid.ofRows
theorem box30328_18_gram3_left_eq : splitChild? row30328Orientation.signs box30328_18_gram2_left 0 0 0 5 (69312436210029) false = box30328_18_gram3_left := by decide +kernel

def box30328_18_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram2_left 0 0 0 5 (69312436210029) true).map Grid.toRows)
def box30328_18_gram3_right : Option (Grid 12) := box30328_18_gram3_rightRows.map Grid.ofRows
theorem box30328_18_gram3_right_eq : splitChild? row30328Orientation.signs box30328_18_gram2_left 0 0 0 5 (69312436210029) true = box30328_18_gram3_right := by decide +kernel

def box30328_18_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
def box30328_18_gram5_run0 : Option (Grid 12) := box30328_18_gram5_run0Rows.map Grid.ofRows
theorem box30328_18_gram5_run0_eq : (box30328_18_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_18_gram5_run0 := by decide +kernel

theorem box30328_18_gram5_run : box30328_18_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_18_gram5_run0 :=
  box30328_18_gram5_run0_eq

def box30328_18_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram5_run0 0 0 0 7 (69312436210029) false).map Grid.toRows)
def box30328_18_gram5_left : Option (Grid 12) := box30328_18_gram5_leftRows.map Grid.ofRows
theorem box30328_18_gram5_left_eq : splitChild? row30328Orientation.signs box30328_18_gram5_run0 0 0 0 7 (69312436210029) false = box30328_18_gram5_left := by decide +kernel

def box30328_18_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram5_run0 0 0 0 7 (69312436210029) true).map Grid.toRows)
def box30328_18_gram5_right : Option (Grid 12) := box30328_18_gram5_rightRows.map Grid.ofRows
theorem box30328_18_gram5_right_eq : splitChild? row30328Orientation.signs box30328_18_gram5_run0 0 0 0 7 (69312436210029) true = box30328_18_gram5_right := by decide +kernel

def box30328_18_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram5_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_18_gram9_run0 : Option (Grid 12) := box30328_18_gram9_run0Rows.map Grid.ofRows
theorem box30328_18_gram9_run0_eq : (box30328_18_gram5_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_18_gram9_run0 := by decide +kernel

theorem box30328_18_gram9_run : box30328_18_gram5_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_18_gram9_run0 :=
  box30328_18_gram9_run0_eq

def box30328_18_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram9_run0 0 0 5 7 (-164549377530908) false).map Grid.toRows)
def box30328_18_gram9_left : Option (Grid 12) := box30328_18_gram9_leftRows.map Grid.ofRows
theorem box30328_18_gram9_left_eq : splitChild? row30328Orientation.signs box30328_18_gram9_run0 0 0 5 7 (-164549377530908) false = box30328_18_gram9_left := by decide +kernel

def box30328_18_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram9_run0 0 0 5 7 (-164549377530908) true).map Grid.toRows)
def box30328_18_gram9_right : Option (Grid 12) := box30328_18_gram9_rightRows.map Grid.ofRows
theorem box30328_18_gram9_right_eq : splitChild? row30328Orientation.signs box30328_18_gram9_run0 0 0 5 7 (-164549377530908) true = box30328_18_gram9_right := by decide +kernel

def box30328_18_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram9_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_18_gram10_run0 : Option (Grid 12) := box30328_18_gram10_run0Rows.map Grid.ofRows
theorem box30328_18_gram10_run0_eq : (box30328_18_gram9_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_18_gram10_run0 := by decide +kernel

theorem box30328_18_gram10_run : box30328_18_gram9_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_18_gram10_run0 :=
  box30328_18_gram10_run0_eq

def box30328_18_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram10_run0 0 0 0 5 (92309950884086) false).map Grid.toRows)
def box30328_18_gram10_left : Option (Grid 12) := box30328_18_gram10_leftRows.map Grid.ofRows
theorem box30328_18_gram10_left_eq : splitChild? row30328Orientation.signs box30328_18_gram10_run0 0 0 0 5 (92309950884086) false = box30328_18_gram10_left := by decide +kernel

def box30328_18_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram10_run0 0 0 0 5 (92309950884086) true).map Grid.toRows)
def box30328_18_gram10_right : Option (Grid 12) := box30328_18_gram10_rightRows.map Grid.ofRows
theorem box30328_18_gram10_right_eq : splitChild? row30328Orientation.signs box30328_18_gram10_run0 0 0 0 5 (92309950884086) true = box30328_18_gram10_right := by decide +kernel

def box30328_18_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram1_right.bind (run row30328Orientation.signs 4 0x72a6a073a6727230))).map Grid.toRows)
def box30328_18_gram55_run0 : Option (Grid 12) := box30328_18_gram55_run0Rows.map Grid.ofRows
theorem box30328_18_gram55_run0_eq : (box30328_18_gram1_right.bind (run row30328Orientation.signs 4 0x72a6a073a6727230)) = box30328_18_gram55_run0 := by decide +kernel

theorem box30328_18_gram55_run : box30328_18_gram1_right.bind (run row30328Orientation.signs 4 0x72a6a073a6727230) = box30328_18_gram55_run0 :=
  box30328_18_gram55_run0_eq

def box30328_18_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram55_run0 0 0 5 7 (-121801230807441) false).map Grid.toRows)
def box30328_18_gram55_left : Option (Grid 12) := box30328_18_gram55_leftRows.map Grid.ofRows
theorem box30328_18_gram55_left_eq : splitChild? row30328Orientation.signs box30328_18_gram55_run0 0 0 5 7 (-121801230807441) false = box30328_18_gram55_left := by decide +kernel

def box30328_18_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram55_run0 0 0 5 7 (-121801230807441) true).map Grid.toRows)
def box30328_18_gram55_right : Option (Grid 12) := box30328_18_gram55_rightRows.map Grid.ofRows
theorem box30328_18_gram55_right_eq : splitChild? row30328Orientation.signs box30328_18_gram55_run0 0 0 5 7 (-121801230807441) true = box30328_18_gram55_right := by decide +kernel

def box30328_18_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram55_left.bind (run row30328Orientation.signs 6 0x72a6a67272a6a67272a6a672))).map Grid.toRows)
def box30328_18_gram56_run0 : Option (Grid 12) := box30328_18_gram56_run0Rows.map Grid.ofRows
theorem box30328_18_gram56_run0_eq : (box30328_18_gram55_left.bind (run row30328Orientation.signs 6 0x72a6a67272a6a67272a6a672)) = box30328_18_gram56_run0 := by decide +kernel

theorem box30328_18_gram56_run : box30328_18_gram55_left.bind (run row30328Orientation.signs 6 0x72a6a67272a6a67272a6a672) = box30328_18_gram56_run0 :=
  box30328_18_gram56_run0_eq

def box30328_18_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram56_run0 0 0 0 5 (69312436210029) false).map Grid.toRows)
def box30328_18_gram56_left : Option (Grid 12) := box30328_18_gram56_leftRows.map Grid.ofRows
theorem box30328_18_gram56_left_eq : splitChild? row30328Orientation.signs box30328_18_gram56_run0 0 0 0 5 (69312436210029) false = box30328_18_gram56_left := by decide +kernel

def box30328_18_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram56_run0 0 0 0 5 (69312436210029) true).map Grid.toRows)
def box30328_18_gram56_right : Option (Grid 12) := box30328_18_gram56_rightRows.map Grid.ofRows
theorem box30328_18_gram56_right_eq : splitChild? row30328Orientation.signs box30328_18_gram56_run0 0 0 0 5 (69312436210029) true = box30328_18_gram56_right := by decide +kernel

theorem box30328_18_gram58_run : box30328_18_gram56_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram56_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram56_right

def box30328_18_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram56_right 0 0 0 7 (161302494906259) false).map Grid.toRows)
def box30328_18_gram58_left : Option (Grid 12) := box30328_18_gram58_leftRows.map Grid.ofRows
theorem box30328_18_gram58_left_eq : splitChild? row30328Orientation.signs box30328_18_gram56_right 0 0 0 7 (161302494906259) false = box30328_18_gram58_left := by decide +kernel

def box30328_18_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram56_right 0 0 0 7 (161302494906259) true).map Grid.toRows)
def box30328_18_gram58_right : Option (Grid 12) := box30328_18_gram58_rightRows.map Grid.ofRows
theorem box30328_18_gram58_right_eq : splitChild? row30328Orientation.signs box30328_18_gram56_right 0 0 0 7 (161302494906259) true = box30328_18_gram58_right := by decide +kernel

def box30328_18_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram58_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_18_gram59_run0 : Option (Grid 12) := box30328_18_gram59_run0Rows.map Grid.ofRows
theorem box30328_18_gram59_run0_eq : (box30328_18_gram58_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_18_gram59_run0 := by decide +kernel

theorem box30328_18_gram59_run : box30328_18_gram58_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_18_gram59_run0 :=
  box30328_18_gram59_run0_eq

def box30328_18_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram59_run0 0 0 5 7 (-164549377530908) false).map Grid.toRows)
def box30328_18_gram59_left : Option (Grid 12) := box30328_18_gram59_leftRows.map Grid.ofRows
theorem box30328_18_gram59_left_eq : splitChild? row30328Orientation.signs box30328_18_gram59_run0 0 0 5 7 (-164549377530908) false = box30328_18_gram59_left := by decide +kernel

def box30328_18_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram59_run0 0 0 5 7 (-164549377530908) true).map Grid.toRows)
def box30328_18_gram59_right : Option (Grid 12) := box30328_18_gram59_rightRows.map Grid.ofRows
theorem box30328_18_gram59_right_eq : splitChild? row30328Orientation.signs box30328_18_gram59_run0 0 0 5 7 (-164549377530908) true = box30328_18_gram59_right := by decide +kernel

def box30328_18_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_18_gram110_run0 : Option (Grid 12) := box30328_18_gram110_run0Rows.map Grid.ofRows
theorem box30328_18_gram110_run0_eq : (box30328_18_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_18_gram110_run0 := by decide +kernel

theorem box30328_18_gram110_run : box30328_18_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_18_gram110_run0 :=
  box30328_18_gram110_run0_eq

def box30328_18_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram110_run0 0 0 0 7 (115307465558144) false).map Grid.toRows)
def box30328_18_gram110_left : Option (Grid 12) := box30328_18_gram110_leftRows.map Grid.ofRows
theorem box30328_18_gram110_left_eq : splitChild? row30328Orientation.signs box30328_18_gram110_run0 0 0 0 7 (115307465558144) false = box30328_18_gram110_left := by decide +kernel

def box30328_18_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram110_run0 0 0 0 7 (115307465558144) true).map Grid.toRows)
def box30328_18_gram110_right : Option (Grid 12) := box30328_18_gram110_rightRows.map Grid.ofRows
theorem box30328_18_gram110_right_eq : splitChild? row30328Orientation.signs box30328_18_gram110_run0 0 0 0 7 (115307465558144) true = box30328_18_gram110_right := by decide +kernel

theorem box30328_18_gram111_run : box30328_18_gram110_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram110_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram110_left

def box30328_18_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram110_left 0 0 5 7 (-121801230807441) false).map Grid.toRows)
def box30328_18_gram111_left : Option (Grid 12) := box30328_18_gram111_leftRows.map Grid.ofRows
theorem box30328_18_gram111_left_eq : splitChild? row30328Orientation.signs box30328_18_gram110_left 0 0 5 7 (-121801230807441) false = box30328_18_gram111_left := by decide +kernel

def box30328_18_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram110_left 0 0 5 7 (-121801230807441) true).map Grid.toRows)
def box30328_18_gram111_right : Option (Grid 12) := box30328_18_gram111_rightRows.map Grid.ofRows
theorem box30328_18_gram111_right_eq : splitChild? row30328Orientation.signs box30328_18_gram110_left 0 0 5 7 (-121801230807441) true = box30328_18_gram111_right := by decide +kernel

theorem box30328_18_gram112_run : box30328_18_gram111_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram111_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram111_left

def box30328_18_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram111_left 0 0 0 5 (161302494906259) false).map Grid.toRows)
def box30328_18_gram112_left : Option (Grid 12) := box30328_18_gram112_leftRows.map Grid.ofRows
theorem box30328_18_gram112_left_eq : splitChild? row30328Orientation.signs box30328_18_gram111_left 0 0 0 5 (161302494906259) false = box30328_18_gram112_left := by decide +kernel

def box30328_18_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram111_left 0 0 0 5 (161302494906259) true).map Grid.toRows)
def box30328_18_gram112_right : Option (Grid 12) := box30328_18_gram112_rightRows.map Grid.ofRows
theorem box30328_18_gram112_right_eq : splitChild? row30328Orientation.signs box30328_18_gram111_left 0 0 0 5 (161302494906259) true = box30328_18_gram112_right := by decide +kernel

theorem box30328_18_gram113_run : box30328_18_gram112_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram112_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram112_left

def box30328_18_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram112_left 0 0 0 7 (69312436210029) false).map Grid.toRows)
def box30328_18_gram113_left : Option (Grid 12) := box30328_18_gram113_leftRows.map Grid.ofRows
theorem box30328_18_gram113_left_eq : splitChild? row30328Orientation.signs box30328_18_gram112_left 0 0 0 7 (69312436210029) false = box30328_18_gram113_left := by decide +kernel

def box30328_18_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram112_left 0 0 0 7 (69312436210029) true).map Grid.toRows)
def box30328_18_gram113_right : Option (Grid 12) := box30328_18_gram113_rightRows.map Grid.ofRows
theorem box30328_18_gram113_right_eq : splitChild? row30328Orientation.signs box30328_18_gram112_left 0 0 0 7 (69312436210029) true = box30328_18_gram113_right := by decide +kernel

theorem box30328_18_gram129_run : box30328_18_gram113_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram113_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram113_right

def box30328_18_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram113_right 0 0 5 7 (-164549377530908) false).map Grid.toRows)
def box30328_18_gram129_left : Option (Grid 12) := box30328_18_gram129_leftRows.map Grid.ofRows
theorem box30328_18_gram129_left_eq : splitChild? row30328Orientation.signs box30328_18_gram113_right 0 0 5 7 (-164549377530908) false = box30328_18_gram129_left := by decide +kernel

def box30328_18_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram113_right 0 0 5 7 (-164549377530908) true).map Grid.toRows)
def box30328_18_gram129_right : Option (Grid 12) := box30328_18_gram129_rightRows.map Grid.ofRows
theorem box30328_18_gram129_right_eq : splitChild? row30328Orientation.signs box30328_18_gram113_right 0 0 5 7 (-164549377530908) true = box30328_18_gram129_right := by decide +kernel

def box30328_18_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram129_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_18_gram130_run0 : Option (Grid 12) := box30328_18_gram130_run0Rows.map Grid.ofRows
theorem box30328_18_gram130_run0_eq : (box30328_18_gram129_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_18_gram130_run0 := by decide +kernel

theorem box30328_18_gram130_run : box30328_18_gram129_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_18_gram130_run0 :=
  box30328_18_gram130_run0_eq

def box30328_18_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram130_run0 0 0 0 5 (138304980232201) false).map Grid.toRows)
def box30328_18_gram130_left : Option (Grid 12) := box30328_18_gram130_leftRows.map Grid.ofRows
theorem box30328_18_gram130_left_eq : splitChild? row30328Orientation.signs box30328_18_gram130_run0 0 0 0 5 (138304980232201) false = box30328_18_gram130_left := by decide +kernel

def box30328_18_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram130_run0 0 0 0 5 (138304980232201) true).map Grid.toRows)
def box30328_18_gram130_right : Option (Grid 12) := box30328_18_gram130_rightRows.map Grid.ofRows
theorem box30328_18_gram130_right_eq : splitChild? row30328Orientation.signs box30328_18_gram130_run0 0 0 0 5 (138304980232201) true = box30328_18_gram130_right := by decide +kernel

def box30328_18_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram130_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_18_gram131_run0 : Option (Grid 12) := box30328_18_gram131_run0Rows.map Grid.ofRows
theorem box30328_18_gram131_run0_eq : (box30328_18_gram130_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram131_run0 := by decide +kernel

theorem box30328_18_gram131_run : box30328_18_gram130_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram131_run0 :=
  box30328_18_gram131_run0_eq

def box30328_18_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram131_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
def box30328_18_gram131_left : Option (Grid 12) := box30328_18_gram131_leftRows.map Grid.ofRows
theorem box30328_18_gram131_left_eq : splitChild? row30328Orientation.signs box30328_18_gram131_run0 0 0 0 7 (92309950884086) false = box30328_18_gram131_left := by decide +kernel

def box30328_18_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram131_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
def box30328_18_gram131_right : Option (Grid 12) := box30328_18_gram131_rightRows.map Grid.ofRows
theorem box30328_18_gram131_right_eq : splitChild? row30328Orientation.signs box30328_18_gram131_run0 0 0 0 7 (92309950884086) true = box30328_18_gram131_right := by decide +kernel

theorem box30328_18_gram222_run : box30328_18_gram112_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram112_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram112_right

def box30328_18_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram112_right 0 0 0 7 (69312436210029) false).map Grid.toRows)
def box30328_18_gram222_left : Option (Grid 12) := box30328_18_gram222_leftRows.map Grid.ofRows
theorem box30328_18_gram222_left_eq : splitChild? row30328Orientation.signs box30328_18_gram112_right 0 0 0 7 (69312436210029) false = box30328_18_gram222_left := by decide +kernel

def box30328_18_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram112_right 0 0 0 7 (69312436210029) true).map Grid.toRows)
def box30328_18_gram222_right : Option (Grid 12) := box30328_18_gram222_rightRows.map Grid.ofRows
theorem box30328_18_gram222_right_eq : splitChild? row30328Orientation.signs box30328_18_gram112_right 0 0 0 7 (69312436210029) true = box30328_18_gram222_right := by decide +kernel

theorem box30328_18_gram223_run : box30328_18_gram222_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram222_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram222_left

def box30328_18_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram222_left 0 0 5 7 (-164549377530908) false).map Grid.toRows)
def box30328_18_gram223_left : Option (Grid 12) := box30328_18_gram223_leftRows.map Grid.ofRows
theorem box30328_18_gram223_left_eq : splitChild? row30328Orientation.signs box30328_18_gram222_left 0 0 5 7 (-164549377530908) false = box30328_18_gram223_left := by decide +kernel

def box30328_18_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram222_left 0 0 5 7 (-164549377530908) true).map Grid.toRows)
def box30328_18_gram223_right : Option (Grid 12) := box30328_18_gram223_rightRows.map Grid.ofRows
theorem box30328_18_gram223_right_eq : splitChild? row30328Orientation.signs box30328_18_gram222_left 0 0 5 7 (-164549377530908) true = box30328_18_gram223_right := by decide +kernel

def box30328_18_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram223_left.bind (run row30328Orientation.signs 7 0x71a5a05172b5a1b571b5b2a5ba75))).map Grid.toRows)
def box30328_18_gram224_run0 : Option (Grid 12) := box30328_18_gram224_run0Rows.map Grid.ofRows
theorem box30328_18_gram224_run0_eq : (box30328_18_gram223_left.bind (run row30328Orientation.signs 7 0x71a5a05172b5a1b571b5b2a5ba75)) = box30328_18_gram224_run0 := by decide +kernel

theorem box30328_18_gram224_run : box30328_18_gram223_left.bind (run row30328Orientation.signs 7 0x71a5a05172b5a1b571b5b2a5ba75) = box30328_18_gram224_run0 :=
  box30328_18_gram224_run0_eq

def box30328_18_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram224_run0 0 0 0 5 (184300009580316) false).map Grid.toRows)
def box30328_18_gram224_left : Option (Grid 12) := box30328_18_gram224_leftRows.map Grid.ofRows
theorem box30328_18_gram224_left_eq : splitChild? row30328Orientation.signs box30328_18_gram224_run0 0 0 0 5 (184300009580316) false = box30328_18_gram224_left := by decide +kernel

def box30328_18_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram224_run0 0 0 0 5 (184300009580316) true).map Grid.toRows)
def box30328_18_gram224_right : Option (Grid 12) := box30328_18_gram224_rightRows.map Grid.ofRows
theorem box30328_18_gram224_right_eq : splitChild? row30328Orientation.signs box30328_18_gram224_run0 0 0 0 5 (184300009580316) true = box30328_18_gram224_right := by decide +kernel

def box30328_18_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram222_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_18_gram266_run0 : Option (Grid 12) := box30328_18_gram266_run0Rows.map Grid.ofRows
theorem box30328_18_gram266_run0_eq : (box30328_18_gram222_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_18_gram266_run0 := by decide +kernel

theorem box30328_18_gram266_run : box30328_18_gram222_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_18_gram266_run0 :=
  box30328_18_gram266_run0_eq

def box30328_18_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram266_run0 0 0 5 7 (-164549377530908) false).map Grid.toRows)
def box30328_18_gram266_left : Option (Grid 12) := box30328_18_gram266_leftRows.map Grid.ofRows
theorem box30328_18_gram266_left_eq : splitChild? row30328Orientation.signs box30328_18_gram266_run0 0 0 5 7 (-164549377530908) false = box30328_18_gram266_left := by decide +kernel

def box30328_18_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram266_run0 0 0 5 7 (-164549377530908) true).map Grid.toRows)
def box30328_18_gram266_right : Option (Grid 12) := box30328_18_gram266_rightRows.map Grid.ofRows
theorem box30328_18_gram266_right_eq : splitChild? row30328Orientation.signs box30328_18_gram266_run0 0 0 5 7 (-164549377530908) true = box30328_18_gram266_right := by decide +kernel

theorem box30328_18_gram284_run : box30328_18_gram266_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram266_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram266_right

def box30328_18_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram266_right 0 0 0 5 (184300009580316) false).map Grid.toRows)
def box30328_18_gram284_left : Option (Grid 12) := box30328_18_gram284_leftRows.map Grid.ofRows
theorem box30328_18_gram284_left_eq : splitChild? row30328Orientation.signs box30328_18_gram266_right 0 0 0 5 (184300009580316) false = box30328_18_gram284_left := by decide +kernel

def box30328_18_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram266_right 0 0 0 5 (184300009580316) true).map Grid.toRows)
def box30328_18_gram284_right : Option (Grid 12) := box30328_18_gram284_rightRows.map Grid.ofRows
theorem box30328_18_gram284_right_eq : splitChild? row30328Orientation.signs box30328_18_gram266_right 0 0 0 5 (184300009580316) true = box30328_18_gram284_right := by decide +kernel

def box30328_18_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram284_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_18_gram285_run0 : Option (Grid 12) := box30328_18_gram285_run0Rows.map Grid.ofRows
theorem box30328_18_gram285_run0_eq : (box30328_18_gram284_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_18_gram285_run0 := by decide +kernel

theorem box30328_18_gram285_run : box30328_18_gram284_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_18_gram285_run0 :=
  box30328_18_gram285_run0_eq

def box30328_18_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram285_run0 0 0 0 7 (92309950884086) false).map Grid.toRows)
def box30328_18_gram285_left : Option (Grid 12) := box30328_18_gram285_leftRows.map Grid.ofRows
theorem box30328_18_gram285_left_eq : splitChild? row30328Orientation.signs box30328_18_gram285_run0 0 0 0 7 (92309950884086) false = box30328_18_gram285_left := by decide +kernel

def box30328_18_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram285_run0 0 0 0 7 (92309950884086) true).map Grid.toRows)
def box30328_18_gram285_right : Option (Grid 12) := box30328_18_gram285_rightRows.map Grid.ofRows
theorem box30328_18_gram285_right_eq : splitChild? row30328Orientation.signs box30328_18_gram285_run0 0 0 0 7 (92309950884086) true = box30328_18_gram285_right := by decide +kernel

theorem box30328_18_gram312_run : box30328_18_gram284_right.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram284_right :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram284_right

def box30328_18_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram284_right 0 0 0 7 (92309950884086) false).map Grid.toRows)
def box30328_18_gram312_left : Option (Grid 12) := box30328_18_gram312_leftRows.map Grid.ofRows
theorem box30328_18_gram312_left_eq : splitChild? row30328Orientation.signs box30328_18_gram284_right 0 0 0 7 (92309950884086) false = box30328_18_gram312_left := by decide +kernel

def box30328_18_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram284_right 0 0 0 7 (92309950884086) true).map Grid.toRows)
def box30328_18_gram312_right : Option (Grid 12) := box30328_18_gram312_rightRows.map Grid.ofRows
theorem box30328_18_gram312_right_eq : splitChild? row30328Orientation.signs box30328_18_gram284_right 0 0 0 7 (92309950884086) true = box30328_18_gram312_right := by decide +kernel

theorem box30328_18_gram313_run : box30328_18_gram312_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram312_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram312_left

def box30328_18_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram312_left 0 0 5 7 (-143175304169175) false).map Grid.toRows)
def box30328_18_gram313_left : Option (Grid 12) := box30328_18_gram313_leftRows.map Grid.ofRows
theorem box30328_18_gram313_left_eq : splitChild? row30328Orientation.signs box30328_18_gram312_left 0 0 5 7 (-143175304169175) false = box30328_18_gram313_left := by decide +kernel

def box30328_18_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram312_left 0 0 5 7 (-143175304169175) true).map Grid.toRows)
def box30328_18_gram313_right : Option (Grid 12) := box30328_18_gram313_rightRows.map Grid.ofRows
theorem box30328_18_gram313_right_eq : splitChild? row30328Orientation.signs box30328_18_gram312_left 0 0 5 7 (-143175304169175) true = box30328_18_gram313_right := by decide +kernel

def box30328_18_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram110_right.bind (run row30328Orientation.signs 4 0x72a6a073a6727230))).map Grid.toRows)
def box30328_18_gram370_run0 : Option (Grid 12) := box30328_18_gram370_run0Rows.map Grid.ofRows
theorem box30328_18_gram370_run0_eq : (box30328_18_gram110_right.bind (run row30328Orientation.signs 4 0x72a6a073a6727230)) = box30328_18_gram370_run0 := by decide +kernel

theorem box30328_18_gram370_run : box30328_18_gram110_right.bind (run row30328Orientation.signs 4 0x72a6a073a6727230) = box30328_18_gram370_run0 :=
  box30328_18_gram370_run0_eq

def box30328_18_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram370_run0 0 0 5 7 (-121801230807441) false).map Grid.toRows)
def box30328_18_gram370_left : Option (Grid 12) := box30328_18_gram370_leftRows.map Grid.ofRows
theorem box30328_18_gram370_left_eq : splitChild? row30328Orientation.signs box30328_18_gram370_run0 0 0 5 7 (-121801230807441) false = box30328_18_gram370_left := by decide +kernel

def box30328_18_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram370_run0 0 0 5 7 (-121801230807441) true).map Grid.toRows)
def box30328_18_gram370_right : Option (Grid 12) := box30328_18_gram370_rightRows.map Grid.ofRows
theorem box30328_18_gram370_right_eq : splitChild? row30328Orientation.signs box30328_18_gram370_run0 0 0 5 7 (-121801230807441) true = box30328_18_gram370_right := by decide +kernel

def box30328_18_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram370_left.bind (run row30328Orientation.signs 6 0x72a6a67272a6a67272a6a672))).map Grid.toRows)
def box30328_18_gram371_run0 : Option (Grid 12) := box30328_18_gram371_run0Rows.map Grid.ofRows
theorem box30328_18_gram371_run0_eq : (box30328_18_gram370_left.bind (run row30328Orientation.signs 6 0x72a6a67272a6a67272a6a672)) = box30328_18_gram371_run0 := by decide +kernel

theorem box30328_18_gram371_run : box30328_18_gram370_left.bind (run row30328Orientation.signs 6 0x72a6a67272a6a67272a6a672) = box30328_18_gram371_run0 :=
  box30328_18_gram371_run0_eq

def box30328_18_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram371_run0 0 0 0 5 (161302494906259) false).map Grid.toRows)
def box30328_18_gram371_left : Option (Grid 12) := box30328_18_gram371_leftRows.map Grid.ofRows
theorem box30328_18_gram371_left_eq : splitChild? row30328Orientation.signs box30328_18_gram371_run0 0 0 0 5 (161302494906259) false = box30328_18_gram371_left := by decide +kernel

def box30328_18_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram371_run0 0 0 0 5 (161302494906259) true).map Grid.toRows)
def box30328_18_gram371_right : Option (Grid 12) := box30328_18_gram371_rightRows.map Grid.ofRows
theorem box30328_18_gram371_right_eq : splitChild? row30328Orientation.signs box30328_18_gram371_run0 0 0 0 5 (161302494906259) true = box30328_18_gram371_right := by decide +kernel

theorem box30328_18_gram372_run : box30328_18_gram371_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram371_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram371_left

def box30328_18_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram371_left 0 0 0 7 (161302494906259) false).map Grid.toRows)
def box30328_18_gram372_left : Option (Grid 12) := box30328_18_gram372_leftRows.map Grid.ofRows
theorem box30328_18_gram372_left_eq : splitChild? row30328Orientation.signs box30328_18_gram371_left 0 0 0 7 (161302494906259) false = box30328_18_gram372_left := by decide +kernel

def box30328_18_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram371_left 0 0 0 7 (161302494906259) true).map Grid.toRows)
def box30328_18_gram372_right : Option (Grid 12) := box30328_18_gram372_rightRows.map Grid.ofRows
theorem box30328_18_gram372_right_eq : splitChild? row30328Orientation.signs box30328_18_gram371_left 0 0 0 7 (161302494906259) true = box30328_18_gram372_right := by decide +kernel

def box30328_18_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram372_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_18_gram373_run0 : Option (Grid 12) := box30328_18_gram373_run0Rows.map Grid.ofRows
theorem box30328_18_gram373_run0_eq : (box30328_18_gram372_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_18_gram373_run0 := by decide +kernel

theorem box30328_18_gram373_run : box30328_18_gram372_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_18_gram373_run0 :=
  box30328_18_gram373_run0_eq

def box30328_18_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram373_run0 0 0 5 7 (-164549377530908) false).map Grid.toRows)
def box30328_18_gram373_left : Option (Grid 12) := box30328_18_gram373_leftRows.map Grid.ofRows
theorem box30328_18_gram373_left_eq : splitChild? row30328Orientation.signs box30328_18_gram373_run0 0 0 5 7 (-164549377530908) false = box30328_18_gram373_left := by decide +kernel

def box30328_18_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram373_run0 0 0 5 7 (-164549377530908) true).map Grid.toRows)
def box30328_18_gram373_right : Option (Grid 12) := box30328_18_gram373_rightRows.map Grid.ofRows
theorem box30328_18_gram373_right_eq : splitChild? row30328Orientation.signs box30328_18_gram373_run0 0 0 5 7 (-164549377530908) true = box30328_18_gram373_right := by decide +kernel

def box30328_18_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram373_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_18_gram393_run0 : Option (Grid 12) := box30328_18_gram393_run0Rows.map Grid.ofRows
theorem box30328_18_gram393_run0_eq : (box30328_18_gram373_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_18_gram393_run0 := by decide +kernel

theorem box30328_18_gram393_run : box30328_18_gram373_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_18_gram393_run0 :=
  box30328_18_gram393_run0_eq

def box30328_18_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram393_run0 0 0 0 5 (138304980232201) false).map Grid.toRows)
def box30328_18_gram393_left : Option (Grid 12) := box30328_18_gram393_leftRows.map Grid.ofRows
theorem box30328_18_gram393_left_eq : splitChild? row30328Orientation.signs box30328_18_gram393_run0 0 0 0 5 (138304980232201) false = box30328_18_gram393_left := by decide +kernel

def box30328_18_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram393_run0 0 0 0 5 (138304980232201) true).map Grid.toRows)
def box30328_18_gram393_right : Option (Grid 12) := box30328_18_gram393_rightRows.map Grid.ofRows
theorem box30328_18_gram393_right_eq : splitChild? row30328Orientation.signs box30328_18_gram393_run0 0 0 0 5 (138304980232201) true = box30328_18_gram393_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
