module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_19_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (207297524254374, 207482242207841)))).map Grid.toRows)
def box30328_19_start : Option (Grid 12) := box30328_19_startRows.map Grid.ofRows
theorem box30328_19_start_eq : (some (angleStart row30328Pattern row30328Cuts (207297524254374, 207482242207841))) = box30328_19_start := by decide +kernel

def box30328_19_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_start.bind (run row30328Orientation.signs 4 0x729692a665a26320))).map Grid.toRows)
def box30328_19_gram0_run0 : Option (Grid 12) := box30328_19_gram0_run0Rows.map Grid.ofRows
theorem box30328_19_gram0_run0_eq : (box30328_19_start.bind (run row30328Orientation.signs 4 0x729692a665a26320)) = box30328_19_gram0_run0 := by decide +kernel

theorem box30328_19_gram0_run : box30328_19_start.bind (run row30328Orientation.signs 4 0x729692a665a26320) = box30328_19_gram0_run0 :=
  box30328_19_gram0_run0_eq

def box30328_19_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram0_run0 0 0 0 5 (115671781314304) false).map Grid.toRows)
def box30328_19_gram0_left : Option (Grid 12) := box30328_19_gram0_leftRows.map Grid.ofRows
theorem box30328_19_gram0_left_eq : splitChild? row30328Orientation.signs box30328_19_gram0_run0 0 0 0 5 (115671781314304) false = box30328_19_gram0_left := by decide +kernel

def box30328_19_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram0_run0 0 0 0 5 (115671781314304) true).map Grid.toRows)
def box30328_19_gram0_right : Option (Grid 12) := box30328_19_gram0_rightRows.map Grid.ofRows
theorem box30328_19_gram0_right_eq : splitChild? row30328Orientation.signs box30328_19_gram0_run0 0 0 0 5 (115671781314304) true = box30328_19_gram0_right := by decide +kernel

def box30328_19_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram0_left.bind (run row30328Orientation.signs 2 0xb051a051))).map Grid.toRows)
def box30328_19_gram1_run0 : Option (Grid 12) := box30328_19_gram1_run0Rows.map Grid.ofRows
theorem box30328_19_gram1_run0_eq : (box30328_19_gram0_left.bind (run row30328Orientation.signs 2 0xb051a051)) = box30328_19_gram1_run0 := by decide +kernel

theorem box30328_19_gram1_run : box30328_19_gram0_left.bind (run row30328Orientation.signs 2 0xb051a051) = box30328_19_gram1_run0 :=
  box30328_19_gram1_run0_eq

def box30328_19_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram1_run0 0 0 0 7 (115671781314304) false).map Grid.toRows)
def box30328_19_gram1_left : Option (Grid 12) := box30328_19_gram1_leftRows.map Grid.ofRows
theorem box30328_19_gram1_left_eq : splitChild? row30328Orientation.signs box30328_19_gram1_run0 0 0 0 7 (115671781314304) false = box30328_19_gram1_left := by decide +kernel

def box30328_19_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram1_run0 0 0 0 7 (115671781314304) true).map Grid.toRows)
def box30328_19_gram1_right : Option (Grid 12) := box30328_19_gram1_rightRows.map Grid.ofRows
theorem box30328_19_gram1_right_eq : splitChild? row30328Orientation.signs box30328_19_gram1_run0 0 0 0 7 (115671781314304) true = box30328_19_gram1_right := by decide +kernel

theorem box30328_19_gram2_run : box30328_19_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram1_left

def box30328_19_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram1_left 0 0 5 7 (-122458556190649) false).map Grid.toRows)
def box30328_19_gram2_left : Option (Grid 12) := box30328_19_gram2_leftRows.map Grid.ofRows
theorem box30328_19_gram2_left_eq : splitChild? row30328Orientation.signs box30328_19_gram1_left 0 0 5 7 (-122458556190649) false = box30328_19_gram2_left := by decide +kernel

def box30328_19_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram1_left 0 0 5 7 (-122458556190649) true).map Grid.toRows)
def box30328_19_gram2_right : Option (Grid 12) := box30328_19_gram2_rightRows.map Grid.ofRows
theorem box30328_19_gram2_right_eq : splitChild? row30328Orientation.signs box30328_19_gram1_left 0 0 5 7 (-122458556190649) true = box30328_19_gram2_right := by decide +kernel

theorem box30328_19_gram3_run : box30328_19_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram2_left

def box30328_19_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram2_left 0 0 0 5 (69766550867536) false).map Grid.toRows)
def box30328_19_gram3_left : Option (Grid 12) := box30328_19_gram3_leftRows.map Grid.ofRows
theorem box30328_19_gram3_left_eq : splitChild? row30328Orientation.signs box30328_19_gram2_left 0 0 0 5 (69766550867536) false = box30328_19_gram3_left := by decide +kernel

def box30328_19_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram2_left 0 0 0 5 (69766550867536) true).map Grid.toRows)
def box30328_19_gram3_right : Option (Grid 12) := box30328_19_gram3_rightRows.map Grid.ofRows
theorem box30328_19_gram3_right_eq : splitChild? row30328Orientation.signs box30328_19_gram2_left 0 0 0 5 (69766550867536) true = box30328_19_gram3_right := by decide +kernel

def box30328_19_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
def box30328_19_gram5_run0 : Option (Grid 12) := box30328_19_gram5_run0Rows.map Grid.ofRows
theorem box30328_19_gram5_run0_eq : (box30328_19_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_19_gram5_run0 := by decide +kernel

theorem box30328_19_gram5_run : box30328_19_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_19_gram5_run0 :=
  box30328_19_gram5_run0_eq

def box30328_19_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram5_run0 0 0 0 7 (69766550867536) false).map Grid.toRows)
def box30328_19_gram5_left : Option (Grid 12) := box30328_19_gram5_leftRows.map Grid.ofRows
theorem box30328_19_gram5_left_eq : splitChild? row30328Orientation.signs box30328_19_gram5_run0 0 0 0 7 (69766550867536) false = box30328_19_gram5_left := by decide +kernel

def box30328_19_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram5_run0 0 0 0 7 (69766550867536) true).map Grid.toRows)
def box30328_19_gram5_right : Option (Grid 12) := box30328_19_gram5_rightRows.map Grid.ofRows
theorem box30328_19_gram5_right_eq : splitChild? row30328Orientation.signs box30328_19_gram5_run0 0 0 0 7 (69766550867536) true = box30328_19_gram5_right := by decide +kernel

def box30328_19_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram5_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_19_gram9_run0 : Option (Grid 12) := box30328_19_gram9_run0Rows.map Grid.ofRows
theorem box30328_19_gram9_run0_eq : (box30328_19_gram5_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_19_gram9_run0 := by decide +kernel

theorem box30328_19_gram9_run : box30328_19_gram5_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_19_gram9_run0 :=
  box30328_19_gram9_run0_eq

def box30328_19_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram9_run0 0 0 5 7 (-164970399199245) false).map Grid.toRows)
def box30328_19_gram9_left : Option (Grid 12) := box30328_19_gram9_leftRows.map Grid.ofRows
theorem box30328_19_gram9_left_eq : splitChild? row30328Orientation.signs box30328_19_gram9_run0 0 0 5 7 (-164970399199245) false = box30328_19_gram9_left := by decide +kernel

def box30328_19_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram9_run0 0 0 5 7 (-164970399199245) true).map Grid.toRows)
def box30328_19_gram9_right : Option (Grid 12) := box30328_19_gram9_rightRows.map Grid.ofRows
theorem box30328_19_gram9_right_eq : splitChild? row30328Orientation.signs box30328_19_gram9_run0 0 0 5 7 (-164970399199245) true = box30328_19_gram9_right := by decide +kernel

def box30328_19_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram9_left.bind (run row30328Orientation.signs 3 0xa1b572a5ba75))).map Grid.toRows)
def box30328_19_gram10_run0 : Option (Grid 12) := box30328_19_gram10_run0Rows.map Grid.ofRows
theorem box30328_19_gram10_run0_eq : (box30328_19_gram9_left.bind (run row30328Orientation.signs 3 0xa1b572a5ba75)) = box30328_19_gram10_run0 := by decide +kernel

theorem box30328_19_gram10_run : box30328_19_gram9_left.bind (run row30328Orientation.signs 3 0xa1b572a5ba75) = box30328_19_gram10_run0 :=
  box30328_19_gram10_run0_eq

def box30328_19_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram10_run0 0 0 0 5 (92719166090920) false).map Grid.toRows)
def box30328_19_gram10_left : Option (Grid 12) := box30328_19_gram10_leftRows.map Grid.ofRows
theorem box30328_19_gram10_left_eq : splitChild? row30328Orientation.signs box30328_19_gram10_run0 0 0 0 5 (92719166090920) false = box30328_19_gram10_left := by decide +kernel

def box30328_19_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram10_run0 0 0 0 5 (92719166090920) true).map Grid.toRows)
def box30328_19_gram10_right : Option (Grid 12) := box30328_19_gram10_rightRows.map Grid.ofRows
theorem box30328_19_gram10_right_eq : splitChild? row30328Orientation.signs box30328_19_gram10_run0 0 0 0 5 (92719166090920) true = box30328_19_gram10_right := by decide +kernel

def box30328_19_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram1_right.bind (run row30328Orientation.signs 10 0x72a6a67272a6a67272a6a67272a6a073a6727230))).map Grid.toRows)
def box30328_19_gram67_run0 : Option (Grid 12) := box30328_19_gram67_run0Rows.map Grid.ofRows
theorem box30328_19_gram67_run0_eq : (box30328_19_gram1_right.bind (run row30328Orientation.signs 10 0x72a6a67272a6a67272a6a67272a6a073a6727230)) = box30328_19_gram67_run0 := by decide +kernel

theorem box30328_19_gram67_run : box30328_19_gram1_right.bind (run row30328Orientation.signs 10 0x72a6a67272a6a67272a6a67272a6a073a6727230) = box30328_19_gram67_run0 :=
  box30328_19_gram67_run0_eq

def box30328_19_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram67_run0 0 0 5 7 (-122458556190649) false).map Grid.toRows)
def box30328_19_gram67_left : Option (Grid 12) := box30328_19_gram67_leftRows.map Grid.ofRows
theorem box30328_19_gram67_left_eq : splitChild? row30328Orientation.signs box30328_19_gram67_run0 0 0 5 7 (-122458556190649) false = box30328_19_gram67_left := by decide +kernel

def box30328_19_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram67_run0 0 0 5 7 (-122458556190649) true).map Grid.toRows)
def box30328_19_gram67_right : Option (Grid 12) := box30328_19_gram67_rightRows.map Grid.ofRows
theorem box30328_19_gram67_right_eq : splitChild? row30328Orientation.signs box30328_19_gram67_run0 0 0 5 7 (-122458556190649) true = box30328_19_gram67_right := by decide +kernel

def box30328_19_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram67_left.bind (run row30328Orientation.signs 2 0x72a6a672))).map Grid.toRows)
def box30328_19_gram68_run0 : Option (Grid 12) := box30328_19_gram68_run0Rows.map Grid.ofRows
theorem box30328_19_gram68_run0_eq : (box30328_19_gram67_left.bind (run row30328Orientation.signs 2 0x72a6a672)) = box30328_19_gram68_run0 := by decide +kernel

theorem box30328_19_gram68_run : box30328_19_gram67_left.bind (run row30328Orientation.signs 2 0x72a6a672) = box30328_19_gram68_run0 :=
  box30328_19_gram68_run0_eq

def box30328_19_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram68_run0 0 0 0 7 (161577011761072) false).map Grid.toRows)
def box30328_19_gram68_left : Option (Grid 12) := box30328_19_gram68_leftRows.map Grid.ofRows
theorem box30328_19_gram68_left_eq : splitChild? row30328Orientation.signs box30328_19_gram68_run0 0 0 0 7 (161577011761072) false = box30328_19_gram68_left := by decide +kernel

def box30328_19_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram68_run0 0 0 0 7 (161577011761072) true).map Grid.toRows)
def box30328_19_gram68_right : Option (Grid 12) := box30328_19_gram68_rightRows.map Grid.ofRows
theorem box30328_19_gram68_right_eq : splitChild? row30328Orientation.signs box30328_19_gram68_run0 0 0 0 7 (161577011761072) true = box30328_19_gram68_right := by decide +kernel

def box30328_19_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram68_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_19_gram69_run0 : Option (Grid 12) := box30328_19_gram69_run0Rows.map Grid.ofRows
theorem box30328_19_gram69_run0_eq : (box30328_19_gram68_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_19_gram69_run0 := by decide +kernel

theorem box30328_19_gram69_run : box30328_19_gram68_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_19_gram69_run0 :=
  box30328_19_gram69_run0_eq

def box30328_19_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram69_run0 0 0 0 5 (69766550867536) false).map Grid.toRows)
def box30328_19_gram69_left : Option (Grid 12) := box30328_19_gram69_leftRows.map Grid.ofRows
theorem box30328_19_gram69_left_eq : splitChild? row30328Orientation.signs box30328_19_gram69_run0 0 0 0 5 (69766550867536) false = box30328_19_gram69_left := by decide +kernel

def box30328_19_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram69_run0 0 0 0 5 (69766550867536) true).map Grid.toRows)
def box30328_19_gram69_right : Option (Grid 12) := box30328_19_gram69_rightRows.map Grid.ofRows
theorem box30328_19_gram69_right_eq : splitChild? row30328Orientation.signs box30328_19_gram69_run0 0 0 0 5 (69766550867536) true = box30328_19_gram69_right := by decide +kernel

theorem box30328_19_gram71_run : box30328_19_gram69_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram69_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram69_right

def box30328_19_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram69_right 0 0 5 7 (-164970399199245) false).map Grid.toRows)
def box30328_19_gram71_left : Option (Grid 12) := box30328_19_gram71_leftRows.map Grid.ofRows
theorem box30328_19_gram71_left_eq : splitChild? row30328Orientation.signs box30328_19_gram69_right 0 0 5 7 (-164970399199245) false = box30328_19_gram71_left := by decide +kernel

def box30328_19_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram69_right 0 0 5 7 (-164970399199245) true).map Grid.toRows)
def box30328_19_gram71_right : Option (Grid 12) := box30328_19_gram71_rightRows.map Grid.ofRows
theorem box30328_19_gram71_right_eq : splitChild? row30328Orientation.signs box30328_19_gram69_right 0 0 5 7 (-164970399199245) true = box30328_19_gram71_right := by decide +kernel

theorem box30328_19_gram122_run : box30328_19_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram0_right

def box30328_19_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram0_right 0 0 0 7 (115671781314304) false).map Grid.toRows)
def box30328_19_gram122_left : Option (Grid 12) := box30328_19_gram122_leftRows.map Grid.ofRows
theorem box30328_19_gram122_left_eq : splitChild? row30328Orientation.signs box30328_19_gram0_right 0 0 0 7 (115671781314304) false = box30328_19_gram122_left := by decide +kernel

def box30328_19_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram0_right 0 0 0 7 (115671781314304) true).map Grid.toRows)
def box30328_19_gram122_right : Option (Grid 12) := box30328_19_gram122_rightRows.map Grid.ofRows
theorem box30328_19_gram122_right_eq : splitChild? row30328Orientation.signs box30328_19_gram0_right 0 0 0 7 (115671781314304) true = box30328_19_gram122_right := by decide +kernel

theorem box30328_19_gram123_run : box30328_19_gram122_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram122_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram122_left

def box30328_19_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram122_left 0 0 5 7 (-122458556190649) false).map Grid.toRows)
def box30328_19_gram123_left : Option (Grid 12) := box30328_19_gram123_leftRows.map Grid.ofRows
theorem box30328_19_gram123_left_eq : splitChild? row30328Orientation.signs box30328_19_gram122_left 0 0 5 7 (-122458556190649) false = box30328_19_gram123_left := by decide +kernel

def box30328_19_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram122_left 0 0 5 7 (-122458556190649) true).map Grid.toRows)
def box30328_19_gram123_right : Option (Grid 12) := box30328_19_gram123_rightRows.map Grid.ofRows
theorem box30328_19_gram123_right_eq : splitChild? row30328Orientation.signs box30328_19_gram122_left 0 0 5 7 (-122458556190649) true = box30328_19_gram123_right := by decide +kernel

theorem box30328_19_gram124_run : box30328_19_gram123_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram123_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram123_left

def box30328_19_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram123_left 0 0 0 5 (161577011761072) false).map Grid.toRows)
def box30328_19_gram124_left : Option (Grid 12) := box30328_19_gram124_leftRows.map Grid.ofRows
theorem box30328_19_gram124_left_eq : splitChild? row30328Orientation.signs box30328_19_gram123_left 0 0 0 5 (161577011761072) false = box30328_19_gram124_left := by decide +kernel

def box30328_19_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram123_left 0 0 0 5 (161577011761072) true).map Grid.toRows)
def box30328_19_gram124_right : Option (Grid 12) := box30328_19_gram124_rightRows.map Grid.ofRows
theorem box30328_19_gram124_right_eq : splitChild? row30328Orientation.signs box30328_19_gram123_left 0 0 0 5 (161577011761072) true = box30328_19_gram124_right := by decide +kernel

theorem box30328_19_gram125_run : box30328_19_gram124_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram124_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram124_left

def box30328_19_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram124_left 0 0 0 7 (69766550867536) false).map Grid.toRows)
def box30328_19_gram125_left : Option (Grid 12) := box30328_19_gram125_leftRows.map Grid.ofRows
theorem box30328_19_gram125_left_eq : splitChild? row30328Orientation.signs box30328_19_gram124_left 0 0 0 7 (69766550867536) false = box30328_19_gram125_left := by decide +kernel

def box30328_19_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram124_left 0 0 0 7 (69766550867536) true).map Grid.toRows)
def box30328_19_gram125_right : Option (Grid 12) := box30328_19_gram125_rightRows.map Grid.ofRows
theorem box30328_19_gram125_right_eq : splitChild? row30328Orientation.signs box30328_19_gram124_left 0 0 0 7 (69766550867536) true = box30328_19_gram125_right := by decide +kernel

theorem box30328_19_gram141_run : box30328_19_gram125_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram125_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram125_right

def box30328_19_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram125_right 0 0 5 7 (-164970399199245) false).map Grid.toRows)
def box30328_19_gram141_left : Option (Grid 12) := box30328_19_gram141_leftRows.map Grid.ofRows
theorem box30328_19_gram141_left_eq : splitChild? row30328Orientation.signs box30328_19_gram125_right 0 0 5 7 (-164970399199245) false = box30328_19_gram141_left := by decide +kernel

def box30328_19_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram125_right 0 0 5 7 (-164970399199245) true).map Grid.toRows)
def box30328_19_gram141_right : Option (Grid 12) := box30328_19_gram141_rightRows.map Grid.ofRows
theorem box30328_19_gram141_right_eq : splitChild? row30328Orientation.signs box30328_19_gram125_right 0 0 5 7 (-164970399199245) true = box30328_19_gram141_right := by decide +kernel

def box30328_19_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram141_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_19_gram142_run0 : Option (Grid 12) := box30328_19_gram142_run0Rows.map Grid.ofRows
theorem box30328_19_gram142_run0_eq : (box30328_19_gram141_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_19_gram142_run0 := by decide +kernel

theorem box30328_19_gram142_run : box30328_19_gram141_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_19_gram142_run0 :=
  box30328_19_gram142_run0_eq

def box30328_19_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram142_run0 0 0 0 5 (138624396537688) false).map Grid.toRows)
def box30328_19_gram142_left : Option (Grid 12) := box30328_19_gram142_leftRows.map Grid.ofRows
theorem box30328_19_gram142_left_eq : splitChild? row30328Orientation.signs box30328_19_gram142_run0 0 0 0 5 (138624396537688) false = box30328_19_gram142_left := by decide +kernel

def box30328_19_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram142_run0 0 0 0 5 (138624396537688) true).map Grid.toRows)
def box30328_19_gram142_right : Option (Grid 12) := box30328_19_gram142_rightRows.map Grid.ofRows
theorem box30328_19_gram142_right_eq : splitChild? row30328Orientation.signs box30328_19_gram142_run0 0 0 0 5 (138624396537688) true = box30328_19_gram142_right := by decide +kernel

def box30328_19_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram142_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
def box30328_19_gram143_run0 : Option (Grid 12) := box30328_19_gram143_run0Rows.map Grid.ofRows
theorem box30328_19_gram143_run0_eq : (box30328_19_gram142_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_19_gram143_run0 := by decide +kernel

theorem box30328_19_gram143_run : box30328_19_gram142_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_19_gram143_run0 :=
  box30328_19_gram143_run0_eq

def box30328_19_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram143_run0 0 0 0 7 (92719166090920) false).map Grid.toRows)
def box30328_19_gram143_left : Option (Grid 12) := box30328_19_gram143_leftRows.map Grid.ofRows
theorem box30328_19_gram143_left_eq : splitChild? row30328Orientation.signs box30328_19_gram143_run0 0 0 0 7 (92719166090920) false = box30328_19_gram143_left := by decide +kernel

def box30328_19_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram143_run0 0 0 0 7 (92719166090920) true).map Grid.toRows)
def box30328_19_gram143_right : Option (Grid 12) := box30328_19_gram143_rightRows.map Grid.ofRows
theorem box30328_19_gram143_right_eq : splitChild? row30328Orientation.signs box30328_19_gram143_run0 0 0 0 7 (92719166090920) true = box30328_19_gram143_right := by decide +kernel

theorem box30328_19_gram234_run : box30328_19_gram124_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram124_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram124_right

def box30328_19_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram124_right 0 0 0 7 (69766550867536) false).map Grid.toRows)
def box30328_19_gram234_left : Option (Grid 12) := box30328_19_gram234_leftRows.map Grid.ofRows
theorem box30328_19_gram234_left_eq : splitChild? row30328Orientation.signs box30328_19_gram124_right 0 0 0 7 (69766550867536) false = box30328_19_gram234_left := by decide +kernel

def box30328_19_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram124_right 0 0 0 7 (69766550867536) true).map Grid.toRows)
def box30328_19_gram234_right : Option (Grid 12) := box30328_19_gram234_rightRows.map Grid.ofRows
theorem box30328_19_gram234_right_eq : splitChild? row30328Orientation.signs box30328_19_gram124_right 0 0 0 7 (69766550867536) true = box30328_19_gram234_right := by decide +kernel

theorem box30328_19_gram235_run : box30328_19_gram234_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram234_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram234_left

def box30328_19_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram234_left 0 0 5 7 (-164970399199245) false).map Grid.toRows)
def box30328_19_gram235_left : Option (Grid 12) := box30328_19_gram235_leftRows.map Grid.ofRows
theorem box30328_19_gram235_left_eq : splitChild? row30328Orientation.signs box30328_19_gram234_left 0 0 5 7 (-164970399199245) false = box30328_19_gram235_left := by decide +kernel

def box30328_19_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram234_left 0 0 5 7 (-164970399199245) true).map Grid.toRows)
def box30328_19_gram235_right : Option (Grid 12) := box30328_19_gram235_rightRows.map Grid.ofRows
theorem box30328_19_gram235_right_eq : splitChild? row30328Orientation.signs box30328_19_gram234_left 0 0 5 7 (-164970399199245) true = box30328_19_gram235_right := by decide +kernel

def box30328_19_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram235_left.bind (run row30328Orientation.signs 5 0xa051a1b571b5b2a5ba75))).map Grid.toRows)
def box30328_19_gram236_run0 : Option (Grid 12) := box30328_19_gram236_run0Rows.map Grid.ofRows
theorem box30328_19_gram236_run0_eq : (box30328_19_gram235_left.bind (run row30328Orientation.signs 5 0xa051a1b571b5b2a5ba75)) = box30328_19_gram236_run0 := by decide +kernel

theorem box30328_19_gram236_run : box30328_19_gram235_left.bind (run row30328Orientation.signs 5 0xa051a1b571b5b2a5ba75) = box30328_19_gram236_run0 :=
  box30328_19_gram236_run0_eq

def box30328_19_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram236_run0 0 0 0 5 (184529626984456) false).map Grid.toRows)
def box30328_19_gram236_left : Option (Grid 12) := box30328_19_gram236_leftRows.map Grid.ofRows
theorem box30328_19_gram236_left_eq : splitChild? row30328Orientation.signs box30328_19_gram236_run0 0 0 0 5 (184529626984456) false = box30328_19_gram236_left := by decide +kernel

def box30328_19_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram236_run0 0 0 0 5 (184529626984456) true).map Grid.toRows)
def box30328_19_gram236_right : Option (Grid 12) := box30328_19_gram236_rightRows.map Grid.ofRows
theorem box30328_19_gram236_right_eq : splitChild? row30328Orientation.signs box30328_19_gram236_run0 0 0 0 5 (184529626984456) true = box30328_19_gram236_right := by decide +kernel

theorem box30328_19_gram261_run : box30328_19_gram235_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram235_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram235_right

def box30328_19_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram235_right 0 0 0 5 (184529626984456) false).map Grid.toRows)
def box30328_19_gram261_left : Option (Grid 12) := box30328_19_gram261_leftRows.map Grid.ofRows
theorem box30328_19_gram261_left_eq : splitChild? row30328Orientation.signs box30328_19_gram235_right 0 0 0 5 (184529626984456) false = box30328_19_gram261_left := by decide +kernel

def box30328_19_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram235_right 0 0 0 5 (184529626984456) true).map Grid.toRows)
def box30328_19_gram261_right : Option (Grid 12) := box30328_19_gram261_rightRows.map Grid.ofRows
theorem box30328_19_gram261_right_eq : splitChild? row30328Orientation.signs box30328_19_gram235_right 0 0 0 5 (184529626984456) true = box30328_19_gram261_right := by decide +kernel

def box30328_19_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram234_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_19_gram282_run0 : Option (Grid 12) := box30328_19_gram282_run0Rows.map Grid.ofRows
theorem box30328_19_gram282_run0_eq : (box30328_19_gram234_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_19_gram282_run0 := by decide +kernel

theorem box30328_19_gram282_run : box30328_19_gram234_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_19_gram282_run0 :=
  box30328_19_gram282_run0_eq

def box30328_19_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram282_run0 0 0 5 7 (-164970399199245) false).map Grid.toRows)
def box30328_19_gram282_left : Option (Grid 12) := box30328_19_gram282_leftRows.map Grid.ofRows
theorem box30328_19_gram282_left_eq : splitChild? row30328Orientation.signs box30328_19_gram282_run0 0 0 5 7 (-164970399199245) false = box30328_19_gram282_left := by decide +kernel

def box30328_19_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram282_run0 0 0 5 7 (-164970399199245) true).map Grid.toRows)
def box30328_19_gram282_right : Option (Grid 12) := box30328_19_gram282_rightRows.map Grid.ofRows
theorem box30328_19_gram282_right_eq : splitChild? row30328Orientation.signs box30328_19_gram282_run0 0 0 5 7 (-164970399199245) true = box30328_19_gram282_right := by decide +kernel

theorem box30328_19_gram296_run : box30328_19_gram282_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram282_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram282_right

def box30328_19_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram282_right 0 0 0 5 (184529626984456) false).map Grid.toRows)
def box30328_19_gram296_left : Option (Grid 12) := box30328_19_gram296_leftRows.map Grid.ofRows
theorem box30328_19_gram296_left_eq : splitChild? row30328Orientation.signs box30328_19_gram282_right 0 0 0 5 (184529626984456) false = box30328_19_gram296_left := by decide +kernel

def box30328_19_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram282_right 0 0 0 5 (184529626984456) true).map Grid.toRows)
def box30328_19_gram296_right : Option (Grid 12) := box30328_19_gram296_rightRows.map Grid.ofRows
theorem box30328_19_gram296_right_eq : splitChild? row30328Orientation.signs box30328_19_gram282_right 0 0 0 5 (184529626984456) true = box30328_19_gram296_right := by decide +kernel

theorem box30328_19_gram297_run : box30328_19_gram296_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram296_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram296_left

def box30328_19_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram296_left 0 0 0 7 (92719166090920) false).map Grid.toRows)
def box30328_19_gram297_left : Option (Grid 12) := box30328_19_gram297_leftRows.map Grid.ofRows
theorem box30328_19_gram297_left_eq : splitChild? row30328Orientation.signs box30328_19_gram296_left 0 0 0 7 (92719166090920) false = box30328_19_gram297_left := by decide +kernel

def box30328_19_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram296_left 0 0 0 7 (92719166090920) true).map Grid.toRows)
def box30328_19_gram297_right : Option (Grid 12) := box30328_19_gram297_rightRows.map Grid.ofRows
theorem box30328_19_gram297_right_eq : splitChild? row30328Orientation.signs box30328_19_gram296_left 0 0 0 7 (92719166090920) true = box30328_19_gram297_right := by decide +kernel

theorem box30328_19_gram326_run : box30328_19_gram296_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram296_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram296_right

def box30328_19_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram296_right 0 0 0 7 (92719166090920) false).map Grid.toRows)
def box30328_19_gram326_left : Option (Grid 12) := box30328_19_gram326_leftRows.map Grid.ofRows
theorem box30328_19_gram326_left_eq : splitChild? row30328Orientation.signs box30328_19_gram296_right 0 0 0 7 (92719166090920) false = box30328_19_gram326_left := by decide +kernel

def box30328_19_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram296_right 0 0 0 7 (92719166090920) true).map Grid.toRows)
def box30328_19_gram326_right : Option (Grid 12) := box30328_19_gram326_rightRows.map Grid.ofRows
theorem box30328_19_gram326_right_eq : splitChild? row30328Orientation.signs box30328_19_gram296_right 0 0 0 7 (92719166090920) true = box30328_19_gram326_right := by decide +kernel

theorem box30328_19_gram327_run : box30328_19_gram326_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram326_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram326_left

def box30328_19_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram326_left 0 0 5 7 (-143714477694947) false).map Grid.toRows)
def box30328_19_gram327_left : Option (Grid 12) := box30328_19_gram327_leftRows.map Grid.ofRows
theorem box30328_19_gram327_left_eq : splitChild? row30328Orientation.signs box30328_19_gram326_left 0 0 5 7 (-143714477694947) false = box30328_19_gram327_left := by decide +kernel

def box30328_19_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram326_left 0 0 5 7 (-143714477694947) true).map Grid.toRows)
def box30328_19_gram327_right : Option (Grid 12) := box30328_19_gram327_rightRows.map Grid.ofRows
theorem box30328_19_gram327_right_eq : splitChild? row30328Orientation.signs box30328_19_gram326_left 0 0 5 7 (-143714477694947) true = box30328_19_gram327_right := by decide +kernel

def box30328_19_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram122_right.bind (run row30328Orientation.signs 16 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a073a6727230))).map Grid.toRows)
def box30328_19_gram386_run0 : Option (Grid 12) := box30328_19_gram386_run0Rows.map Grid.ofRows
theorem box30328_19_gram386_run0_eq : (box30328_19_gram122_right.bind (run row30328Orientation.signs 16 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a073a6727230)) = box30328_19_gram386_run0 := by decide +kernel

theorem box30328_19_gram386_run : box30328_19_gram122_right.bind (run row30328Orientation.signs 16 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a67272a6a073a6727230) = box30328_19_gram386_run0 :=
  box30328_19_gram386_run0_eq

def box30328_19_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram386_run0 0 0 5 7 (-122458556190649) false).map Grid.toRows)
def box30328_19_gram386_left : Option (Grid 12) := box30328_19_gram386_leftRows.map Grid.ofRows
theorem box30328_19_gram386_left_eq : splitChild? row30328Orientation.signs box30328_19_gram386_run0 0 0 5 7 (-122458556190649) false = box30328_19_gram386_left := by decide +kernel

def box30328_19_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram386_run0 0 0 5 7 (-122458556190649) true).map Grid.toRows)
def box30328_19_gram386_right : Option (Grid 12) := box30328_19_gram386_rightRows.map Grid.ofRows
theorem box30328_19_gram386_right_eq : splitChild? row30328Orientation.signs box30328_19_gram386_run0 0 0 5 7 (-122458556190649) true = box30328_19_gram386_right := by decide +kernel

theorem box30328_19_gram387_run : box30328_19_gram386_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram386_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram386_left

def box30328_19_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram386_left 0 0 0 5 (161577011761072) false).map Grid.toRows)
def box30328_19_gram387_left : Option (Grid 12) := box30328_19_gram387_leftRows.map Grid.ofRows
theorem box30328_19_gram387_left_eq : splitChild? row30328Orientation.signs box30328_19_gram386_left 0 0 0 5 (161577011761072) false = box30328_19_gram387_left := by decide +kernel

def box30328_19_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram386_left 0 0 0 5 (161577011761072) true).map Grid.toRows)
def box30328_19_gram387_right : Option (Grid 12) := box30328_19_gram387_rightRows.map Grid.ofRows
theorem box30328_19_gram387_right_eq : splitChild? row30328Orientation.signs box30328_19_gram386_left 0 0 0 5 (161577011761072) true = box30328_19_gram387_right := by decide +kernel

theorem box30328_19_gram388_run : box30328_19_gram387_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram387_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram387_left

def box30328_19_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram387_left 0 0 0 7 (161577011761072) false).map Grid.toRows)
def box30328_19_gram388_left : Option (Grid 12) := box30328_19_gram388_leftRows.map Grid.ofRows
theorem box30328_19_gram388_left_eq : splitChild? row30328Orientation.signs box30328_19_gram387_left 0 0 0 7 (161577011761072) false = box30328_19_gram388_left := by decide +kernel

def box30328_19_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram387_left 0 0 0 7 (161577011761072) true).map Grid.toRows)
def box30328_19_gram388_right : Option (Grid 12) := box30328_19_gram388_rightRows.map Grid.ofRows
theorem box30328_19_gram388_right_eq : splitChild? row30328Orientation.signs box30328_19_gram387_left 0 0 0 7 (161577011761072) true = box30328_19_gram388_right := by decide +kernel

def box30328_19_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram388_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_19_gram389_run0 : Option (Grid 12) := box30328_19_gram389_run0Rows.map Grid.ofRows
theorem box30328_19_gram389_run0_eq : (box30328_19_gram388_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_19_gram389_run0 := by decide +kernel

theorem box30328_19_gram389_run : box30328_19_gram388_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_19_gram389_run0 :=
  box30328_19_gram389_run0_eq

def box30328_19_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram389_run0 0 0 5 7 (-164970399199245) false).map Grid.toRows)
def box30328_19_gram389_left : Option (Grid 12) := box30328_19_gram389_leftRows.map Grid.ofRows
theorem box30328_19_gram389_left_eq : splitChild? row30328Orientation.signs box30328_19_gram389_run0 0 0 5 7 (-164970399199245) false = box30328_19_gram389_left := by decide +kernel

def box30328_19_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram389_run0 0 0 5 7 (-164970399199245) true).map Grid.toRows)
def box30328_19_gram389_right : Option (Grid 12) := box30328_19_gram389_rightRows.map Grid.ofRows
theorem box30328_19_gram389_right_eq : splitChild? row30328Orientation.signs box30328_19_gram389_run0 0 0 5 7 (-164970399199245) true = box30328_19_gram389_right := by decide +kernel

def box30328_19_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram389_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_19_gram409_run0 : Option (Grid 12) := box30328_19_gram409_run0Rows.map Grid.ofRows
theorem box30328_19_gram409_run0_eq : (box30328_19_gram389_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_19_gram409_run0 := by decide +kernel

theorem box30328_19_gram409_run : box30328_19_gram389_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_19_gram409_run0 :=
  box30328_19_gram409_run0_eq

def box30328_19_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram409_run0 0 0 0 5 (138624396537688) false).map Grid.toRows)
def box30328_19_gram409_left : Option (Grid 12) := box30328_19_gram409_leftRows.map Grid.ofRows
theorem box30328_19_gram409_left_eq : splitChild? row30328Orientation.signs box30328_19_gram409_run0 0 0 0 5 (138624396537688) false = box30328_19_gram409_left := by decide +kernel

def box30328_19_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram409_run0 0 0 0 5 (138624396537688) true).map Grid.toRows)
def box30328_19_gram409_right : Option (Grid 12) := box30328_19_gram409_rightRows.map Grid.ofRows
theorem box30328_19_gram409_right_eq : splitChild? row30328Orientation.signs box30328_19_gram409_run0 0 0 0 5 (138624396537688) true = box30328_19_gram409_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
