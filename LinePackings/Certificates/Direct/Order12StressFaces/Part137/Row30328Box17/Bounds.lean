module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_17_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (206928088347442, 207112806300908)))).map Grid.toRows)
def box30328_17_start : Option (Grid 12) := box30328_17_startRows.map Grid.ofRows
theorem box30328_17_start_eq : (some (angleStart row30328Pattern row30328Cuts (206928088347442, 207112806300908))) = box30328_17_start := by decide +kernel

def box30328_17_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_start.bind (run row30328Orientation.signs 4 0x729692a665a26320))).map Grid.toRows)
def box30328_17_gram0_run0 : Option (Grid 12) := box30328_17_gram0_run0Rows.map Grid.ofRows
theorem box30328_17_gram0_run0_eq : (box30328_17_start.bind (run row30328Orientation.signs 4 0x729692a665a26320)) = box30328_17_gram0_run0 := by decide +kernel

theorem box30328_17_gram0_run : box30328_17_start.bind (run row30328Orientation.signs 4 0x729692a665a26320) = box30328_17_gram0_run0 :=
  box30328_17_gram0_run0_eq

def box30328_17_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram0_run0 0 0 0 5 (114943392244299) false).map Grid.toRows)
def box30328_17_gram0_left : Option (Grid 12) := box30328_17_gram0_leftRows.map Grid.ofRows
theorem box30328_17_gram0_left_eq : splitChild? row30328Orientation.signs box30328_17_gram0_run0 0 0 0 5 (114943392244299) false = box30328_17_gram0_left := by decide +kernel

def box30328_17_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram0_run0 0 0 0 5 (114943392244299) true).map Grid.toRows)
def box30328_17_gram0_right : Option (Grid 12) := box30328_17_gram0_rightRows.map Grid.ofRows
theorem box30328_17_gram0_right_eq : splitChild? row30328Orientation.signs box30328_17_gram0_run0 0 0 0 5 (114943392244299) true = box30328_17_gram0_right := by decide +kernel

def box30328_17_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram0_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
def box30328_17_gram1_run0 : Option (Grid 12) := box30328_17_gram1_run0Rows.map Grid.ofRows
theorem box30328_17_gram1_run0_eq : (box30328_17_gram0_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_17_gram1_run0 := by decide +kernel

theorem box30328_17_gram1_run : box30328_17_gram0_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_17_gram1_run0 :=
  box30328_17_gram1_run0_eq

def box30328_17_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram1_run0 0 0 0 7 (114943392244299) false).map Grid.toRows)
def box30328_17_gram1_left : Option (Grid 12) := box30328_17_gram1_leftRows.map Grid.ofRows
theorem box30328_17_gram1_left_eq : splitChild? row30328Orientation.signs box30328_17_gram1_run0 0 0 0 7 (114943392244299) false = box30328_17_gram1_left := by decide +kernel

def box30328_17_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram1_run0 0 0 0 7 (114943392244299) true).map Grid.toRows)
def box30328_17_gram1_right : Option (Grid 12) := box30328_17_gram1_rightRows.map Grid.ofRows
theorem box30328_17_gram1_right_eq : splitChild? row30328Orientation.signs box30328_17_gram1_run0 0 0 0 7 (114943392244299) true = box30328_17_gram1_right := by decide +kernel

theorem box30328_17_gram2_run : box30328_17_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram1_left

def box30328_17_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram1_left 0 0 5 7 (-121151243339297) false).map Grid.toRows)
def box30328_17_gram2_left : Option (Grid 12) := box30328_17_gram2_leftRows.map Grid.ofRows
theorem box30328_17_gram2_left_eq : splitChild? row30328Orientation.signs box30328_17_gram1_left 0 0 5 7 (-121151243339297) false = box30328_17_gram2_left := by decide +kernel

def box30328_17_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram1_left 0 0 5 7 (-121151243339297) true).map Grid.toRows)
def box30328_17_gram2_right : Option (Grid 12) := box30328_17_gram2_rightRows.map Grid.ofRows
theorem box30328_17_gram2_right_eq : splitChild? row30328Orientation.signs box30328_17_gram1_left 0 0 5 7 (-121151243339297) true = box30328_17_gram2_right := by decide +kernel

theorem box30328_17_gram3_run : box30328_17_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram2_left

def box30328_17_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram2_left 0 0 0 5 (68858685215994) false).map Grid.toRows)
def box30328_17_gram3_left : Option (Grid 12) := box30328_17_gram3_leftRows.map Grid.ofRows
theorem box30328_17_gram3_left_eq : splitChild? row30328Orientation.signs box30328_17_gram2_left 0 0 0 5 (68858685215994) false = box30328_17_gram3_left := by decide +kernel

def box30328_17_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram2_left 0 0 0 5 (68858685215994) true).map Grid.toRows)
def box30328_17_gram3_right : Option (Grid 12) := box30328_17_gram3_rightRows.map Grid.ofRows
theorem box30328_17_gram3_right_eq : splitChild? row30328Orientation.signs box30328_17_gram2_left 0 0 0 5 (68858685215994) true = box30328_17_gram3_right := by decide +kernel

def box30328_17_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
def box30328_17_gram5_run0 : Option (Grid 12) := box30328_17_gram5_run0Rows.map Grid.ofRows
theorem box30328_17_gram5_run0_eq : (box30328_17_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_17_gram5_run0 := by decide +kernel

theorem box30328_17_gram5_run : box30328_17_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_17_gram5_run0 :=
  box30328_17_gram5_run0_eq

def box30328_17_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram5_run0 0 0 0 7 (68858685215994) false).map Grid.toRows)
def box30328_17_gram5_left : Option (Grid 12) := box30328_17_gram5_leftRows.map Grid.ofRows
theorem box30328_17_gram5_left_eq : splitChild? row30328Orientation.signs box30328_17_gram5_run0 0 0 0 7 (68858685215994) false = box30328_17_gram5_left := by decide +kernel

def box30328_17_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram5_run0 0 0 0 7 (68858685215994) true).map Grid.toRows)
def box30328_17_gram5_right : Option (Grid 12) := box30328_17_gram5_rightRows.map Grid.ofRows
theorem box30328_17_gram5_right_eq : splitChild? row30328Orientation.signs box30328_17_gram5_run0 0 0 0 7 (68858685215994) true = box30328_17_gram5_right := by decide +kernel

theorem box30328_17_gram9_run : box30328_17_gram5_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram5_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram5_right

def box30328_17_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram5_right 0 0 5 7 (-164132024820103) false).map Grid.toRows)
def box30328_17_gram9_left : Option (Grid 12) := box30328_17_gram9_leftRows.map Grid.ofRows
theorem box30328_17_gram9_left_eq : splitChild? row30328Orientation.signs box30328_17_gram5_right 0 0 5 7 (-164132024820103) false = box30328_17_gram9_left := by decide +kernel

def box30328_17_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram5_right 0 0 5 7 (-164132024820103) true).map Grid.toRows)
def box30328_17_gram9_right : Option (Grid 12) := box30328_17_gram9_rightRows.map Grid.ofRows
theorem box30328_17_gram9_right_eq : splitChild? row30328Orientation.signs box30328_17_gram5_right 0 0 5 7 (-164132024820103) true = box30328_17_gram9_right := by decide +kernel

def box30328_17_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram1_right.bind (run row30328Orientation.signs 6 0x72a6a67272a6a073a6727230))).map Grid.toRows)
def box30328_17_gram55_run0 : Option (Grid 12) := box30328_17_gram55_run0Rows.map Grid.ofRows
theorem box30328_17_gram55_run0_eq : (box30328_17_gram1_right.bind (run row30328Orientation.signs 6 0x72a6a67272a6a073a6727230)) = box30328_17_gram55_run0 := by decide +kernel

theorem box30328_17_gram55_run : box30328_17_gram1_right.bind (run row30328Orientation.signs 6 0x72a6a67272a6a073a6727230) = box30328_17_gram55_run0 :=
  box30328_17_gram55_run0_eq

def box30328_17_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram55_run0 0 0 5 7 (-121151243339297) false).map Grid.toRows)
def box30328_17_gram55_left : Option (Grid 12) := box30328_17_gram55_leftRows.map Grid.ofRows
theorem box30328_17_gram55_left_eq : splitChild? row30328Orientation.signs box30328_17_gram55_run0 0 0 5 7 (-121151243339297) false = box30328_17_gram55_left := by decide +kernel

def box30328_17_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram55_run0 0 0 5 7 (-121151243339297) true).map Grid.toRows)
def box30328_17_gram55_right : Option (Grid 12) := box30328_17_gram55_rightRows.map Grid.ofRows
theorem box30328_17_gram55_right_eq : splitChild? row30328Orientation.signs box30328_17_gram55_run0 0 0 5 7 (-121151243339297) true = box30328_17_gram55_right := by decide +kernel

def box30328_17_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram55_left.bind (run row30328Orientation.signs 8 0x72a6a67272a6a67272a6a67272a6a672))).map Grid.toRows)
def box30328_17_gram56_run0 : Option (Grid 12) := box30328_17_gram56_run0Rows.map Grid.ofRows
theorem box30328_17_gram56_run0_eq : (box30328_17_gram55_left.bind (run row30328Orientation.signs 8 0x72a6a67272a6a67272a6a67272a6a672)) = box30328_17_gram56_run0 := by decide +kernel

theorem box30328_17_gram56_run : box30328_17_gram55_left.bind (run row30328Orientation.signs 8 0x72a6a67272a6a67272a6a67272a6a672) = box30328_17_gram56_run0 :=
  box30328_17_gram56_run0_eq

def box30328_17_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram56_run0 0 0 0 5 (68858685215994) false).map Grid.toRows)
def box30328_17_gram56_left : Option (Grid 12) := box30328_17_gram56_leftRows.map Grid.ofRows
theorem box30328_17_gram56_left_eq : splitChild? row30328Orientation.signs box30328_17_gram56_run0 0 0 0 5 (68858685215994) false = box30328_17_gram56_left := by decide +kernel

def box30328_17_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram56_run0 0 0 0 5 (68858685215994) true).map Grid.toRows)
def box30328_17_gram56_right : Option (Grid 12) := box30328_17_gram56_rightRows.map Grid.ofRows
theorem box30328_17_gram56_right_eq : splitChild? row30328Orientation.signs box30328_17_gram56_run0 0 0 0 5 (68858685215994) true = box30328_17_gram56_right := by decide +kernel

theorem box30328_17_gram58_run : box30328_17_gram56_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram56_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram56_right

def box30328_17_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram56_right 0 0 0 7 (161028099272603) false).map Grid.toRows)
def box30328_17_gram58_left : Option (Grid 12) := box30328_17_gram58_leftRows.map Grid.ofRows
theorem box30328_17_gram58_left_eq : splitChild? row30328Orientation.signs box30328_17_gram56_right 0 0 0 7 (161028099272603) false = box30328_17_gram58_left := by decide +kernel

def box30328_17_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram56_right 0 0 0 7 (161028099272603) true).map Grid.toRows)
def box30328_17_gram58_right : Option (Grid 12) := box30328_17_gram58_rightRows.map Grid.ofRows
theorem box30328_17_gram58_right_eq : splitChild? row30328Orientation.signs box30328_17_gram56_right 0 0 0 7 (161028099272603) true = box30328_17_gram58_right := by decide +kernel

def box30328_17_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram58_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_17_gram59_run0 : Option (Grid 12) := box30328_17_gram59_run0Rows.map Grid.ofRows
theorem box30328_17_gram59_run0_eq : (box30328_17_gram58_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_17_gram59_run0 := by decide +kernel

theorem box30328_17_gram59_run : box30328_17_gram58_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_17_gram59_run0 :=
  box30328_17_gram59_run0_eq

def box30328_17_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram59_run0 0 0 5 7 (-164132024820103) false).map Grid.toRows)
def box30328_17_gram59_left : Option (Grid 12) := box30328_17_gram59_leftRows.map Grid.ofRows
theorem box30328_17_gram59_left_eq : splitChild? row30328Orientation.signs box30328_17_gram59_run0 0 0 5 7 (-164132024820103) false = box30328_17_gram59_left := by decide +kernel

def box30328_17_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram59_run0 0 0 5 7 (-164132024820103) true).map Grid.toRows)
def box30328_17_gram59_right : Option (Grid 12) := box30328_17_gram59_rightRows.map Grid.ofRows
theorem box30328_17_gram59_right_eq : splitChild? row30328Orientation.signs box30328_17_gram59_run0 0 0 5 7 (-164132024820103) true = box30328_17_gram59_right := by decide +kernel

theorem box30328_17_gram104_run : box30328_17_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram0_right

def box30328_17_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram0_right 0 0 0 7 (114943392244299) false).map Grid.toRows)
def box30328_17_gram104_left : Option (Grid 12) := box30328_17_gram104_leftRows.map Grid.ofRows
theorem box30328_17_gram104_left_eq : splitChild? row30328Orientation.signs box30328_17_gram0_right 0 0 0 7 (114943392244299) false = box30328_17_gram104_left := by decide +kernel

def box30328_17_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram0_right 0 0 0 7 (114943392244299) true).map Grid.toRows)
def box30328_17_gram104_right : Option (Grid 12) := box30328_17_gram104_rightRows.map Grid.ofRows
theorem box30328_17_gram104_right_eq : splitChild? row30328Orientation.signs box30328_17_gram0_right 0 0 0 7 (114943392244299) true = box30328_17_gram104_right := by decide +kernel

theorem box30328_17_gram105_run : box30328_17_gram104_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram104_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram104_left

def box30328_17_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram104_left 0 0 5 7 (-121151243339297) false).map Grid.toRows)
def box30328_17_gram105_left : Option (Grid 12) := box30328_17_gram105_leftRows.map Grid.ofRows
theorem box30328_17_gram105_left_eq : splitChild? row30328Orientation.signs box30328_17_gram104_left 0 0 5 7 (-121151243339297) false = box30328_17_gram105_left := by decide +kernel

def box30328_17_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram104_left 0 0 5 7 (-121151243339297) true).map Grid.toRows)
def box30328_17_gram105_right : Option (Grid 12) := box30328_17_gram105_rightRows.map Grid.ofRows
theorem box30328_17_gram105_right_eq : splitChild? row30328Orientation.signs box30328_17_gram104_left 0 0 5 7 (-121151243339297) true = box30328_17_gram105_right := by decide +kernel

theorem box30328_17_gram106_run : box30328_17_gram105_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram105_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram105_left

def box30328_17_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram105_left 0 0 0 5 (161028099272603) false).map Grid.toRows)
def box30328_17_gram106_left : Option (Grid 12) := box30328_17_gram106_leftRows.map Grid.ofRows
theorem box30328_17_gram106_left_eq : splitChild? row30328Orientation.signs box30328_17_gram105_left 0 0 0 5 (161028099272603) false = box30328_17_gram106_left := by decide +kernel

def box30328_17_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram105_left 0 0 0 5 (161028099272603) true).map Grid.toRows)
def box30328_17_gram106_right : Option (Grid 12) := box30328_17_gram106_rightRows.map Grid.ofRows
theorem box30328_17_gram106_right_eq : splitChild? row30328Orientation.signs box30328_17_gram105_left 0 0 0 5 (161028099272603) true = box30328_17_gram106_right := by decide +kernel

theorem box30328_17_gram107_run : box30328_17_gram106_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram106_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram106_left

def box30328_17_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram106_left 0 0 0 7 (68858685215994) false).map Grid.toRows)
def box30328_17_gram107_left : Option (Grid 12) := box30328_17_gram107_leftRows.map Grid.ofRows
theorem box30328_17_gram107_left_eq : splitChild? row30328Orientation.signs box30328_17_gram106_left 0 0 0 7 (68858685215994) false = box30328_17_gram107_left := by decide +kernel

def box30328_17_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram106_left 0 0 0 7 (68858685215994) true).map Grid.toRows)
def box30328_17_gram107_right : Option (Grid 12) := box30328_17_gram107_rightRows.map Grid.ofRows
theorem box30328_17_gram107_right_eq : splitChild? row30328Orientation.signs box30328_17_gram106_left 0 0 0 7 (68858685215994) true = box30328_17_gram107_right := by decide +kernel

theorem box30328_17_gram123_run : box30328_17_gram107_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram107_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram107_right

def box30328_17_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram107_right 0 0 5 7 (-164132024820103) false).map Grid.toRows)
def box30328_17_gram123_left : Option (Grid 12) := box30328_17_gram123_leftRows.map Grid.ofRows
theorem box30328_17_gram123_left_eq : splitChild? row30328Orientation.signs box30328_17_gram107_right 0 0 5 7 (-164132024820103) false = box30328_17_gram123_left := by decide +kernel

def box30328_17_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram107_right 0 0 5 7 (-164132024820103) true).map Grid.toRows)
def box30328_17_gram123_right : Option (Grid 12) := box30328_17_gram123_rightRows.map Grid.ofRows
theorem box30328_17_gram123_right_eq : splitChild? row30328Orientation.signs box30328_17_gram107_right 0 0 5 7 (-164132024820103) true = box30328_17_gram123_right := by decide +kernel

def box30328_17_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram123_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_17_gram124_run0 : Option (Grid 12) := box30328_17_gram124_run0Rows.map Grid.ofRows
theorem box30328_17_gram124_run0_eq : (box30328_17_gram123_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_17_gram124_run0 := by decide +kernel

theorem box30328_17_gram124_run : box30328_17_gram123_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_17_gram124_run0 :=
  box30328_17_gram124_run0_eq

def box30328_17_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram124_run0 0 0 0 7 (91901038730146) false).map Grid.toRows)
def box30328_17_gram124_left : Option (Grid 12) := box30328_17_gram124_leftRows.map Grid.ofRows
theorem box30328_17_gram124_left_eq : splitChild? row30328Orientation.signs box30328_17_gram124_run0 0 0 0 7 (91901038730146) false = box30328_17_gram124_left := by decide +kernel

def box30328_17_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram124_run0 0 0 0 7 (91901038730146) true).map Grid.toRows)
def box30328_17_gram124_right : Option (Grid 12) := box30328_17_gram124_rightRows.map Grid.ofRows
theorem box30328_17_gram124_right_eq : splitChild? row30328Orientation.signs box30328_17_gram124_run0 0 0 0 7 (91901038730146) true = box30328_17_gram124_right := by decide +kernel

theorem box30328_17_gram125_run : box30328_17_gram124_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram124_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram124_left

def box30328_17_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram124_left 0 0 0 5 (137985745758451) false).map Grid.toRows)
def box30328_17_gram125_left : Option (Grid 12) := box30328_17_gram125_leftRows.map Grid.ofRows
theorem box30328_17_gram125_left_eq : splitChild? row30328Orientation.signs box30328_17_gram124_left 0 0 0 5 (137985745758451) false = box30328_17_gram125_left := by decide +kernel

def box30328_17_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram124_left 0 0 0 5 (137985745758451) true).map Grid.toRows)
def box30328_17_gram125_right : Option (Grid 12) := box30328_17_gram125_rightRows.map Grid.ofRows
theorem box30328_17_gram125_right_eq : splitChild? row30328Orientation.signs box30328_17_gram124_left 0 0 0 5 (137985745758451) true = box30328_17_gram125_right := by decide +kernel

def box30328_17_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram124_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_17_gram150_run0 : Option (Grid 12) := box30328_17_gram150_run0Rows.map Grid.ofRows
theorem box30328_17_gram150_run0_eq : (box30328_17_gram124_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_17_gram150_run0 := by decide +kernel

theorem box30328_17_gram150_run : box30328_17_gram124_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_17_gram150_run0 :=
  box30328_17_gram150_run0_eq

def box30328_17_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram150_run0 0 0 0 5 (137985745758451) false).map Grid.toRows)
def box30328_17_gram150_left : Option (Grid 12) := box30328_17_gram150_leftRows.map Grid.ofRows
theorem box30328_17_gram150_left_eq : splitChild? row30328Orientation.signs box30328_17_gram150_run0 0 0 0 5 (137985745758451) false = box30328_17_gram150_left := by decide +kernel

def box30328_17_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram150_run0 0 0 0 5 (137985745758451) true).map Grid.toRows)
def box30328_17_gram150_right : Option (Grid 12) := box30328_17_gram150_rightRows.map Grid.ofRows
theorem box30328_17_gram150_right_eq : splitChild? row30328Orientation.signs box30328_17_gram150_run0 0 0 0 5 (137985745758451) true = box30328_17_gram150_right := by decide +kernel

theorem box30328_17_gram208_run : box30328_17_gram106_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram106_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram106_right

def box30328_17_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram106_right 0 0 0 7 (68858685215994) false).map Grid.toRows)
def box30328_17_gram208_left : Option (Grid 12) := box30328_17_gram208_leftRows.map Grid.ofRows
theorem box30328_17_gram208_left_eq : splitChild? row30328Orientation.signs box30328_17_gram106_right 0 0 0 7 (68858685215994) false = box30328_17_gram208_left := by decide +kernel

def box30328_17_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram106_right 0 0 0 7 (68858685215994) true).map Grid.toRows)
def box30328_17_gram208_right : Option (Grid 12) := box30328_17_gram208_rightRows.map Grid.ofRows
theorem box30328_17_gram208_right_eq : splitChild? row30328Orientation.signs box30328_17_gram106_right 0 0 0 7 (68858685215994) true = box30328_17_gram208_right := by decide +kernel

theorem box30328_17_gram209_run : box30328_17_gram208_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram208_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram208_left

def box30328_17_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram208_left 0 0 5 7 (-164132024820103) false).map Grid.toRows)
def box30328_17_gram209_left : Option (Grid 12) := box30328_17_gram209_leftRows.map Grid.ofRows
theorem box30328_17_gram209_left_eq : splitChild? row30328Orientation.signs box30328_17_gram208_left 0 0 5 7 (-164132024820103) false = box30328_17_gram209_left := by decide +kernel

def box30328_17_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram208_left 0 0 5 7 (-164132024820103) true).map Grid.toRows)
def box30328_17_gram209_right : Option (Grid 12) := box30328_17_gram209_rightRows.map Grid.ofRows
theorem box30328_17_gram209_right_eq : splitChild? row30328Orientation.signs box30328_17_gram208_left 0 0 5 7 (-164132024820103) true = box30328_17_gram209_right := by decide +kernel

def box30328_17_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram209_left.bind (run row30328Orientation.signs 6 0xa05172b5a1b571b5b2a5ba75))).map Grid.toRows)
def box30328_17_gram210_run0 : Option (Grid 12) := box30328_17_gram210_run0Rows.map Grid.ofRows
theorem box30328_17_gram210_run0_eq : (box30328_17_gram209_left.bind (run row30328Orientation.signs 6 0xa05172b5a1b571b5b2a5ba75)) = box30328_17_gram210_run0 := by decide +kernel

theorem box30328_17_gram210_run : box30328_17_gram209_left.bind (run row30328Orientation.signs 6 0xa05172b5a1b571b5b2a5ba75) = box30328_17_gram210_run0 :=
  box30328_17_gram210_run0_eq

def box30328_17_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram210_run0 0 0 0 5 (184070452786755) false).map Grid.toRows)
def box30328_17_gram210_left : Option (Grid 12) := box30328_17_gram210_leftRows.map Grid.ofRows
theorem box30328_17_gram210_left_eq : splitChild? row30328Orientation.signs box30328_17_gram210_run0 0 0 0 5 (184070452786755) false = box30328_17_gram210_left := by decide +kernel

def box30328_17_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram210_run0 0 0 0 5 (184070452786755) true).map Grid.toRows)
def box30328_17_gram210_right : Option (Grid 12) := box30328_17_gram210_rightRows.map Grid.ofRows
theorem box30328_17_gram210_right_eq : splitChild? row30328Orientation.signs box30328_17_gram210_run0 0 0 0 5 (184070452786755) true = box30328_17_gram210_right := by decide +kernel

def box30328_17_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram208_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_17_gram248_run0 : Option (Grid 12) := box30328_17_gram248_run0Rows.map Grid.ofRows
theorem box30328_17_gram248_run0_eq : (box30328_17_gram208_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_17_gram248_run0 := by decide +kernel

theorem box30328_17_gram248_run : box30328_17_gram208_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_17_gram248_run0 :=
  box30328_17_gram248_run0_eq

def box30328_17_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram248_run0 0 0 5 7 (-164132024820103) false).map Grid.toRows)
def box30328_17_gram248_left : Option (Grid 12) := box30328_17_gram248_leftRows.map Grid.ofRows
theorem box30328_17_gram248_left_eq : splitChild? row30328Orientation.signs box30328_17_gram248_run0 0 0 5 7 (-164132024820103) false = box30328_17_gram248_left := by decide +kernel

def box30328_17_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram248_run0 0 0 5 7 (-164132024820103) true).map Grid.toRows)
def box30328_17_gram248_right : Option (Grid 12) := box30328_17_gram248_rightRows.map Grid.ofRows
theorem box30328_17_gram248_right_eq : splitChild? row30328Orientation.signs box30328_17_gram248_run0 0 0 5 7 (-164132024820103) true = box30328_17_gram248_right := by decide +kernel

theorem box30328_17_gram266_run : box30328_17_gram248_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram248_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram248_right

def box30328_17_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram248_right 0 0 0 5 (184070452786755) false).map Grid.toRows)
def box30328_17_gram266_left : Option (Grid 12) := box30328_17_gram266_leftRows.map Grid.ofRows
theorem box30328_17_gram266_left_eq : splitChild? row30328Orientation.signs box30328_17_gram248_right 0 0 0 5 (184070452786755) false = box30328_17_gram266_left := by decide +kernel

def box30328_17_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram248_right 0 0 0 5 (184070452786755) true).map Grid.toRows)
def box30328_17_gram266_right : Option (Grid 12) := box30328_17_gram266_rightRows.map Grid.ofRows
theorem box30328_17_gram266_right_eq : splitChild? row30328Orientation.signs box30328_17_gram248_right 0 0 0 5 (184070452786755) true = box30328_17_gram266_right := by decide +kernel

def box30328_17_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram266_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_17_gram267_run0 : Option (Grid 12) := box30328_17_gram267_run0Rows.map Grid.ofRows
theorem box30328_17_gram267_run0_eq : (box30328_17_gram266_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_17_gram267_run0 := by decide +kernel

theorem box30328_17_gram267_run : box30328_17_gram266_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_17_gram267_run0 :=
  box30328_17_gram267_run0_eq

def box30328_17_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram267_run0 0 0 0 7 (91901038730146) false).map Grid.toRows)
def box30328_17_gram267_left : Option (Grid 12) := box30328_17_gram267_leftRows.map Grid.ofRows
theorem box30328_17_gram267_left_eq : splitChild? row30328Orientation.signs box30328_17_gram267_run0 0 0 0 7 (91901038730146) false = box30328_17_gram267_left := by decide +kernel

def box30328_17_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram267_run0 0 0 0 7 (91901038730146) true).map Grid.toRows)
def box30328_17_gram267_right : Option (Grid 12) := box30328_17_gram267_rightRows.map Grid.ofRows
theorem box30328_17_gram267_right_eq : splitChild? row30328Orientation.signs box30328_17_gram267_run0 0 0 0 7 (91901038730146) true = box30328_17_gram267_right := by decide +kernel

theorem box30328_17_gram288_run : box30328_17_gram266_right.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram266_right :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram266_right

def box30328_17_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram266_right 0 0 0 7 (91901038730146) false).map Grid.toRows)
def box30328_17_gram288_left : Option (Grid 12) := box30328_17_gram288_leftRows.map Grid.ofRows
theorem box30328_17_gram288_left_eq : splitChild? row30328Orientation.signs box30328_17_gram266_right 0 0 0 7 (91901038730146) false = box30328_17_gram288_left := by decide +kernel

def box30328_17_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram266_right 0 0 0 7 (91901038730146) true).map Grid.toRows)
def box30328_17_gram288_right : Option (Grid 12) := box30328_17_gram288_rightRows.map Grid.ofRows
theorem box30328_17_gram288_right_eq : splitChild? row30328Orientation.signs box30328_17_gram266_right 0 0 0 7 (91901038730146) true = box30328_17_gram288_right := by decide +kernel

def box30328_17_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram104_right.bind (run row30328Orientation.signs 4 0x72a6a073a6727230))).map Grid.toRows)
def box30328_17_gram348_run0 : Option (Grid 12) := box30328_17_gram348_run0Rows.map Grid.ofRows
theorem box30328_17_gram348_run0_eq : (box30328_17_gram104_right.bind (run row30328Orientation.signs 4 0x72a6a073a6727230)) = box30328_17_gram348_run0 := by decide +kernel

theorem box30328_17_gram348_run : box30328_17_gram104_right.bind (run row30328Orientation.signs 4 0x72a6a073a6727230) = box30328_17_gram348_run0 :=
  box30328_17_gram348_run0_eq

def box30328_17_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram348_run0 0 0 5 7 (-121151243339297) false).map Grid.toRows)
def box30328_17_gram348_left : Option (Grid 12) := box30328_17_gram348_leftRows.map Grid.ofRows
theorem box30328_17_gram348_left_eq : splitChild? row30328Orientation.signs box30328_17_gram348_run0 0 0 5 7 (-121151243339297) false = box30328_17_gram348_left := by decide +kernel

def box30328_17_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram348_run0 0 0 5 7 (-121151243339297) true).map Grid.toRows)
def box30328_17_gram348_right : Option (Grid 12) := box30328_17_gram348_rightRows.map Grid.ofRows
theorem box30328_17_gram348_right_eq : splitChild? row30328Orientation.signs box30328_17_gram348_run0 0 0 5 7 (-121151243339297) true = box30328_17_gram348_right := by decide +kernel

def box30328_17_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram348_left.bind (run row30328Orientation.signs 8 0x72a6a67272a6a67272a6a67272a6a672))).map Grid.toRows)
def box30328_17_gram349_run0 : Option (Grid 12) := box30328_17_gram349_run0Rows.map Grid.ofRows
theorem box30328_17_gram349_run0_eq : (box30328_17_gram348_left.bind (run row30328Orientation.signs 8 0x72a6a67272a6a67272a6a67272a6a672)) = box30328_17_gram349_run0 := by decide +kernel

theorem box30328_17_gram349_run : box30328_17_gram348_left.bind (run row30328Orientation.signs 8 0x72a6a67272a6a67272a6a67272a6a672) = box30328_17_gram349_run0 :=
  box30328_17_gram349_run0_eq

def box30328_17_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram349_run0 0 0 0 5 (161028099272603) false).map Grid.toRows)
def box30328_17_gram349_left : Option (Grid 12) := box30328_17_gram349_leftRows.map Grid.ofRows
theorem box30328_17_gram349_left_eq : splitChild? row30328Orientation.signs box30328_17_gram349_run0 0 0 0 5 (161028099272603) false = box30328_17_gram349_left := by decide +kernel

def box30328_17_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram349_run0 0 0 0 5 (161028099272603) true).map Grid.toRows)
def box30328_17_gram349_right : Option (Grid 12) := box30328_17_gram349_rightRows.map Grid.ofRows
theorem box30328_17_gram349_right_eq : splitChild? row30328Orientation.signs box30328_17_gram349_run0 0 0 0 5 (161028099272603) true = box30328_17_gram349_right := by decide +kernel

theorem box30328_17_gram350_run : box30328_17_gram349_left.bind (run row30328Orientation.signs 0 0x0) = box30328_17_gram349_left :=
  run_from_zero row30328Orientation.signs 0 box30328_17_gram349_left

def box30328_17_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram349_left 0 0 0 7 (161028099272603) false).map Grid.toRows)
def box30328_17_gram350_left : Option (Grid 12) := box30328_17_gram350_leftRows.map Grid.ofRows
theorem box30328_17_gram350_left_eq : splitChild? row30328Orientation.signs box30328_17_gram349_left 0 0 0 7 (161028099272603) false = box30328_17_gram350_left := by decide +kernel

def box30328_17_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram349_left 0 0 0 7 (161028099272603) true).map Grid.toRows)
def box30328_17_gram350_right : Option (Grid 12) := box30328_17_gram350_rightRows.map Grid.ofRows
theorem box30328_17_gram350_right_eq : splitChild? row30328Orientation.signs box30328_17_gram349_left 0 0 0 7 (161028099272603) true = box30328_17_gram350_right := by decide +kernel

def box30328_17_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram350_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_17_gram351_run0 : Option (Grid 12) := box30328_17_gram351_run0Rows.map Grid.ofRows
theorem box30328_17_gram351_run0_eq : (box30328_17_gram350_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_17_gram351_run0 := by decide +kernel

theorem box30328_17_gram351_run : box30328_17_gram350_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_17_gram351_run0 :=
  box30328_17_gram351_run0_eq

def box30328_17_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram351_run0 0 0 5 7 (-164132024820103) false).map Grid.toRows)
def box30328_17_gram351_left : Option (Grid 12) := box30328_17_gram351_leftRows.map Grid.ofRows
theorem box30328_17_gram351_left_eq : splitChild? row30328Orientation.signs box30328_17_gram351_run0 0 0 5 7 (-164132024820103) false = box30328_17_gram351_left := by decide +kernel

def box30328_17_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram351_run0 0 0 5 7 (-164132024820103) true).map Grid.toRows)
def box30328_17_gram351_right : Option (Grid 12) := box30328_17_gram351_rightRows.map Grid.ofRows
theorem box30328_17_gram351_right_eq : splitChild? row30328Orientation.signs box30328_17_gram351_run0 0 0 5 7 (-164132024820103) true = box30328_17_gram351_right := by decide +kernel

def box30328_17_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_17_gram351_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_17_gram371_run0 : Option (Grid 12) := box30328_17_gram371_run0Rows.map Grid.ofRows
theorem box30328_17_gram371_run0_eq : (box30328_17_gram351_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_17_gram371_run0 := by decide +kernel

theorem box30328_17_gram371_run : box30328_17_gram351_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_17_gram371_run0 :=
  box30328_17_gram371_run0_eq

def box30328_17_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram371_run0 0 0 0 5 (137985745758451) false).map Grid.toRows)
def box30328_17_gram371_left : Option (Grid 12) := box30328_17_gram371_leftRows.map Grid.ofRows
theorem box30328_17_gram371_left_eq : splitChild? row30328Orientation.signs box30328_17_gram371_run0 0 0 0 5 (137985745758451) false = box30328_17_gram371_left := by decide +kernel

def box30328_17_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_17_gram371_run0 0 0 0 5 (137985745758451) true).map Grid.toRows)
def box30328_17_gram371_right : Option (Grid 12) := box30328_17_gram371_rightRows.map Grid.ofRows
theorem box30328_17_gram371_right_eq : splitChild? row30328Orientation.signs box30328_17_gram371_run0 0 0 0 5 (137985745758451) true = box30328_17_gram371_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
