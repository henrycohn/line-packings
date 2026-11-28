module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box30300_8_start : Option (Grid 12) := box30300_8_startRows.map Grid.ofRows
theorem box30300_8_start_eq : (some (angleStart row30300Pattern row30300Cuts (206743370393976, 207112806300908))) = box30300_8_start := by decide +kernel

def box30300_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_start.bind (run row30300Orientation.signs 6 0x532032606032659296b87263))).map Grid.toRows)
def box30300_8_gram0_run0 : Option (Grid 12) := box30300_8_gram0_run0Rows.map Grid.ofRows
theorem box30300_8_gram0_run0_eq : (box30300_8_start.bind (run row30300Orientation.signs 6 0x532032606032659296b87263)) = box30300_8_gram0_run0 := by decide +kernel

theorem box30300_8_gram0_run : box30300_8_start.bind (run row30300Orientation.signs 6 0x532032606032659296b87263) = box30300_8_gram0_run0 :=
  box30300_8_gram0_run0_eq

def box30300_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram0_run0 0 0 4 5 (114671920349500) false).map Grid.toRows)
def box30300_8_gram0_left : Option (Grid 12) := box30300_8_gram0_leftRows.map Grid.ofRows
theorem box30300_8_gram0_left_eq : splitChild? row30300Orientation.signs box30300_8_gram0_run0 0 0 4 5 (114671920349500) false = box30300_8_gram0_left := by decide +kernel

def box30300_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram0_run0 0 0 4 5 (114671920349500) true).map Grid.toRows)
def box30300_8_gram0_right : Option (Grid 12) := box30300_8_gram0_rightRows.map Grid.ofRows
theorem box30300_8_gram0_right_eq : splitChild? row30300Orientation.signs box30300_8_gram0_run0 0 0 4 5 (114671920349500) true = box30300_8_gram0_right := by decide +kernel

theorem box30300_8_gram1_run : box30300_8_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_8_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_8_gram0_left

def box30300_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram0_left 0 0 5 6 (106135562616473) false).map Grid.toRows)
def box30300_8_gram1_left : Option (Grid 12) := box30300_8_gram1_leftRows.map Grid.ofRows
theorem box30300_8_gram1_left_eq : splitChild? row30300Orientation.signs box30300_8_gram0_left 0 0 5 6 (106135562616473) false = box30300_8_gram1_left := by decide +kernel

def box30300_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram0_left 0 0 5 6 (106135562616473) true).map Grid.toRows)
def box30300_8_gram1_right : Option (Grid 12) := box30300_8_gram1_rightRows.map Grid.ofRows
theorem box30300_8_gram1_right_eq : splitChild? row30300Orientation.signs box30300_8_gram0_left 0 0 5 6 (106135562616473) true = box30300_8_gram1_right := by decide +kernel

theorem box30300_8_gram2_run : box30300_8_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_8_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_8_gram1_left

def box30300_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram1_left 0 0 4 5 (68451477373796) false).map Grid.toRows)
def box30300_8_gram2_left : Option (Grid 12) := box30300_8_gram2_leftRows.map Grid.ofRows
theorem box30300_8_gram2_left_eq : splitChild? row30300Orientation.signs box30300_8_gram1_left 0 0 4 5 (68451477373796) false = box30300_8_gram2_left := by decide +kernel

def box30300_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram1_left 0 0 4 5 (68451477373796) true).map Grid.toRows)
def box30300_8_gram2_right : Option (Grid 12) := box30300_8_gram2_rightRows.map Grid.ofRows
theorem box30300_8_gram2_right_eq : splitChild? row30300Orientation.signs box30300_8_gram1_left 0 0 4 5 (68451477373796) true = box30300_8_gram2_right := by decide +kernel

def box30300_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154))).map Grid.toRows)
def box30300_8_gram8_run0 : Option (Grid 12) := box30300_8_gram8_run0Rows.map Grid.ofRows
theorem box30300_8_gram8_run0_eq : (box30300_8_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154)) = box30300_8_gram8_run0 := by decide +kernel

theorem box30300_8_gram8_run : box30300_8_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154) = box30300_8_gram8_run0 :=
  box30300_8_gram8_run0_eq

def box30300_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram8_run0 0 0 5 6 (64183298507282) false).map Grid.toRows)
def box30300_8_gram8_left : Option (Grid 12) := box30300_8_gram8_leftRows.map Grid.ofRows
theorem box30300_8_gram8_left_eq : splitChild? row30300Orientation.signs box30300_8_gram8_run0 0 0 5 6 (64183298507282) false = box30300_8_gram8_left := by decide +kernel

def box30300_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram8_run0 0 0 5 6 (64183298507282) true).map Grid.toRows)
def box30300_8_gram8_right : Option (Grid 12) := box30300_8_gram8_rightRows.map Grid.ofRows
theorem box30300_8_gram8_right_eq : splitChild? row30300Orientation.signs box30300_8_gram8_run0 0 0 5 6 (64183298507282) true = box30300_8_gram8_right := by decide +kernel

theorem box30300_8_gram28_run : box30300_8_gram8_right.bind (run row30300Orientation.signs 0 0x0) = box30300_8_gram8_right :=
  run_from_zero row30300Orientation.signs 0 box30300_8_gram8_right

def box30300_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram8_right 0 0 4 5 (91561698861648) false).map Grid.toRows)
def box30300_8_gram28_left : Option (Grid 12) := box30300_8_gram28_leftRows.map Grid.ofRows
theorem box30300_8_gram28_left_eq : splitChild? row30300Orientation.signs box30300_8_gram8_right 0 0 4 5 (91561698861648) false = box30300_8_gram28_left := by decide +kernel

def box30300_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram8_right 0 0 4 5 (91561698861648) true).map Grid.toRows)
def box30300_8_gram28_right : Option (Grid 12) := box30300_8_gram28_rightRows.map Grid.ofRows
theorem box30300_8_gram28_right_eq : splitChild? row30300Orientation.signs box30300_8_gram8_right 0 0 4 5 (91561698861648) true = box30300_8_gram28_right := by decide +kernel

theorem box30300_8_gram46_run : box30300_8_gram28_right.bind (run row30300Orientation.signs 0 0x0) = box30300_8_gram28_right :=
  run_from_zero row30300Orientation.signs 0 box30300_8_gram28_right

def box30300_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram28_right 0 0 5 6 (85159430561877) false).map Grid.toRows)
def box30300_8_gram46_left : Option (Grid 12) := box30300_8_gram46_leftRows.map Grid.ofRows
theorem box30300_8_gram46_left_eq : splitChild? row30300Orientation.signs box30300_8_gram28_right 0 0 5 6 (85159430561877) false = box30300_8_gram46_left := by decide +kernel

def box30300_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram28_right 0 0 5 6 (85159430561877) true).map Grid.toRows)
def box30300_8_gram46_right : Option (Grid 12) := box30300_8_gram46_rightRows.map Grid.ofRows
theorem box30300_8_gram46_right_eq : splitChild? row30300Orientation.signs box30300_8_gram28_right 0 0 5 6 (85159430561877) true = box30300_8_gram46_right := by decide +kernel

def box30300_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram0_right.bind (run row30300Orientation.signs 3 0xa25450425041))).map Grid.toRows)
def box30300_8_gram94_run0 : Option (Grid 12) := box30300_8_gram94_run0Rows.map Grid.ofRows
theorem box30300_8_gram94_run0_eq : (box30300_8_gram0_right.bind (run row30300Orientation.signs 3 0xa25450425041)) = box30300_8_gram94_run0 := by decide +kernel

theorem box30300_8_gram94_run : box30300_8_gram0_right.bind (run row30300Orientation.signs 3 0xa25450425041) = box30300_8_gram94_run0 :=
  box30300_8_gram94_run0_eq

def box30300_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram94_run0 0 0 5 6 (78075184483161) false).map Grid.toRows)
def box30300_8_gram94_left : Option (Grid 12) := box30300_8_gram94_leftRows.map Grid.ofRows
theorem box30300_8_gram94_left_eq : splitChild? row30300Orientation.signs box30300_8_gram94_run0 0 0 5 6 (78075184483161) false = box30300_8_gram94_left := by decide +kernel

def box30300_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram94_run0 0 0 5 6 (78075184483161) true).map Grid.toRows)
def box30300_8_gram94_right : Option (Grid 12) := box30300_8_gram94_rightRows.map Grid.ofRows
theorem box30300_8_gram94_right_eq : splitChild? row30300Orientation.signs box30300_8_gram94_run0 0 0 5 6 (78075184483161) true = box30300_8_gram94_right := by decide +kernel

def box30300_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_8_gram94_left.bind (run row30300Orientation.signs 3 0x314040515486))).map Grid.toRows)
def box30300_8_gram95_run0 : Option (Grid 12) := box30300_8_gram95_run0Rows.map Grid.ofRows
theorem box30300_8_gram95_run0_eq : (box30300_8_gram94_left.bind (run row30300Orientation.signs 3 0x314040515486)) = box30300_8_gram95_run0 := by decide +kernel

theorem box30300_8_gram95_run : box30300_8_gram94_left.bind (run row30300Orientation.signs 3 0x314040515486) = box30300_8_gram95_run0 :=
  box30300_8_gram95_run0_eq

def box30300_8_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram95_run0 0 0 4 5 (143508736783988) false).map Grid.toRows)
def box30300_8_gram95_left : Option (Grid 12) := box30300_8_gram95_leftRows.map Grid.ofRows
theorem box30300_8_gram95_left_eq : splitChild? row30300Orientation.signs box30300_8_gram95_run0 0 0 4 5 (143508736783988) false = box30300_8_gram95_left := by decide +kernel

def box30300_8_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram95_run0 0 0 4 5 (143508736783988) true).map Grid.toRows)
def box30300_8_gram95_right : Option (Grid 12) := box30300_8_gram95_rightRows.map Grid.ofRows
theorem box30300_8_gram95_right_eq : splitChild? row30300Orientation.signs box30300_8_gram95_run0 0 0 4 5 (143508736783988) true = box30300_8_gram95_right := by decide +kernel

theorem box30300_8_gram96_run : box30300_8_gram95_left.bind (run row30300Orientation.signs 0 0x0) = box30300_8_gram95_left :=
  run_from_zero row30300Orientation.signs 0 box30300_8_gram95_left

def box30300_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram95_left 0 0 5 6 (50153109440626) false).map Grid.toRows)
def box30300_8_gram96_left : Option (Grid 12) := box30300_8_gram96_leftRows.map Grid.ofRows
theorem box30300_8_gram96_left_eq : splitChild? row30300Orientation.signs box30300_8_gram95_left 0 0 5 6 (50153109440626) false = box30300_8_gram96_left := by decide +kernel

def box30300_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_8_gram95_left 0 0 5 6 (50153109440626) true).map Grid.toRows)
def box30300_8_gram96_right : Option (Grid 12) := box30300_8_gram96_rightRows.map Grid.ofRows
theorem box30300_8_gram96_right_eq : splitChild? row30300Orientation.signs box30300_8_gram95_left 0 0 5 6 (50153109440626) true = box30300_8_gram96_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
