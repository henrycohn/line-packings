module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (205450344719711, 205635062673177)))).map Grid.toRows)
def box27686_9_start : Option (Grid 12) := box27686_9_startRows.map Grid.ofRows
theorem box27686_9_start_eq : (some (angleStart row27686Pattern row27686Cuts (205450344719711, 205635062673177))) = box27686_9_start := by decide +kernel

def box27686_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_start.bind (run row27686Orientation.signs 7 0x3210213032106472439091402130))).map Grid.toRows)
def box27686_9_gram0_run0 : Option (Grid 12) := box27686_9_gram0_run0Rows.map Grid.ofRows
theorem box27686_9_gram0_run0_eq : (box27686_9_start.bind (run row27686Orientation.signs 7 0x3210213032106472439091402130)) = box27686_9_gram0_run0 := by decide +kernel

theorem box27686_9_gram0_run : box27686_9_start.bind (run row27686Orientation.signs 7 0x3210213032106472439091402130) = box27686_9_gram0_run0 :=
  box27686_9_gram0_run0_eq

def box27686_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram0_run0 0 0 3 7 (13067384456243) false).map Grid.toRows)
def box27686_9_gram0_left : Option (Grid 12) := box27686_9_gram0_leftRows.map Grid.ofRows
theorem box27686_9_gram0_left_eq : splitChild? row27686Orientation.signs box27686_9_gram0_run0 0 0 3 7 (13067384456243) false = box27686_9_gram0_left := by decide +kernel

def box27686_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram0_run0 0 0 3 7 (13067384456243) true).map Grid.toRows)
def box27686_9_gram0_right : Option (Grid 12) := box27686_9_gram0_rightRows.map Grid.ofRows
theorem box27686_9_gram0_right_eq : splitChild? row27686Orientation.signs box27686_9_gram0_run0 0 0 3 7 (13067384456243) true = box27686_9_gram0_right := by decide +kernel

theorem box27686_9_gram1_run : box27686_9_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram0_left

def box27686_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram0_left 0 0 3 7 (-83216454652224) false).map Grid.toRows)
def box27686_9_gram1_left : Option (Grid 12) := box27686_9_gram1_leftRows.map Grid.ofRows
theorem box27686_9_gram1_left_eq : splitChild? row27686Orientation.signs box27686_9_gram0_left 0 0 3 7 (-83216454652224) false = box27686_9_gram1_left := by decide +kernel

def box27686_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram0_left 0 0 3 7 (-83216454652224) true).map Grid.toRows)
def box27686_9_gram1_right : Option (Grid 12) := box27686_9_gram1_rightRows.map Grid.ofRows
theorem box27686_9_gram1_right_eq : splitChild? row27686Orientation.signs box27686_9_gram0_left 0 0 3 7 (-83216454652224) true = box27686_9_gram1_right := by decide +kernel

theorem box27686_9_gram21_run : box27686_9_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1_right

def box27686_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1_right 0 0 1 7 (-112039533656831) false).map Grid.toRows)
def box27686_9_gram21_left : Option (Grid 12) := box27686_9_gram21_leftRows.map Grid.ofRows
theorem box27686_9_gram21_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1_right 0 0 1 7 (-112039533656831) false = box27686_9_gram21_left := by decide +kernel

def box27686_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1_right 0 0 1 7 (-112039533656831) true).map Grid.toRows)
def box27686_9_gram21_right : Option (Grid 12) := box27686_9_gram21_rightRows.map Grid.ofRows
theorem box27686_9_gram21_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1_right 0 0 1 7 (-112039533656831) true = box27686_9_gram21_right := by decide +kernel

def box27686_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram21_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_9_gram22_run0 : Option (Grid 12) := box27686_9_gram22_run0Rows.map Grid.ofRows
theorem box27686_9_gram22_run0_eq : (box27686_9_gram21_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_9_gram22_run0 := by decide +kernel

theorem box27686_9_gram22_run : box27686_9_gram21_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_9_gram22_run0 :=
  box27686_9_gram22_run0_eq

def box27686_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram22_run0 0 0 1 10 (112039533656830) false).map Grid.toRows)
def box27686_9_gram22_left : Option (Grid 12) := box27686_9_gram22_leftRows.map Grid.ofRows
theorem box27686_9_gram22_left_eq : splitChild? row27686Orientation.signs box27686_9_gram22_run0 0 0 1 10 (112039533656830) false = box27686_9_gram22_left := by decide +kernel

def box27686_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram22_run0 0 0 1 10 (112039533656830) true).map Grid.toRows)
def box27686_9_gram22_right : Option (Grid 12) := box27686_9_gram22_rightRows.map Grid.ofRows
theorem box27686_9_gram22_right_eq : splitChild? row27686Orientation.signs box27686_9_gram22_run0 0 0 1 10 (112039533656830) true = box27686_9_gram22_right := by decide +kernel

theorem box27686_9_gram82_run : box27686_9_gram22_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram22_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram22_right

def box27686_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram22_right 0 0 3 7 (-35074535097991) false).map Grid.toRows)
def box27686_9_gram82_left : Option (Grid 12) := box27686_9_gram82_leftRows.map Grid.ofRows
theorem box27686_9_gram82_left_eq : splitChild? row27686Orientation.signs box27686_9_gram22_right 0 0 3 7 (-35074535097991) false = box27686_9_gram82_left := by decide +kernel

def box27686_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram22_right 0 0 3 7 (-35074535097991) true).map Grid.toRows)
def box27686_9_gram82_right : Option (Grid 12) := box27686_9_gram82_rightRows.map Grid.ofRows
theorem box27686_9_gram82_right_eq : splitChild? row27686Orientation.signs box27686_9_gram22_right 0 0 3 7 (-35074535097991) true = box27686_9_gram82_right := by decide +kernel

theorem box27686_9_gram108_run : box27686_9_gram82_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram82_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram82_right

def box27686_9_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram82_right 0 0 1 10 (158837298165003) false).map Grid.toRows)
def box27686_9_gram108_left : Option (Grid 12) := box27686_9_gram108_leftRows.map Grid.ofRows
theorem box27686_9_gram108_left_eq : splitChild? row27686Orientation.signs box27686_9_gram82_right 0 0 1 10 (158837298165003) false = box27686_9_gram108_left := by decide +kernel

def box27686_9_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram82_right 0 0 1 10 (158837298165003) true).map Grid.toRows)
def box27686_9_gram108_right : Option (Grid 12) := box27686_9_gram108_rightRows.map Grid.ofRows
theorem box27686_9_gram108_right_eq : splitChild? row27686Orientation.signs box27686_9_gram82_right 0 0 1 10 (158837298165003) true = box27686_9_gram108_right := by decide +kernel

theorem box27686_9_gram109_run : box27686_9_gram108_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram108_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram108_left

def box27686_9_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram108_left 0 0 1 7 (-158837298165004) false).map Grid.toRows)
def box27686_9_gram109_left : Option (Grid 12) := box27686_9_gram109_leftRows.map Grid.ofRows
theorem box27686_9_gram109_left_eq : splitChild? row27686Orientation.signs box27686_9_gram108_left 0 0 1 7 (-158837298165004) false = box27686_9_gram109_left := by decide +kernel

def box27686_9_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram108_left 0 0 1 7 (-158837298165004) true).map Grid.toRows)
def box27686_9_gram109_right : Option (Grid 12) := box27686_9_gram109_rightRows.map Grid.ofRows
theorem box27686_9_gram109_right_eq : splitChild? row27686Orientation.signs box27686_9_gram108_left 0 0 1 7 (-158837298165004) true = box27686_9_gram109_right := by decide +kernel

def box27686_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram109_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
def box27686_9_gram119_run0 : Option (Grid 12) := box27686_9_gram119_run0Rows.map Grid.ofRows
theorem box27686_9_gram119_run0_eq : (box27686_9_gram109_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_9_gram119_run0 := by decide +kernel

theorem box27686_9_gram119_run : box27686_9_gram109_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_9_gram119_run0 :=
  box27686_9_gram119_run0_eq

def box27686_9_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram119_run0 0 0 3 7 (-11003575320874) false).map Grid.toRows)
def box27686_9_gram119_left : Option (Grid 12) := box27686_9_gram119_leftRows.map Grid.ofRows
theorem box27686_9_gram119_left_eq : splitChild? row27686Orientation.signs box27686_9_gram119_run0 0 0 3 7 (-11003575320874) false = box27686_9_gram119_left := by decide +kernel

def box27686_9_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram119_run0 0 0 3 7 (-11003575320874) true).map Grid.toRows)
def box27686_9_gram119_right : Option (Grid 12) := box27686_9_gram119_rightRows.map Grid.ofRows
theorem box27686_9_gram119_right_eq : splitChild? row27686Orientation.signs box27686_9_gram119_run0 0 0 3 7 (-11003575320874) true = box27686_9_gram119_right := by decide +kernel

theorem box27686_9_gram181_run : box27686_9_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram21_right

def box27686_9_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram21_right 0 0 1 10 (112039533656830) false).map Grid.toRows)
def box27686_9_gram181_left : Option (Grid 12) := box27686_9_gram181_leftRows.map Grid.ofRows
theorem box27686_9_gram181_left_eq : splitChild? row27686Orientation.signs box27686_9_gram21_right 0 0 1 10 (112039533656830) false = box27686_9_gram181_left := by decide +kernel

def box27686_9_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram21_right 0 0 1 10 (112039533656830) true).map Grid.toRows)
def box27686_9_gram181_right : Option (Grid 12) := box27686_9_gram181_rightRows.map Grid.ofRows
theorem box27686_9_gram181_right_eq : splitChild? row27686Orientation.signs box27686_9_gram21_right 0 0 1 10 (112039533656830) true = box27686_9_gram181_right := by decide +kernel

theorem box27686_9_gram182_run : box27686_9_gram181_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram181_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram181_left

def box27686_9_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram181_left 0 0 3 7 (-35074535097991) false).map Grid.toRows)
def box27686_9_gram182_left : Option (Grid 12) := box27686_9_gram182_leftRows.map Grid.ofRows
theorem box27686_9_gram182_left_eq : splitChild? row27686Orientation.signs box27686_9_gram181_left 0 0 3 7 (-35074535097991) false = box27686_9_gram182_left := by decide +kernel

def box27686_9_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram181_left 0 0 3 7 (-35074535097991) true).map Grid.toRows)
def box27686_9_gram182_right : Option (Grid 12) := box27686_9_gram182_rightRows.map Grid.ofRows
theorem box27686_9_gram182_right_eq : splitChild? row27686Orientation.signs box27686_9_gram181_left 0 0 3 7 (-35074535097991) true = box27686_9_gram182_right := by decide +kernel

def box27686_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram182_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_9_gram206_run0 : Option (Grid 12) := box27686_9_gram206_run0Rows.map Grid.ofRows
theorem box27686_9_gram206_run0_eq : (box27686_9_gram182_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_9_gram206_run0 := by decide +kernel

theorem box27686_9_gram206_run : box27686_9_gram182_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_9_gram206_run0 :=
  box27686_9_gram206_run0_eq

def box27686_9_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram206_run0 0 0 1 7 (-65241769148658) false).map Grid.toRows)
def box27686_9_gram206_left : Option (Grid 12) := box27686_9_gram206_leftRows.map Grid.ofRows
theorem box27686_9_gram206_left_eq : splitChild? row27686Orientation.signs box27686_9_gram206_run0 0 0 1 7 (-65241769148658) false = box27686_9_gram206_left := by decide +kernel

def box27686_9_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram206_run0 0 0 1 7 (-65241769148658) true).map Grid.toRows)
def box27686_9_gram206_right : Option (Grid 12) := box27686_9_gram206_rightRows.map Grid.ofRows
theorem box27686_9_gram206_right_eq : splitChild? row27686Orientation.signs box27686_9_gram206_run0 0 0 1 7 (-65241769148658) true = box27686_9_gram206_right := by decide +kernel

theorem box27686_9_gram241_run : box27686_9_gram181_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram181_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram181_right

def box27686_9_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram181_right 0 0 3 7 (-35074535097991) false).map Grid.toRows)
def box27686_9_gram241_left : Option (Grid 12) := box27686_9_gram241_leftRows.map Grid.ofRows
theorem box27686_9_gram241_left_eq : splitChild? row27686Orientation.signs box27686_9_gram181_right 0 0 3 7 (-35074535097991) false = box27686_9_gram241_left := by decide +kernel

def box27686_9_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram181_right 0 0 3 7 (-35074535097991) true).map Grid.toRows)
def box27686_9_gram241_right : Option (Grid 12) := box27686_9_gram241_rightRows.map Grid.ofRows
theorem box27686_9_gram241_right_eq : splitChild? row27686Orientation.signs box27686_9_gram181_right 0 0 3 7 (-35074535097991) true = box27686_9_gram241_right := by decide +kernel

def box27686_9_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram241_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_9_gram249_run0 : Option (Grid 12) := box27686_9_gram249_run0Rows.map Grid.ofRows
theorem box27686_9_gram249_run0_eq : (box27686_9_gram241_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_9_gram249_run0 := by decide +kernel

theorem box27686_9_gram249_run : box27686_9_gram241_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_9_gram249_run0 :=
  box27686_9_gram249_run0_eq

def box27686_9_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram249_run0 0 0 1 7 (-65241769148658) false).map Grid.toRows)
def box27686_9_gram249_left : Option (Grid 12) := box27686_9_gram249_leftRows.map Grid.ofRows
theorem box27686_9_gram249_left_eq : splitChild? row27686Orientation.signs box27686_9_gram249_run0 0 0 1 7 (-65241769148658) false = box27686_9_gram249_left := by decide +kernel

def box27686_9_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram249_run0 0 0 1 7 (-65241769148658) true).map Grid.toRows)
def box27686_9_gram249_right : Option (Grid 12) := box27686_9_gram249_rightRows.map Grid.ofRows
theorem box27686_9_gram249_right_eq : splitChild? row27686Orientation.signs box27686_9_gram249_run0 0 0 1 7 (-65241769148658) true = box27686_9_gram249_right := by decide +kernel

theorem box27686_9_gram250_run : box27686_9_gram249_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram249_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram249_left

def box27686_9_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram249_left 0 0 1 10 (158837298165003) false).map Grid.toRows)
def box27686_9_gram250_left : Option (Grid 12) := box27686_9_gram250_leftRows.map Grid.ofRows
theorem box27686_9_gram250_left_eq : splitChild? row27686Orientation.signs box27686_9_gram249_left 0 0 1 10 (158837298165003) false = box27686_9_gram250_left := by decide +kernel

def box27686_9_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram249_left 0 0 1 10 (158837298165003) true).map Grid.toRows)
def box27686_9_gram250_right : Option (Grid 12) := box27686_9_gram250_rightRows.map Grid.ofRows
theorem box27686_9_gram250_right_eq : splitChild? row27686Orientation.signs box27686_9_gram249_left 0 0 1 10 (158837298165003) true = box27686_9_gram250_right := by decide +kernel

def box27686_9_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram250_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
def box27686_9_gram251_run0 : Option (Grid 12) := box27686_9_gram251_run0Rows.map Grid.ofRows
theorem box27686_9_gram251_run0_eq : (box27686_9_gram250_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_9_gram251_run0 := by decide +kernel

theorem box27686_9_gram251_run : box27686_9_gram250_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_9_gram251_run0 :=
  box27686_9_gram251_run0_eq

def box27686_9_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram251_run0 0 0 3 7 (-11003575320874) false).map Grid.toRows)
def box27686_9_gram251_left : Option (Grid 12) := box27686_9_gram251_leftRows.map Grid.ofRows
theorem box27686_9_gram251_left_eq : splitChild? row27686Orientation.signs box27686_9_gram251_run0 0 0 3 7 (-11003575320874) false = box27686_9_gram251_left := by decide +kernel

def box27686_9_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram251_run0 0 0 3 7 (-11003575320874) true).map Grid.toRows)
def box27686_9_gram251_right : Option (Grid 12) := box27686_9_gram251_rightRows.map Grid.ofRows
theorem box27686_9_gram251_right_eq : splitChild? row27686Orientation.signs box27686_9_gram251_run0 0 0 3 7 (-11003575320874) true = box27686_9_gram251_right := by decide +kernel

theorem box27686_9_gram289_run : box27686_9_gram251_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram251_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram251_right

def box27686_9_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram251_right 0 0 1 7 (-88640651402745) false).map Grid.toRows)
def box27686_9_gram289_left : Option (Grid 12) := box27686_9_gram289_leftRows.map Grid.ofRows
theorem box27686_9_gram289_left_eq : splitChild? row27686Orientation.signs box27686_9_gram251_right 0 0 1 7 (-88640651402745) false = box27686_9_gram289_left := by decide +kernel

def box27686_9_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram251_right 0 0 1 7 (-88640651402745) true).map Grid.toRows)
def box27686_9_gram289_right : Option (Grid 12) := box27686_9_gram289_rightRows.map Grid.ofRows
theorem box27686_9_gram289_right_eq : splitChild? row27686Orientation.signs box27686_9_gram251_right 0 0 1 7 (-88640651402745) true = box27686_9_gram289_right := by decide +kernel

def box27686_9_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram289_right.bind (run row27686Orientation.signs 7 0x9541327092304375a47154717031))).map Grid.toRows)
def box27686_9_gram313_run0 : Option (Grid 12) := box27686_9_gram313_run0Rows.map Grid.ofRows
theorem box27686_9_gram313_run0_eq : (box27686_9_gram289_right.bind (run row27686Orientation.signs 7 0x9541327092304375a47154717031)) = box27686_9_gram313_run0 := by decide +kernel

theorem box27686_9_gram313_run : box27686_9_gram289_right.bind (run row27686Orientation.signs 7 0x9541327092304375a47154717031) = box27686_9_gram313_run0 :=
  box27686_9_gram313_run0_eq

def box27686_9_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram313_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
def box27686_9_gram313_left : Option (Grid 12) := box27686_9_gram313_leftRows.map Grid.ofRows
theorem box27686_9_gram313_left_eq : splitChild? row27686Orientation.signs box27686_9_gram313_run0 0 0 1 10 (135438415910916) false = box27686_9_gram313_left := by decide +kernel

def box27686_9_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram313_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
def box27686_9_gram313_right : Option (Grid 12) := box27686_9_gram313_rightRows.map Grid.ofRows
theorem box27686_9_gram313_right_eq : splitChild? row27686Orientation.signs box27686_9_gram313_run0 0 0 1 10 (135438415910916) true = box27686_9_gram313_right := by decide +kernel

theorem box27686_9_gram366_run : box27686_9_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram0_right

def box27686_9_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram0_right 0 0 3 7 (109351223564710) false).map Grid.toRows)
def box27686_9_gram366_left : Option (Grid 12) := box27686_9_gram366_leftRows.map Grid.ofRows
theorem box27686_9_gram366_left_eq : splitChild? row27686Orientation.signs box27686_9_gram0_right 0 0 3 7 (109351223564710) false = box27686_9_gram366_left := by decide +kernel

def box27686_9_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram0_right 0 0 3 7 (109351223564710) true).map Grid.toRows)
def box27686_9_gram366_right : Option (Grid 12) := box27686_9_gram366_rightRows.map Grid.ofRows
theorem box27686_9_gram366_right_eq : splitChild? row27686Orientation.signs box27686_9_gram0_right 0 0 3 7 (109351223564710) true = box27686_9_gram366_right := by decide +kernel

theorem box27686_9_gram367_run : box27686_9_gram366_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram366_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram366_left

def box27686_9_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram366_left 0 0 1 7 (-112039533656831) false).map Grid.toRows)
def box27686_9_gram367_left : Option (Grid 12) := box27686_9_gram367_leftRows.map Grid.ofRows
theorem box27686_9_gram367_left_eq : splitChild? row27686Orientation.signs box27686_9_gram366_left 0 0 1 7 (-112039533656831) false = box27686_9_gram367_left := by decide +kernel

def box27686_9_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram366_left 0 0 1 7 (-112039533656831) true).map Grid.toRows)
def box27686_9_gram367_right : Option (Grid 12) := box27686_9_gram367_rightRows.map Grid.ofRows
theorem box27686_9_gram367_right_eq : splitChild? row27686Orientation.signs box27686_9_gram366_left 0 0 1 7 (-112039533656831) true = box27686_9_gram367_right := by decide +kernel

def box27686_9_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram367_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_9_gram368_run0 : Option (Grid 12) := box27686_9_gram368_run0Rows.map Grid.ofRows
theorem box27686_9_gram368_run0_eq : (box27686_9_gram367_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_9_gram368_run0 := by decide +kernel

theorem box27686_9_gram368_run : box27686_9_gram367_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_9_gram368_run0 :=
  box27686_9_gram368_run0_eq

def box27686_9_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram368_run0 0 0 1 10 (112039533656830) false).map Grid.toRows)
def box27686_9_gram368_left : Option (Grid 12) := box27686_9_gram368_leftRows.map Grid.ofRows
theorem box27686_9_gram368_left_eq : splitChild? row27686Orientation.signs box27686_9_gram368_run0 0 0 1 10 (112039533656830) false = box27686_9_gram368_left := by decide +kernel

def box27686_9_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram368_run0 0 0 1 10 (112039533656830) true).map Grid.toRows)
def box27686_9_gram368_right : Option (Grid 12) := box27686_9_gram368_rightRows.map Grid.ofRows
theorem box27686_9_gram368_right_eq : splitChild? row27686Orientation.signs box27686_9_gram368_run0 0 0 1 10 (112039533656830) true = box27686_9_gram368_right := by decide +kernel

theorem box27686_9_gram453_run : box27686_9_gram367_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram367_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram367_right

def box27686_9_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram367_right 0 0 1 10 (112039533656830) false).map Grid.toRows)
def box27686_9_gram453_left : Option (Grid 12) := box27686_9_gram453_leftRows.map Grid.ofRows
theorem box27686_9_gram453_left_eq : splitChild? row27686Orientation.signs box27686_9_gram367_right 0 0 1 10 (112039533656830) false = box27686_9_gram453_left := by decide +kernel

def box27686_9_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram367_right 0 0 1 10 (112039533656830) true).map Grid.toRows)
def box27686_9_gram453_right : Option (Grid 12) := box27686_9_gram453_rightRows.map Grid.ofRows
theorem box27686_9_gram453_right_eq : splitChild? row27686Orientation.signs box27686_9_gram367_right 0 0 1 10 (112039533656830) true = box27686_9_gram453_right := by decide +kernel

theorem box27686_9_gram454_run : box27686_9_gram453_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram453_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram453_left

def box27686_9_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram453_left 0 0 3 7 (61209304010476) false).map Grid.toRows)
def box27686_9_gram454_left : Option (Grid 12) := box27686_9_gram454_leftRows.map Grid.ofRows
theorem box27686_9_gram454_left_eq : splitChild? row27686Orientation.signs box27686_9_gram453_left 0 0 3 7 (61209304010476) false = box27686_9_gram454_left := by decide +kernel

def box27686_9_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram453_left 0 0 3 7 (61209304010476) true).map Grid.toRows)
def box27686_9_gram454_right : Option (Grid 12) := box27686_9_gram454_rightRows.map Grid.ofRows
theorem box27686_9_gram454_right_eq : splitChild? row27686Orientation.signs box27686_9_gram453_left 0 0 3 7 (61209304010476) true = box27686_9_gram454_right := by decide +kernel

theorem box27686_9_gram455_run : box27686_9_gram454_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram454_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram454_left

def box27686_9_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram454_left 0 0 1 7 (-65241769148658) false).map Grid.toRows)
def box27686_9_gram455_left : Option (Grid 12) := box27686_9_gram455_leftRows.map Grid.ofRows
theorem box27686_9_gram455_left_eq : splitChild? row27686Orientation.signs box27686_9_gram454_left 0 0 1 7 (-65241769148658) false = box27686_9_gram455_left := by decide +kernel

def box27686_9_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram454_left 0 0 1 7 (-65241769148658) true).map Grid.toRows)
def box27686_9_gram455_right : Option (Grid 12) := box27686_9_gram455_rightRows.map Grid.ofRows
theorem box27686_9_gram455_right_eq : splitChild? row27686Orientation.signs box27686_9_gram454_left 0 0 1 7 (-65241769148658) true = box27686_9_gram455_right := by decide +kernel

theorem box27686_9_gram485_run : box27686_9_gram455_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram455_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram455_right

def box27686_9_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram455_right 0 0 1 10 (65241769148657) false).map Grid.toRows)
def box27686_9_gram485_left : Option (Grid 12) := box27686_9_gram485_leftRows.map Grid.ofRows
theorem box27686_9_gram485_left_eq : splitChild? row27686Orientation.signs box27686_9_gram455_right 0 0 1 10 (65241769148657) false = box27686_9_gram485_left := by decide +kernel

def box27686_9_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram455_right 0 0 1 10 (65241769148657) true).map Grid.toRows)
def box27686_9_gram485_right : Option (Grid 12) := box27686_9_gram485_rightRows.map Grid.ofRows
theorem box27686_9_gram485_right_eq : splitChild? row27686Orientation.signs box27686_9_gram455_right 0 0 1 10 (65241769148657) true = box27686_9_gram485_right := by decide +kernel

theorem box27686_9_gram499_run : box27686_9_gram485_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram485_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram485_right

def box27686_9_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram485_right 0 0 3 7 (37138344233359) false).map Grid.toRows)
def box27686_9_gram499_left : Option (Grid 12) := box27686_9_gram499_leftRows.map Grid.ofRows
theorem box27686_9_gram499_left_eq : splitChild? row27686Orientation.signs box27686_9_gram485_right 0 0 3 7 (37138344233359) false = box27686_9_gram499_left := by decide +kernel

def box27686_9_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram485_right 0 0 3 7 (37138344233359) true).map Grid.toRows)
def box27686_9_gram499_right : Option (Grid 12) := box27686_9_gram499_rightRows.map Grid.ofRows
theorem box27686_9_gram499_right_eq : splitChild? row27686Orientation.signs box27686_9_gram485_right 0 0 3 7 (37138344233359) true = box27686_9_gram499_right := by decide +kernel

theorem box27686_9_gram524_run : box27686_9_gram454_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram454_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram454_right

def box27686_9_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram454_right 0 0 1 7 (-65241769148658) false).map Grid.toRows)
def box27686_9_gram524_left : Option (Grid 12) := box27686_9_gram524_leftRows.map Grid.ofRows
theorem box27686_9_gram524_left_eq : splitChild? row27686Orientation.signs box27686_9_gram454_right 0 0 1 7 (-65241769148658) false = box27686_9_gram524_left := by decide +kernel

def box27686_9_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram454_right 0 0 1 7 (-65241769148658) true).map Grid.toRows)
def box27686_9_gram524_right : Option (Grid 12) := box27686_9_gram524_rightRows.map Grid.ofRows
theorem box27686_9_gram524_right_eq : splitChild? row27686Orientation.signs box27686_9_gram454_right 0 0 1 7 (-65241769148658) true = box27686_9_gram524_right := by decide +kernel

theorem box27686_9_gram566_run : box27686_9_gram524_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram524_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram524_right

def box27686_9_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram524_right 0 0 1 10 (65241769148657) false).map Grid.toRows)
def box27686_9_gram566_left : Option (Grid 12) := box27686_9_gram566_leftRows.map Grid.ofRows
theorem box27686_9_gram566_left_eq : splitChild? row27686Orientation.signs box27686_9_gram524_right 0 0 1 10 (65241769148657) false = box27686_9_gram566_left := by decide +kernel

def box27686_9_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram524_right 0 0 1 10 (65241769148657) true).map Grid.toRows)
def box27686_9_gram566_right : Option (Grid 12) := box27686_9_gram566_rightRows.map Grid.ofRows
theorem box27686_9_gram566_right_eq : splitChild? row27686Orientation.signs box27686_9_gram524_right 0 0 1 10 (65241769148657) true = box27686_9_gram566_right := by decide +kernel

def box27686_9_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram566_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_9_gram567_run0 : Option (Grid 12) := box27686_9_gram567_run0Rows.map Grid.ofRows
theorem box27686_9_gram567_run0_eq : (box27686_9_gram566_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_9_gram567_run0 := by decide +kernel

theorem box27686_9_gram567_run : box27686_9_gram566_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_9_gram567_run0 :=
  box27686_9_gram567_run0_eq

def box27686_9_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram567_run0 0 0 3 7 (85280263787593) false).map Grid.toRows)
def box27686_9_gram567_left : Option (Grid 12) := box27686_9_gram567_leftRows.map Grid.ofRows
theorem box27686_9_gram567_left_eq : splitChild? row27686Orientation.signs box27686_9_gram567_run0 0 0 3 7 (85280263787593) false = box27686_9_gram567_left := by decide +kernel

def box27686_9_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram567_run0 0 0 3 7 (85280263787593) true).map Grid.toRows)
def box27686_9_gram567_right : Option (Grid 12) := box27686_9_gram567_rightRows.map Grid.ofRows
theorem box27686_9_gram567_right_eq : splitChild? row27686Orientation.signs box27686_9_gram567_run0 0 0 3 7 (85280263787593) true = box27686_9_gram567_right := by decide +kernel

theorem box27686_9_gram608_run : box27686_9_gram566_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram566_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram566_right

def box27686_9_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram566_right 0 0 3 7 (85280263787593) false).map Grid.toRows)
def box27686_9_gram608_left : Option (Grid 12) := box27686_9_gram608_leftRows.map Grid.ofRows
theorem box27686_9_gram608_left_eq : splitChild? row27686Orientation.signs box27686_9_gram566_right 0 0 3 7 (85280263787593) false = box27686_9_gram608_left := by decide +kernel

def box27686_9_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram566_right 0 0 3 7 (85280263787593) true).map Grid.toRows)
def box27686_9_gram608_right : Option (Grid 12) := box27686_9_gram608_rightRows.map Grid.ofRows
theorem box27686_9_gram608_right_eq : splitChild? row27686Orientation.signs box27686_9_gram566_right 0 0 3 7 (85280263787593) true = box27686_9_gram608_right := by decide +kernel

theorem box27686_9_gram609_run : box27686_9_gram608_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram608_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram608_left

def box27686_9_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram608_left 0 0 1 7 (-41842886894571) false).map Grid.toRows)
def box27686_9_gram609_left : Option (Grid 12) := box27686_9_gram609_leftRows.map Grid.ofRows
theorem box27686_9_gram609_left_eq : splitChild? row27686Orientation.signs box27686_9_gram608_left 0 0 1 7 (-41842886894571) false = box27686_9_gram609_left := by decide +kernel

def box27686_9_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram608_left 0 0 1 7 (-41842886894571) true).map Grid.toRows)
def box27686_9_gram609_right : Option (Grid 12) := box27686_9_gram609_rightRows.map Grid.ofRows
theorem box27686_9_gram609_right_eq : splitChild? row27686Orientation.signs box27686_9_gram608_left 0 0 1 7 (-41842886894571) true = box27686_9_gram609_right := by decide +kernel

theorem box27686_9_gram634_run : box27686_9_gram608_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram608_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram608_right

def box27686_9_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram608_right 0 0 1 7 (-41842886894571) false).map Grid.toRows)
def box27686_9_gram634_left : Option (Grid 12) := box27686_9_gram634_leftRows.map Grid.ofRows
theorem box27686_9_gram634_left_eq : splitChild? row27686Orientation.signs box27686_9_gram608_right 0 0 1 7 (-41842886894571) false = box27686_9_gram634_left := by decide +kernel

def box27686_9_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram608_right 0 0 1 7 (-41842886894571) true).map Grid.toRows)
def box27686_9_gram634_right : Option (Grid 12) := box27686_9_gram634_rightRows.map Grid.ofRows
theorem box27686_9_gram634_right_eq : splitChild? row27686Orientation.signs box27686_9_gram608_right 0 0 1 7 (-41842886894571) true = box27686_9_gram634_right := by decide +kernel

theorem box27686_9_gram640_run : box27686_9_gram634_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram634_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram634_right

def box27686_9_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram634_right 0 0 1 10 (88640651402743) false).map Grid.toRows)
def box27686_9_gram640_left : Option (Grid 12) := box27686_9_gram640_leftRows.map Grid.ofRows
theorem box27686_9_gram640_left_eq : splitChild? row27686Orientation.signs box27686_9_gram634_right 0 0 1 10 (88640651402743) false = box27686_9_gram640_left := by decide +kernel

def box27686_9_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram634_right 0 0 1 10 (88640651402743) true).map Grid.toRows)
def box27686_9_gram640_right : Option (Grid 12) := box27686_9_gram640_rightRows.map Grid.ofRows
theorem box27686_9_gram640_right_eq : splitChild? row27686Orientation.signs box27686_9_gram634_right 0 0 1 10 (88640651402743) true = box27686_9_gram640_right := by decide +kernel

theorem box27686_9_gram662_run : box27686_9_gram640_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram640_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram640_right

def box27686_9_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram640_right 0 0 3 7 (97315743676151) false).map Grid.toRows)
def box27686_9_gram662_left : Option (Grid 12) := box27686_9_gram662_leftRows.map Grid.ofRows
theorem box27686_9_gram662_left_eq : splitChild? row27686Orientation.signs box27686_9_gram640_right 0 0 3 7 (97315743676151) false = box27686_9_gram662_left := by decide +kernel

def box27686_9_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram640_right 0 0 3 7 (97315743676151) true).map Grid.toRows)
def box27686_9_gram662_right : Option (Grid 12) := box27686_9_gram662_rightRows.map Grid.ofRows
theorem box27686_9_gram662_right_eq : splitChild? row27686Orientation.signs box27686_9_gram640_right 0 0 3 7 (97315743676151) true = box27686_9_gram662_right := by decide +kernel

theorem box27686_9_gram685_run : box27686_9_gram453_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram453_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram453_right

def box27686_9_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram453_right 0 0 3 7 (61209304010476) false).map Grid.toRows)
def box27686_9_gram685_left : Option (Grid 12) := box27686_9_gram685_leftRows.map Grid.ofRows
theorem box27686_9_gram685_left_eq : splitChild? row27686Orientation.signs box27686_9_gram453_right 0 0 3 7 (61209304010476) false = box27686_9_gram685_left := by decide +kernel

def box27686_9_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram453_right 0 0 3 7 (61209304010476) true).map Grid.toRows)
def box27686_9_gram685_right : Option (Grid 12) := box27686_9_gram685_rightRows.map Grid.ofRows
theorem box27686_9_gram685_right_eq : splitChild? row27686Orientation.signs box27686_9_gram453_right 0 0 3 7 (61209304010476) true = box27686_9_gram685_right := by decide +kernel

theorem box27686_9_gram686_run : box27686_9_gram685_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram685_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram685_left

def box27686_9_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram685_left 0 0 1 7 (-65241769148658) false).map Grid.toRows)
def box27686_9_gram686_left : Option (Grid 12) := box27686_9_gram686_leftRows.map Grid.ofRows
theorem box27686_9_gram686_left_eq : splitChild? row27686Orientation.signs box27686_9_gram685_left 0 0 1 7 (-65241769148658) false = box27686_9_gram686_left := by decide +kernel

def box27686_9_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram685_left 0 0 1 7 (-65241769148658) true).map Grid.toRows)
def box27686_9_gram686_right : Option (Grid 12) := box27686_9_gram686_rightRows.map Grid.ofRows
theorem box27686_9_gram686_right_eq : splitChild? row27686Orientation.signs box27686_9_gram685_left 0 0 1 7 (-65241769148658) true = box27686_9_gram686_right := by decide +kernel

theorem box27686_9_gram687_run : box27686_9_gram686_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram686_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram686_left

def box27686_9_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram686_left 0 0 1 10 (158837298165003) false).map Grid.toRows)
def box27686_9_gram687_left : Option (Grid 12) := box27686_9_gram687_leftRows.map Grid.ofRows
theorem box27686_9_gram687_left_eq : splitChild? row27686Orientation.signs box27686_9_gram686_left 0 0 1 10 (158837298165003) false = box27686_9_gram687_left := by decide +kernel

def box27686_9_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram686_left 0 0 1 10 (158837298165003) true).map Grid.toRows)
def box27686_9_gram687_right : Option (Grid 12) := box27686_9_gram687_rightRows.map Grid.ofRows
theorem box27686_9_gram687_right_eq : splitChild? row27686Orientation.signs box27686_9_gram686_left 0 0 1 10 (158837298165003) true = box27686_9_gram687_right := by decide +kernel

def box27686_9_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram687_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_9_gram688_run0 : Option (Grid 12) := box27686_9_gram688_run0Rows.map Grid.ofRows
theorem box27686_9_gram688_run0_eq : (box27686_9_gram687_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_9_gram688_run0 := by decide +kernel

theorem box27686_9_gram688_run : box27686_9_gram687_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_9_gram688_run0 :=
  box27686_9_gram688_run0_eq

def box27686_9_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram688_run0 0 0 3 7 (37138344233359) false).map Grid.toRows)
def box27686_9_gram688_left : Option (Grid 12) := box27686_9_gram688_leftRows.map Grid.ofRows
theorem box27686_9_gram688_left_eq : splitChild? row27686Orientation.signs box27686_9_gram688_run0 0 0 3 7 (37138344233359) false = box27686_9_gram688_left := by decide +kernel

def box27686_9_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram688_run0 0 0 3 7 (37138344233359) true).map Grid.toRows)
def box27686_9_gram688_right : Option (Grid 12) := box27686_9_gram688_rightRows.map Grid.ofRows
theorem box27686_9_gram688_right_eq : splitChild? row27686Orientation.signs box27686_9_gram688_run0 0 0 3 7 (37138344233359) true = box27686_9_gram688_right := by decide +kernel

theorem box27686_9_gram689_run : box27686_9_gram688_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram688_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram688_left

def box27686_9_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram688_left 0 0 1 7 (-88640651402745) false).map Grid.toRows)
def box27686_9_gram689_left : Option (Grid 12) := box27686_9_gram689_leftRows.map Grid.ofRows
theorem box27686_9_gram689_left_eq : splitChild? row27686Orientation.signs box27686_9_gram688_left 0 0 1 7 (-88640651402745) false = box27686_9_gram689_left := by decide +kernel

def box27686_9_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram688_left 0 0 1 7 (-88640651402745) true).map Grid.toRows)
def box27686_9_gram689_right : Option (Grid 12) := box27686_9_gram689_rightRows.map Grid.ofRows
theorem box27686_9_gram689_right_eq : splitChild? row27686Orientation.signs box27686_9_gram688_left 0 0 1 7 (-88640651402745) true = box27686_9_gram689_right := by decide +kernel

theorem box27686_9_gram732_run : box27686_9_gram688_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram688_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram688_right

def box27686_9_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram688_right 0 0 1 7 (-88640651402745) false).map Grid.toRows)
def box27686_9_gram732_left : Option (Grid 12) := box27686_9_gram732_leftRows.map Grid.ofRows
theorem box27686_9_gram732_left_eq : splitChild? row27686Orientation.signs box27686_9_gram688_right 0 0 1 7 (-88640651402745) false = box27686_9_gram732_left := by decide +kernel

def box27686_9_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram688_right 0 0 1 7 (-88640651402745) true).map Grid.toRows)
def box27686_9_gram732_right : Option (Grid 12) := box27686_9_gram732_rightRows.map Grid.ofRows
theorem box27686_9_gram732_right_eq : splitChild? row27686Orientation.signs box27686_9_gram688_right 0 0 1 7 (-88640651402745) true = box27686_9_gram732_right := by decide +kernel

def box27686_9_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram687_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_9_gram767_run0 : Option (Grid 12) := box27686_9_gram767_run0Rows.map Grid.ofRows
theorem box27686_9_gram767_run0_eq : (box27686_9_gram687_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_9_gram767_run0 := by decide +kernel

theorem box27686_9_gram767_run : box27686_9_gram687_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_9_gram767_run0 :=
  box27686_9_gram767_run0_eq

def box27686_9_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram767_run0 0 0 3 7 (37138344233359) false).map Grid.toRows)
def box27686_9_gram767_left : Option (Grid 12) := box27686_9_gram767_leftRows.map Grid.ofRows
theorem box27686_9_gram767_left_eq : splitChild? row27686Orientation.signs box27686_9_gram767_run0 0 0 3 7 (37138344233359) false = box27686_9_gram767_left := by decide +kernel

def box27686_9_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram767_run0 0 0 3 7 (37138344233359) true).map Grid.toRows)
def box27686_9_gram767_right : Option (Grid 12) := box27686_9_gram767_rightRows.map Grid.ofRows
theorem box27686_9_gram767_right_eq : splitChild? row27686Orientation.signs box27686_9_gram767_run0 0 0 3 7 (37138344233359) true = box27686_9_gram767_right := by decide +kernel

def box27686_9_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram767_left.bind (run row27686Orientation.signs 2 0x437575a3))).map Grid.toRows)
def box27686_9_gram768_run0 : Option (Grid 12) := box27686_9_gram768_run0Rows.map Grid.ofRows
theorem box27686_9_gram768_run0_eq : (box27686_9_gram767_left.bind (run row27686Orientation.signs 2 0x437575a3)) = box27686_9_gram768_run0 := by decide +kernel

theorem box27686_9_gram768_run : box27686_9_gram767_left.bind (run row27686Orientation.signs 2 0x437575a3) = box27686_9_gram768_run0 :=
  box27686_9_gram768_run0_eq

def box27686_9_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram768_run0 0 0 1 10 (182236180419090) false).map Grid.toRows)
def box27686_9_gram768_left : Option (Grid 12) := box27686_9_gram768_leftRows.map Grid.ofRows
theorem box27686_9_gram768_left_eq : splitChild? row27686Orientation.signs box27686_9_gram768_run0 0 0 1 10 (182236180419090) false = box27686_9_gram768_left := by decide +kernel

def box27686_9_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram768_run0 0 0 1 10 (182236180419090) true).map Grid.toRows)
def box27686_9_gram768_right : Option (Grid 12) := box27686_9_gram768_rightRows.map Grid.ofRows
theorem box27686_9_gram768_right_eq : splitChild? row27686Orientation.signs box27686_9_gram768_run0 0 0 1 10 (182236180419090) true = box27686_9_gram768_right := by decide +kernel

def box27686_9_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram768_left.bind (run row27686Orientation.signs 1 0xa931))).map Grid.toRows)
def box27686_9_gram769_run0 : Option (Grid 12) := box27686_9_gram769_run0Rows.map Grid.ofRows
theorem box27686_9_gram769_run0_eq : (box27686_9_gram768_left.bind (run row27686Orientation.signs 1 0xa931)) = box27686_9_gram769_run0 := by decide +kernel

theorem box27686_9_gram769_run : box27686_9_gram768_left.bind (run row27686Orientation.signs 1 0xa931) = box27686_9_gram769_run0 :=
  box27686_9_gram769_run0_eq

def box27686_9_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram769_run0 0 0 1 7 (-88640651402745) false).map Grid.toRows)
def box27686_9_gram769_left : Option (Grid 12) := box27686_9_gram769_leftRows.map Grid.ofRows
theorem box27686_9_gram769_left_eq : splitChild? row27686Orientation.signs box27686_9_gram769_run0 0 0 1 7 (-88640651402745) false = box27686_9_gram769_left := by decide +kernel

def box27686_9_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram769_run0 0 0 1 7 (-88640651402745) true).map Grid.toRows)
def box27686_9_gram769_right : Option (Grid 12) := box27686_9_gram769_rightRows.map Grid.ofRows
theorem box27686_9_gram769_right_eq : splitChild? row27686Orientation.signs box27686_9_gram769_run0 0 0 1 7 (-88640651402745) true = box27686_9_gram769_right := by decide +kernel

theorem box27686_9_gram802_run : box27686_9_gram686_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram686_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram686_right

def box27686_9_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram686_right 0 0 1 10 (158837298165003) false).map Grid.toRows)
def box27686_9_gram802_left : Option (Grid 12) := box27686_9_gram802_leftRows.map Grid.ofRows
theorem box27686_9_gram802_left_eq : splitChild? row27686Orientation.signs box27686_9_gram686_right 0 0 1 10 (158837298165003) false = box27686_9_gram802_left := by decide +kernel

def box27686_9_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram686_right 0 0 1 10 (158837298165003) true).map Grid.toRows)
def box27686_9_gram802_right : Option (Grid 12) := box27686_9_gram802_rightRows.map Grid.ofRows
theorem box27686_9_gram802_right_eq : splitChild? row27686Orientation.signs box27686_9_gram686_right 0 0 1 10 (158837298165003) true = box27686_9_gram802_right := by decide +kernel

def box27686_9_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram802_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_9_gram803_run0 : Option (Grid 12) := box27686_9_gram803_run0Rows.map Grid.ofRows
theorem box27686_9_gram803_run0_eq : (box27686_9_gram802_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_9_gram803_run0 := by decide +kernel

theorem box27686_9_gram803_run : box27686_9_gram802_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_9_gram803_run0 :=
  box27686_9_gram803_run0_eq

def box27686_9_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram803_run0 0 0 3 7 (37138344233359) false).map Grid.toRows)
def box27686_9_gram803_left : Option (Grid 12) := box27686_9_gram803_leftRows.map Grid.ofRows
theorem box27686_9_gram803_left_eq : splitChild? row27686Orientation.signs box27686_9_gram803_run0 0 0 3 7 (37138344233359) false = box27686_9_gram803_left := by decide +kernel

def box27686_9_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram803_run0 0 0 3 7 (37138344233359) true).map Grid.toRows)
def box27686_9_gram803_right : Option (Grid 12) := box27686_9_gram803_rightRows.map Grid.ofRows
theorem box27686_9_gram803_right_eq : splitChild? row27686Orientation.signs box27686_9_gram803_run0 0 0 3 7 (37138344233359) true = box27686_9_gram803_right := by decide +kernel

def box27686_9_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram803_right.bind (run row27686Orientation.signs 1 0x2130))).map Grid.toRows)
def box27686_9_gram821_run0 : Option (Grid 12) := box27686_9_gram821_run0Rows.map Grid.ofRows
theorem box27686_9_gram821_run0_eq : (box27686_9_gram803_right.bind (run row27686Orientation.signs 1 0x2130)) = box27686_9_gram821_run0 := by decide +kernel

theorem box27686_9_gram821_run : box27686_9_gram803_right.bind (run row27686Orientation.signs 1 0x2130) = box27686_9_gram821_run0 :=
  box27686_9_gram821_run0_eq

def box27686_9_gram821_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram821_run0 0 0 1 7 (-41842886894571) false).map Grid.toRows)
def box27686_9_gram821_left : Option (Grid 12) := box27686_9_gram821_leftRows.map Grid.ofRows
theorem box27686_9_gram821_left_eq : splitChild? row27686Orientation.signs box27686_9_gram821_run0 0 0 1 7 (-41842886894571) false = box27686_9_gram821_left := by decide +kernel

def box27686_9_gram821_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram821_run0 0 0 1 7 (-41842886894571) true).map Grid.toRows)
def box27686_9_gram821_right : Option (Grid 12) := box27686_9_gram821_rightRows.map Grid.ofRows
theorem box27686_9_gram821_right_eq : splitChild? row27686Orientation.signs box27686_9_gram821_run0 0 0 1 7 (-41842886894571) true = box27686_9_gram821_right := by decide +kernel

def box27686_9_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram821_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
def box27686_9_gram822_run0 : Option (Grid 12) := box27686_9_gram822_run0Rows.map Grid.ofRows
theorem box27686_9_gram822_run0_eq : (box27686_9_gram821_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_9_gram822_run0 := by decide +kernel

theorem box27686_9_gram822_run : box27686_9_gram821_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_9_gram822_run0 :=
  box27686_9_gram822_run0_eq

def box27686_9_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram822_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
def box27686_9_gram822_left : Option (Grid 12) := box27686_9_gram822_leftRows.map Grid.ofRows
theorem box27686_9_gram822_left_eq : splitChild? row27686Orientation.signs box27686_9_gram822_run0 0 0 1 10 (135438415910916) false = box27686_9_gram822_left := by decide +kernel

def box27686_9_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram822_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
def box27686_9_gram822_right : Option (Grid 12) := box27686_9_gram822_rightRows.map Grid.ofRows
theorem box27686_9_gram822_right_eq : splitChild? row27686Orientation.signs box27686_9_gram822_run0 0 0 1 10 (135438415910916) true = box27686_9_gram822_right := by decide +kernel

theorem box27686_9_gram869_run : box27686_9_gram685_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram685_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram685_right

def box27686_9_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram685_right 0 0 1 7 (-65241769148658) false).map Grid.toRows)
def box27686_9_gram869_left : Option (Grid 12) := box27686_9_gram869_leftRows.map Grid.ofRows
theorem box27686_9_gram869_left_eq : splitChild? row27686Orientation.signs box27686_9_gram685_right 0 0 1 7 (-65241769148658) false = box27686_9_gram869_left := by decide +kernel

def box27686_9_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram685_right 0 0 1 7 (-65241769148658) true).map Grid.toRows)
def box27686_9_gram869_right : Option (Grid 12) := box27686_9_gram869_rightRows.map Grid.ofRows
theorem box27686_9_gram869_right_eq : splitChild? row27686Orientation.signs box27686_9_gram685_right 0 0 1 7 (-65241769148658) true = box27686_9_gram869_right := by decide +kernel

theorem box27686_9_gram870_run : box27686_9_gram869_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram869_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram869_left

def box27686_9_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram869_left 0 0 1 10 (158837298165003) false).map Grid.toRows)
def box27686_9_gram870_left : Option (Grid 12) := box27686_9_gram870_leftRows.map Grid.ofRows
theorem box27686_9_gram870_left_eq : splitChild? row27686Orientation.signs box27686_9_gram869_left 0 0 1 10 (158837298165003) false = box27686_9_gram870_left := by decide +kernel

def box27686_9_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram869_left 0 0 1 10 (158837298165003) true).map Grid.toRows)
def box27686_9_gram870_right : Option (Grid 12) := box27686_9_gram870_rightRows.map Grid.ofRows
theorem box27686_9_gram870_right_eq : splitChild? row27686Orientation.signs box27686_9_gram869_left 0 0 1 10 (158837298165003) true = box27686_9_gram870_right := by decide +kernel

def box27686_9_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram870_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_9_gram871_run0 : Option (Grid 12) := box27686_9_gram871_run0Rows.map Grid.ofRows
theorem box27686_9_gram871_run0_eq : (box27686_9_gram870_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_9_gram871_run0 := by decide +kernel

theorem box27686_9_gram871_run : box27686_9_gram870_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_9_gram871_run0 :=
  box27686_9_gram871_run0_eq

def box27686_9_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram871_run0 0 0 3 7 (85280263787593) false).map Grid.toRows)
def box27686_9_gram871_left : Option (Grid 12) := box27686_9_gram871_leftRows.map Grid.ofRows
theorem box27686_9_gram871_left_eq : splitChild? row27686Orientation.signs box27686_9_gram871_run0 0 0 3 7 (85280263787593) false = box27686_9_gram871_left := by decide +kernel

def box27686_9_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram871_run0 0 0 3 7 (85280263787593) true).map Grid.toRows)
def box27686_9_gram871_right : Option (Grid 12) := box27686_9_gram871_rightRows.map Grid.ofRows
theorem box27686_9_gram871_right_eq : splitChild? row27686Orientation.signs box27686_9_gram871_run0 0 0 3 7 (85280263787593) true = box27686_9_gram871_right := by decide +kernel

theorem box27686_9_gram925_run : box27686_9_gram869_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram869_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram869_right

def box27686_9_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram869_right 0 0 1 10 (158837298165003) false).map Grid.toRows)
def box27686_9_gram925_left : Option (Grid 12) := box27686_9_gram925_leftRows.map Grid.ofRows
theorem box27686_9_gram925_left_eq : splitChild? row27686Orientation.signs box27686_9_gram869_right 0 0 1 10 (158837298165003) false = box27686_9_gram925_left := by decide +kernel

def box27686_9_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram869_right 0 0 1 10 (158837298165003) true).map Grid.toRows)
def box27686_9_gram925_right : Option (Grid 12) := box27686_9_gram925_rightRows.map Grid.ofRows
theorem box27686_9_gram925_right_eq : splitChild? row27686Orientation.signs box27686_9_gram869_right 0 0 1 10 (158837298165003) true = box27686_9_gram925_right := by decide +kernel

theorem box27686_9_gram926_run : box27686_9_gram925_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram925_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram925_left

def box27686_9_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram925_left 0 0 3 7 (85280263787593) false).map Grid.toRows)
def box27686_9_gram926_left : Option (Grid 12) := box27686_9_gram926_leftRows.map Grid.ofRows
theorem box27686_9_gram926_left_eq : splitChild? row27686Orientation.signs box27686_9_gram925_left 0 0 3 7 (85280263787593) false = box27686_9_gram926_left := by decide +kernel

def box27686_9_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram925_left 0 0 3 7 (85280263787593) true).map Grid.toRows)
def box27686_9_gram926_right : Option (Grid 12) := box27686_9_gram926_rightRows.map Grid.ofRows
theorem box27686_9_gram926_right_eq : splitChild? row27686Orientation.signs box27686_9_gram925_left 0 0 3 7 (85280263787593) true = box27686_9_gram926_right := by decide +kernel

theorem box27686_9_gram927_run : box27686_9_gram926_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram926_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram926_left

def box27686_9_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram926_left 0 0 1 7 (-41842886894571) false).map Grid.toRows)
def box27686_9_gram927_left : Option (Grid 12) := box27686_9_gram927_leftRows.map Grid.ofRows
theorem box27686_9_gram927_left_eq : splitChild? row27686Orientation.signs box27686_9_gram926_left 0 0 1 7 (-41842886894571) false = box27686_9_gram927_left := by decide +kernel

def box27686_9_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram926_left 0 0 1 7 (-41842886894571) true).map Grid.toRows)
def box27686_9_gram927_right : Option (Grid 12) := box27686_9_gram927_rightRows.map Grid.ofRows
theorem box27686_9_gram927_right_eq : splitChild? row27686Orientation.signs box27686_9_gram926_left 0 0 1 7 (-41842886894571) true = box27686_9_gram927_right := by decide +kernel

def box27686_9_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram927_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_9_gram928_run0 : Option (Grid 12) := box27686_9_gram928_run0Rows.map Grid.ofRows
theorem box27686_9_gram928_run0_eq : (box27686_9_gram927_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_9_gram928_run0 := by decide +kernel

theorem box27686_9_gram928_run : box27686_9_gram927_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_9_gram928_run0 :=
  box27686_9_gram928_run0_eq

def box27686_9_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram928_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
def box27686_9_gram928_left : Option (Grid 12) := box27686_9_gram928_leftRows.map Grid.ofRows
theorem box27686_9_gram928_left_eq : splitChild? row27686Orientation.signs box27686_9_gram928_run0 0 0 1 10 (135438415910916) false = box27686_9_gram928_left := by decide +kernel

def box27686_9_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram928_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
def box27686_9_gram928_right : Option (Grid 12) := box27686_9_gram928_rightRows.map Grid.ofRows
theorem box27686_9_gram928_right_eq : splitChild? row27686Orientation.signs box27686_9_gram928_run0 0 0 1 10 (135438415910916) true = box27686_9_gram928_right := by decide +kernel

def box27686_9_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram927_right.bind (run row27686Orientation.signs 3 0x213032707031))).map Grid.toRows)
def box27686_9_gram951_run0 : Option (Grid 12) := box27686_9_gram951_run0Rows.map Grid.ofRows
theorem box27686_9_gram951_run0_eq : (box27686_9_gram927_right.bind (run row27686Orientation.signs 3 0x213032707031)) = box27686_9_gram951_run0 := by decide +kernel

theorem box27686_9_gram951_run : box27686_9_gram927_right.bind (run row27686Orientation.signs 3 0x213032707031) = box27686_9_gram951_run0 :=
  box27686_9_gram951_run0_eq

def box27686_9_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram951_run0 0 0 1 10 (135438415910916) false).map Grid.toRows)
def box27686_9_gram951_left : Option (Grid 12) := box27686_9_gram951_leftRows.map Grid.ofRows
theorem box27686_9_gram951_left_eq : splitChild? row27686Orientation.signs box27686_9_gram951_run0 0 0 1 10 (135438415910916) false = box27686_9_gram951_left := by decide +kernel

def box27686_9_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram951_run0 0 0 1 10 (135438415910916) true).map Grid.toRows)
def box27686_9_gram951_right : Option (Grid 12) := box27686_9_gram951_rightRows.map Grid.ofRows
theorem box27686_9_gram951_right_eq : splitChild? row27686Orientation.signs box27686_9_gram951_run0 0 0 1 10 (135438415910916) true = box27686_9_gram951_right := by decide +kernel

theorem box27686_9_gram968_run : box27686_9_gram926_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram926_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram926_right

def box27686_9_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram926_right 0 0 1 7 (-41842886894571) false).map Grid.toRows)
def box27686_9_gram968_left : Option (Grid 12) := box27686_9_gram968_leftRows.map Grid.ofRows
theorem box27686_9_gram968_left_eq : splitChild? row27686Orientation.signs box27686_9_gram926_right 0 0 1 7 (-41842886894571) false = box27686_9_gram968_left := by decide +kernel

def box27686_9_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram926_right 0 0 1 7 (-41842886894571) true).map Grid.toRows)
def box27686_9_gram968_right : Option (Grid 12) := box27686_9_gram968_rightRows.map Grid.ofRows
theorem box27686_9_gram968_right_eq : splitChild? row27686Orientation.signs box27686_9_gram926_right 0 0 1 7 (-41842886894571) true = box27686_9_gram968_right := by decide +kernel

theorem box27686_9_gram1014_run : box27686_9_gram366_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram366_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram366_right

def box27686_9_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram366_right 0 0 1 10 (112039533656830) false).map Grid.toRows)
def box27686_9_gram1014_left : Option (Grid 12) := box27686_9_gram1014_leftRows.map Grid.ofRows
theorem box27686_9_gram1014_left_eq : splitChild? row27686Orientation.signs box27686_9_gram366_right 0 0 1 10 (112039533656830) false = box27686_9_gram1014_left := by decide +kernel

def box27686_9_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram366_right 0 0 1 10 (112039533656830) true).map Grid.toRows)
def box27686_9_gram1014_right : Option (Grid 12) := box27686_9_gram1014_rightRows.map Grid.ofRows
theorem box27686_9_gram1014_right_eq : splitChild? row27686Orientation.signs box27686_9_gram366_right 0 0 1 10 (112039533656830) true = box27686_9_gram1014_right := by decide +kernel

theorem box27686_9_gram1015_run : box27686_9_gram1014_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1014_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1014_left

def box27686_9_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1014_left 0 0 1 7 (-87832223020672) false).map Grid.toRows)
def box27686_9_gram1015_left : Option (Grid 12) := box27686_9_gram1015_leftRows.map Grid.ofRows
theorem box27686_9_gram1015_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1014_left 0 0 1 7 (-87832223020672) false = box27686_9_gram1015_left := by decide +kernel

def box27686_9_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1014_left 0 0 1 7 (-87832223020672) true).map Grid.toRows)
def box27686_9_gram1015_right : Option (Grid 12) := box27686_9_gram1015_rightRows.map Grid.ofRows
theorem box27686_9_gram1015_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1014_left 0 0 1 7 (-87832223020672) true = box27686_9_gram1015_right := by decide +kernel

theorem box27686_9_gram1017_run : box27686_9_gram1015_right.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1015_right :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1015_right

def box27686_9_gram1017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1015_right 0 0 3 7 (157493143118943) false).map Grid.toRows)
def box27686_9_gram1017_left : Option (Grid 12) := box27686_9_gram1017_leftRows.map Grid.ofRows
theorem box27686_9_gram1017_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1015_right 0 0 3 7 (157493143118943) false = box27686_9_gram1017_left := by decide +kernel

def box27686_9_gram1017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1015_right 0 0 3 7 (157493143118943) true).map Grid.toRows)
def box27686_9_gram1017_right : Option (Grid 12) := box27686_9_gram1017_rightRows.map Grid.ofRows
theorem box27686_9_gram1017_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1015_right 0 0 3 7 (157493143118943) true = box27686_9_gram1017_right := by decide +kernel

theorem box27686_9_gram1018_run : box27686_9_gram1017_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1017_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1017_left

def box27686_9_gram1018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1017_left 0 0 1 10 (65241769148657) false).map Grid.toRows)
def box27686_9_gram1018_left : Option (Grid 12) := box27686_9_gram1018_leftRows.map Grid.ofRows
theorem box27686_9_gram1018_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1017_left 0 0 1 10 (65241769148657) false = box27686_9_gram1018_left := by decide +kernel

def box27686_9_gram1018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1017_left 0 0 1 10 (65241769148657) true).map Grid.toRows)
def box27686_9_gram1018_right : Option (Grid 12) := box27686_9_gram1018_rightRows.map Grid.ofRows
theorem box27686_9_gram1018_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1017_left 0 0 1 10 (65241769148657) true = box27686_9_gram1018_right := by decide +kernel

def box27686_9_gram1030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1018_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_9_gram1030_run0 : Option (Grid 12) := box27686_9_gram1030_run0Rows.map Grid.ofRows
theorem box27686_9_gram1030_run0_eq : (box27686_9_gram1018_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_9_gram1030_run0 := by decide +kernel

theorem box27686_9_gram1030_run : box27686_9_gram1018_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_9_gram1030_run0 :=
  box27686_9_gram1030_run0_eq

def box27686_9_gram1030_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1030_run0 0 0 1 7 (-53138113830578) false).map Grid.toRows)
def box27686_9_gram1030_left : Option (Grid 12) := box27686_9_gram1030_leftRows.map Grid.ofRows
theorem box27686_9_gram1030_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1030_run0 0 0 1 7 (-53138113830578) false = box27686_9_gram1030_left := by decide +kernel

def box27686_9_gram1030_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1030_run0 0 0 1 7 (-53138113830578) true).map Grid.toRows)
def box27686_9_gram1030_right : Option (Grid 12) := box27686_9_gram1030_rightRows.map Grid.ofRows
theorem box27686_9_gram1030_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1030_run0 0 0 1 7 (-53138113830578) true = box27686_9_gram1030_right := by decide +kernel

def box27686_9_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram1030_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_9_gram1036_run0 : Option (Grid 12) := box27686_9_gram1036_run0Rows.map Grid.ofRows
theorem box27686_9_gram1036_run0_eq : (box27686_9_gram1030_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_9_gram1036_run0 := by decide +kernel

theorem box27686_9_gram1036_run : box27686_9_gram1030_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_9_gram1036_run0 :=
  box27686_9_gram1036_run0_eq

def box27686_9_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1036_run0 0 0 3 7 (133422183341826) false).map Grid.toRows)
def box27686_9_gram1036_left : Option (Grid 12) := box27686_9_gram1036_leftRows.map Grid.ofRows
theorem box27686_9_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1036_run0 0 0 3 7 (133422183341826) false = box27686_9_gram1036_left := by decide +kernel

def box27686_9_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1036_run0 0 0 3 7 (133422183341826) true).map Grid.toRows)
def box27686_9_gram1036_right : Option (Grid 12) := box27686_9_gram1036_rightRows.map Grid.ofRows
theorem box27686_9_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1036_run0 0 0 3 7 (133422183341826) true = box27686_9_gram1036_right := by decide +kernel

theorem box27686_9_gram1037_run : box27686_9_gram1036_left.bind (run row27686Orientation.signs 0 0x0) = box27686_9_gram1036_left :=
  run_from_zero row27686Orientation.signs 0 box27686_9_gram1036_left

def box27686_9_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1036_left 0 0 1 10 (88640651402743) false).map Grid.toRows)
def box27686_9_gram1037_left : Option (Grid 12) := box27686_9_gram1037_leftRows.map Grid.ofRows
theorem box27686_9_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_9_gram1036_left 0 0 1 10 (88640651402743) false = box27686_9_gram1037_left := by decide +kernel

def box27686_9_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram1036_left 0 0 1 10 (88640651402743) true).map Grid.toRows)
def box27686_9_gram1037_right : Option (Grid 12) := box27686_9_gram1037_rightRows.map Grid.ofRows
theorem box27686_9_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_9_gram1036_left 0 0 1 10 (88640651402743) true = box27686_9_gram1037_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
