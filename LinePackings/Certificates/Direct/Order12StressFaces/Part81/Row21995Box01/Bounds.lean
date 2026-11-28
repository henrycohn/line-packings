module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box21995_1_start : Option (Grid 12) := box21995_1_startRows.map Grid.ofRows
theorem box21995_1_start_eq : (some (angleStart row21995Pattern row21995Cuts (204157319045446, 204526754952379))) = box21995_1_start := by decide +kernel

def box21995_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_start.bind (run row21995Orientation.signs 10 0x8051502121303210718321303210738594602130))).map Grid.toRows)
def box21995_1_gram0_run0 : Option (Grid 12) := box21995_1_gram0_run0Rows.map Grid.ofRows
theorem box21995_1_gram0_run0_eq : (box21995_1_start.bind (run row21995Orientation.signs 10 0x8051502121303210718321303210738594602130)) = box21995_1_gram0_run0 := by decide +kernel

theorem box21995_1_gram0_run : box21995_1_start.bind (run row21995Orientation.signs 10 0x8051502121303210718321303210738594602130) = box21995_1_gram0_run0 :=
  box21995_1_gram0_run0_eq

def box21995_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram0_run0 0 0 1 11 (109603744591009) false).map Grid.toRows)
def box21995_1_gram0_left : Option (Grid 12) := box21995_1_gram0_leftRows.map Grid.ofRows
theorem box21995_1_gram0_left_eq : splitChild? row21995Orientation.signs box21995_1_gram0_run0 0 0 1 11 (109603744591009) false = box21995_1_gram0_left := by decide +kernel

def box21995_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram0_run0 0 0 1 11 (109603744591009) true).map Grid.toRows)
def box21995_1_gram0_right : Option (Grid 12) := box21995_1_gram0_rightRows.map Grid.ofRows
theorem box21995_1_gram0_right_eq : splitChild? row21995Orientation.signs box21995_1_gram0_run0 0 0 1 11 (109603744591009) true = box21995_1_gram0_right := by decide +kernel

def box21995_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram0_left.bind (run row21995Orientation.signs 18 0x502121303210718521537532321073857532213032102153213032102153213032102153))).map Grid.toRows)
def box21995_1_gram1_run0 : Option (Grid 12) := box21995_1_gram1_run0Rows.map Grid.ofRows
theorem box21995_1_gram1_run0_eq : (box21995_1_gram0_left.bind (run row21995Orientation.signs 18 0x502121303210718521537532321073857532213032102153213032102153213032102153)) = box21995_1_gram1_run0 := by decide +kernel

theorem box21995_1_gram1_run : box21995_1_gram0_left.bind (run row21995Orientation.signs 18 0x502121303210718521537532321073857532213032102153213032102153213032102153) = box21995_1_gram1_run0 :=
  box21995_1_gram1_run0_eq

def box21995_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram1_run0 0 0 1 11 (62142239410324) false).map Grid.toRows)
def box21995_1_gram1_left : Option (Grid 12) := box21995_1_gram1_leftRows.map Grid.ofRows
theorem box21995_1_gram1_left_eq : splitChild? row21995Orientation.signs box21995_1_gram1_run0 0 0 1 11 (62142239410324) false = box21995_1_gram1_left := by decide +kernel

def box21995_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram1_run0 0 0 1 11 (62142239410324) true).map Grid.toRows)
def box21995_1_gram1_right : Option (Grid 12) := box21995_1_gram1_rightRows.map Grid.ofRows
theorem box21995_1_gram1_right_eq : splitChild? row21995Orientation.signs box21995_1_gram1_run0 0 0 1 11 (62142239410324) true = box21995_1_gram1_right := by decide +kernel

theorem box21995_1_gram7_run : box21995_1_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_1_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_1_gram1_right

def box21995_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram1_right 0 0 0 5 (161330786046403) false).map Grid.toRows)
def box21995_1_gram7_left : Option (Grid 12) := box21995_1_gram7_leftRows.map Grid.ofRows
theorem box21995_1_gram7_left_eq : splitChild? row21995Orientation.signs box21995_1_gram1_right 0 0 0 5 (161330786046403) false = box21995_1_gram7_left := by decide +kernel

def box21995_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram1_right 0 0 0 5 (161330786046403) true).map Grid.toRows)
def box21995_1_gram7_right : Option (Grid 12) := box21995_1_gram7_rightRows.map Grid.ofRows
theorem box21995_1_gram7_right_eq : splitChild? row21995Orientation.signs box21995_1_gram1_right 0 0 0 5 (161330786046403) true = box21995_1_gram7_right := by decide +kernel

theorem box21995_1_gram9_run : box21995_1_gram7_right.bind (run row21995Orientation.signs 0 0x0) = box21995_1_gram7_right :=
  run_from_zero row21995Orientation.signs 0 box21995_1_gram7_right

def box21995_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram7_right 0 0 1 11 (85872992000666) false).map Grid.toRows)
def box21995_1_gram9_left : Option (Grid 12) := box21995_1_gram9_leftRows.map Grid.ofRows
theorem box21995_1_gram9_left_eq : splitChild? row21995Orientation.signs box21995_1_gram7_right 0 0 1 11 (85872992000666) false = box21995_1_gram9_left := by decide +kernel

def box21995_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram7_right 0 0 1 11 (85872992000666) true).map Grid.toRows)
def box21995_1_gram9_right : Option (Grid 12) := box21995_1_gram9_rightRows.map Grid.ofRows
theorem box21995_1_gram9_right_eq : splitChild? row21995Orientation.signs box21995_1_gram7_right 0 0 1 11 (85872992000666) true = box21995_1_gram9_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
