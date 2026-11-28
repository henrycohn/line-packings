module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23791 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23791_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23791Pattern row23791Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box23791_13_start : Option (Grid 12) := box23791_13_startRows.map Grid.ofRows
theorem box23791_13_start_eq : (some (angleStart row23791Pattern row23791Cuts (208590549928640, 208959985835573))) = box23791_13_start := by decide +kernel

theorem box23791_13_gram0_run : box23791_13_start.bind (run row23791Orientation.signs 0 0x0) = box23791_13_start :=
  run_from_zero row23791Orientation.signs 0 box23791_13_start

def box23791_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_start 0 0 0 7 (126024018025536) false).map Grid.toRows)
def box23791_13_gram0_left : Option (Grid 12) := box23791_13_gram0_leftRows.map Grid.ofRows
theorem box23791_13_gram0_left_eq : splitChild? row23791Orientation.signs box23791_13_start 0 0 0 7 (126024018025536) false = box23791_13_gram0_left := by decide +kernel

def box23791_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_start 0 0 0 7 (126024018025536) true).map Grid.toRows)
def box23791_13_gram0_right : Option (Grid 12) := box23791_13_gram0_rightRows.map Grid.ofRows
theorem box23791_13_gram0_right_eq : splitChild? row23791Orientation.signs box23791_13_start 0 0 0 7 (126024018025536) true = box23791_13_gram0_right := by decide +kernel

def box23791_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_13_gram0_left.bind (run row23791Orientation.signs 1 0x2130))).map Grid.toRows)
def box23791_13_gram1_run0 : Option (Grid 12) := box23791_13_gram1_run0Rows.map Grid.ofRows
theorem box23791_13_gram1_run0_eq : (box23791_13_gram0_left.bind (run row23791Orientation.signs 1 0x2130)) = box23791_13_gram1_run0 := by decide +kernel

theorem box23791_13_gram1_run : box23791_13_gram0_left.bind (run row23791Orientation.signs 1 0x2130) = box23791_13_gram1_run0 :=
  box23791_13_gram1_run0_eq

def box23791_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram1_run0 0 0 0 7 (84556088522363) false).map Grid.toRows)
def box23791_13_gram1_left : Option (Grid 12) := box23791_13_gram1_leftRows.map Grid.ofRows
theorem box23791_13_gram1_left_eq : splitChild? row23791Orientation.signs box23791_13_gram1_run0 0 0 0 7 (84556088522363) false = box23791_13_gram1_left := by decide +kernel

def box23791_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram1_run0 0 0 0 7 (84556088522363) true).map Grid.toRows)
def box23791_13_gram1_right : Option (Grid 12) := box23791_13_gram1_rightRows.map Grid.ofRows
theorem box23791_13_gram1_right_eq : splitChild? row23791Orientation.signs box23791_13_gram1_run0 0 0 0 7 (84556088522363) true = box23791_13_gram1_right := by decide +kernel

theorem box23791_13_gram5_run : box23791_13_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_13_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_13_gram1_right

def box23791_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram1_right 0 0 1 2 (87798559141347) false).map Grid.toRows)
def box23791_13_gram5_left : Option (Grid 12) := box23791_13_gram5_leftRows.map Grid.ofRows
theorem box23791_13_gram5_left_eq : splitChild? row23791Orientation.signs box23791_13_gram1_right 0 0 1 2 (87798559141347) false = box23791_13_gram5_left := by decide +kernel

def box23791_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram1_right 0 0 1 2 (87798559141347) true).map Grid.toRows)
def box23791_13_gram5_right : Option (Grid 12) := box23791_13_gram5_rightRows.map Grid.ofRows
theorem box23791_13_gram5_right_eq : splitChild? row23791Orientation.signs box23791_13_gram1_right 0 0 1 2 (87798559141347) true = box23791_13_gram5_right := by decide +kernel

theorem box23791_13_gram36_run : box23791_13_gram0_right.bind (run row23791Orientation.signs 0 0x0) = box23791_13_gram0_right :=
  run_from_zero row23791Orientation.signs 0 box23791_13_gram0_right

def box23791_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram0_right 0 0 0 7 (167492001930554) false).map Grid.toRows)
def box23791_13_gram36_left : Option (Grid 12) := box23791_13_gram36_leftRows.map Grid.ofRows
theorem box23791_13_gram36_left_eq : splitChild? row23791Orientation.signs box23791_13_gram0_right 0 0 0 7 (167492001930554) false = box23791_13_gram36_left := by decide +kernel

def box23791_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram0_right 0 0 0 7 (167492001930554) true).map Grid.toRows)
def box23791_13_gram36_right : Option (Grid 12) := box23791_13_gram36_rightRows.map Grid.ofRows
theorem box23791_13_gram36_right_eq : splitChild? row23791Orientation.signs box23791_13_gram0_right 0 0 0 7 (167492001930554) true = box23791_13_gram36_right := by decide +kernel

theorem box23791_13_gram54_run : box23791_13_gram36_right.bind (run row23791Orientation.signs 0 0x0) = box23791_13_gram36_right :=
  run_from_zero row23791Orientation.signs 0 box23791_13_gram36_right

def box23791_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram36_right 0 0 1 2 (87798559141347) false).map Grid.toRows)
def box23791_13_gram54_left : Option (Grid 12) := box23791_13_gram54_leftRows.map Grid.ofRows
theorem box23791_13_gram54_left_eq : splitChild? row23791Orientation.signs box23791_13_gram36_right 0 0 1 2 (87798559141347) false = box23791_13_gram54_left := by decide +kernel

def box23791_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_13_gram36_right 0 0 1 2 (87798559141347) true).map Grid.toRows)
def box23791_13_gram54_right : Option (Grid 12) := box23791_13_gram54_rightRows.map Grid.ofRows
theorem box23791_13_gram54_right_eq : splitChild? row23791Orientation.signs box23791_13_gram36_right 0 0 1 2 (87798559141347) true = box23791_13_gram54_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
