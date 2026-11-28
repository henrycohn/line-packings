module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27654_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27654Pattern row27654Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27654_15_start : Option (Grid 12) := box27654_15_startRows.map Grid.ofRows
theorem box27654_15_start_eq : (some (angleStart row27654Pattern row27654Cuts (209329421742506, 209698857649439))) = box27654_15_start := by decide +kernel

def box27654_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_start.bind (run row27654Orientation.signs 5 0xb5a27182a152a0528531))).map Grid.toRows)
def box27654_15_gram0_run0 : Option (Grid 12) := box27654_15_gram0_run0Rows.map Grid.ofRows
theorem box27654_15_gram0_run0_eq : (box27654_15_start.bind (run row27654Orientation.signs 5 0xb5a27182a152a0528531)) = box27654_15_gram0_run0 := by decide +kernel

theorem box27654_15_gram0_run : box27654_15_start.bind (run row27654Orientation.signs 5 0xb5a27182a152a0528531) = box27654_15_gram0_run0 :=
  box27654_15_gram0_run0_eq

def box27654_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram0_run0 0 0 0 7 (120901434100608) false).map Grid.toRows)
def box27654_15_gram0_left : Option (Grid 12) := box27654_15_gram0_leftRows.map Grid.ofRows
theorem box27654_15_gram0_left_eq : splitChild? row27654Orientation.signs box27654_15_gram0_run0 0 0 0 7 (120901434100608) false = box27654_15_gram0_left := by decide +kernel

def box27654_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram0_run0 0 0 0 7 (120901434100608) true).map Grid.toRows)
def box27654_15_gram0_right : Option (Grid 12) := box27654_15_gram0_rightRows.map Grid.ofRows
theorem box27654_15_gram0_right_eq : splitChild? row27654Orientation.signs box27654_15_gram0_run0 0 0 0 7 (120901434100608) true = box27654_15_gram0_right := by decide +kernel

def box27654_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram0_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
def box27654_15_gram1_run0 : Option (Grid 12) := box27654_15_gram1_run0Rows.map Grid.ofRows
theorem box27654_15_gram1_run0_eq : (box27654_15_gram0_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_15_gram1_run0 := by decide +kernel

theorem box27654_15_gram1_run : box27654_15_gram0_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_15_gram1_run0 :=
  box27654_15_gram1_run0_eq

def box27654_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram1_run0 0 0 1 7 (-95803758826657) false).map Grid.toRows)
def box27654_15_gram1_left : Option (Grid 12) := box27654_15_gram1_leftRows.map Grid.ofRows
theorem box27654_15_gram1_left_eq : splitChild? row27654Orientation.signs box27654_15_gram1_run0 0 0 1 7 (-95803758826657) false = box27654_15_gram1_left := by decide +kernel

def box27654_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram1_run0 0 0 1 7 (-95803758826657) true).map Grid.toRows)
def box27654_15_gram1_right : Option (Grid 12) := box27654_15_gram1_rightRows.map Grid.ofRows
theorem box27654_15_gram1_right_eq : splitChild? row27654Orientation.signs box27654_15_gram1_run0 0 0 1 7 (-95803758826657) true = box27654_15_gram1_right := by decide +kernel

def box27654_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_15_gram1_right.bind (run row27654Orientation.signs 2 0x95745471))).map Grid.toRows)
def box27654_15_gram23_run0 : Option (Grid 12) := box27654_15_gram23_run0Rows.map Grid.ofRows
theorem box27654_15_gram23_run0_eq : (box27654_15_gram1_right.bind (run row27654Orientation.signs 2 0x95745471)) = box27654_15_gram23_run0 := by decide +kernel

theorem box27654_15_gram23_run : box27654_15_gram1_right.bind (run row27654Orientation.signs 2 0x95745471) = box27654_15_gram23_run0 :=
  box27654_15_gram23_run0_eq

def box27654_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram23_run0 0 0 0 7 (82322850423057) false).map Grid.toRows)
def box27654_15_gram23_left : Option (Grid 12) := box27654_15_gram23_leftRows.map Grid.ofRows
theorem box27654_15_gram23_left_eq : splitChild? row27654Orientation.signs box27654_15_gram23_run0 0 0 0 7 (82322850423057) false = box27654_15_gram23_left := by decide +kernel

def box27654_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram23_run0 0 0 0 7 (82322850423057) true).map Grid.toRows)
def box27654_15_gram23_right : Option (Grid 12) := box27654_15_gram23_rightRows.map Grid.ofRows
theorem box27654_15_gram23_right_eq : splitChild? row27654Orientation.signs box27654_15_gram23_run0 0 0 0 7 (82322850423057) true = box27654_15_gram23_right := by decide +kernel

theorem box27654_15_gram25_run : box27654_15_gram23_right.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram23_right :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram23_right

def box27654_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram23_right 0 0 1 7 (-62840065390130) false).map Grid.toRows)
def box27654_15_gram25_left : Option (Grid 12) := box27654_15_gram25_leftRows.map Grid.ofRows
theorem box27654_15_gram25_left_eq : splitChild? row27654Orientation.signs box27654_15_gram23_right 0 0 1 7 (-62840065390130) false = box27654_15_gram25_left := by decide +kernel

def box27654_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram23_right 0 0 1 7 (-62840065390130) true).map Grid.toRows)
def box27654_15_gram25_right : Option (Grid 12) := box27654_15_gram25_rightRows.map Grid.ofRows
theorem box27654_15_gram25_right_eq : splitChild? row27654Orientation.signs box27654_15_gram23_right 0 0 1 7 (-62840065390130) true = box27654_15_gram25_right := by decide +kernel

theorem box27654_15_gram26_run : box27654_15_gram25_left.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram25_left :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram25_left

def box27654_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram25_left 0 0 0 7 (101612142261832) false).map Grid.toRows)
def box27654_15_gram26_left : Option (Grid 12) := box27654_15_gram26_leftRows.map Grid.ofRows
theorem box27654_15_gram26_left_eq : splitChild? row27654Orientation.signs box27654_15_gram25_left 0 0 0 7 (101612142261832) false = box27654_15_gram26_left := by decide +kernel

def box27654_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram25_left 0 0 0 7 (101612142261832) true).map Grid.toRows)
def box27654_15_gram26_right : Option (Grid 12) := box27654_15_gram26_rightRows.map Grid.ofRows
theorem box27654_15_gram26_right_eq : splitChild? row27654Orientation.signs box27654_15_gram25_left 0 0 0 7 (101612142261832) true = box27654_15_gram26_right := by decide +kernel

theorem box27654_15_gram38_run : box27654_15_gram26_right.bind (run row27654Orientation.signs 0 0x0) = box27654_15_gram26_right :=
  run_from_zero row27654Orientation.signs 0 box27654_15_gram26_right

def box27654_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram26_right 0 0 1 7 (-79321912108394) false).map Grid.toRows)
def box27654_15_gram38_left : Option (Grid 12) := box27654_15_gram38_leftRows.map Grid.ofRows
theorem box27654_15_gram38_left_eq : splitChild? row27654Orientation.signs box27654_15_gram26_right 0 0 1 7 (-79321912108394) false = box27654_15_gram38_left := by decide +kernel

def box27654_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_15_gram26_right 0 0 1 7 (-79321912108394) true).map Grid.toRows)
def box27654_15_gram38_right : Option (Grid 12) := box27654_15_gram38_rightRows.map Grid.ofRows
theorem box27654_15_gram38_right_eq : splitChild? row27654Orientation.signs box27654_15_gram26_right 0 0 1 7 (-79321912108394) true = box27654_15_gram38_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
