module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27758 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27758_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27758Pattern row27758Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27758_15_start : Option (Grid 12) := box27758_15_startRows.map Grid.ofRows
theorem box27758_15_start_eq : (some (angleStart row27758Pattern row27758Cuts (209329421742506, 209698857649439))) = box27758_15_start := by decide +kernel

def box27758_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_start.bind (run row27758Orientation.signs 4 0xb398978491538531))).map Grid.toRows)
def box27758_15_gram0_run0 : Option (Grid 12) := box27758_15_gram0_run0Rows.map Grid.ofRows
theorem box27758_15_gram0_run0_eq : (box27758_15_start.bind (run row27758Orientation.signs 4 0xb398978491538531)) = box27758_15_gram0_run0 := by decide +kernel

theorem box27758_15_gram0_run : box27758_15_start.bind (run row27758Orientation.signs 4 0xb398978491538531) = box27758_15_gram0_run0 :=
  box27758_15_gram0_run0_eq

def box27758_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram0_run0 0 0 4 6 (-121726370613166) false).map Grid.toRows)
def box27758_15_gram0_left : Option (Grid 12) := box27758_15_gram0_leftRows.map Grid.ofRows
theorem box27758_15_gram0_left_eq : splitChild? row27758Orientation.signs box27758_15_gram0_run0 0 0 4 6 (-121726370613166) false = box27758_15_gram0_left := by decide +kernel

def box27758_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram0_run0 0 0 4 6 (-121726370613166) true).map Grid.toRows)
def box27758_15_gram0_right : Option (Grid 12) := box27758_15_gram0_rightRows.map Grid.ofRows
theorem box27758_15_gram0_right_eq : splitChild? row27758Orientation.signs box27758_15_gram0_run0 0 0 4 6 (-121726370613166) true = box27758_15_gram0_right := by decide +kernel

theorem box27758_15_gram1_run : box27758_15_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram0_left

def box27758_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram0_left 0 0 1 9 (133844419259796) false).map Grid.toRows)
def box27758_15_gram1_left : Option (Grid 12) := box27758_15_gram1_leftRows.map Grid.ofRows
theorem box27758_15_gram1_left_eq : splitChild? row27758Orientation.signs box27758_15_gram0_left 0 0 1 9 (133844419259796) false = box27758_15_gram1_left := by decide +kernel

def box27758_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram0_left 0 0 1 9 (133844419259796) true).map Grid.toRows)
def box27758_15_gram1_right : Option (Grid 12) := box27758_15_gram1_rightRows.map Grid.ofRows
theorem box27758_15_gram1_right_eq : splitChild? row27758Orientation.signs box27758_15_gram0_left 0 0 1 9 (133844419259796) true = box27758_15_gram1_right := by decide +kernel

theorem box27758_15_gram11_run : box27758_15_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram1_right

def box27758_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram1_right 0 0 4 6 (-165712614131303) false).map Grid.toRows)
def box27758_15_gram11_left : Option (Grid 12) := box27758_15_gram11_leftRows.map Grid.ofRows
theorem box27758_15_gram11_left_eq : splitChild? row27758Orientation.signs box27758_15_gram1_right 0 0 4 6 (-165712614131303) false = box27758_15_gram11_left := by decide +kernel

def box27758_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram1_right 0 0 4 6 (-165712614131303) true).map Grid.toRows)
def box27758_15_gram11_right : Option (Grid 12) := box27758_15_gram11_rightRows.map Grid.ofRows
theorem box27758_15_gram11_right_eq : splitChild? row27758Orientation.signs box27758_15_gram1_right 0 0 4 6 (-165712614131303) true = box27758_15_gram11_right := by decide +kernel

theorem box27758_15_gram13_run : box27758_15_gram11_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram11_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram11_right

def box27758_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram11_right 0 0 1 9 (171771638454617) false).map Grid.toRows)
def box27758_15_gram13_left : Option (Grid 12) := box27758_15_gram13_leftRows.map Grid.ofRows
theorem box27758_15_gram13_left_eq : splitChild? row27758Orientation.signs box27758_15_gram11_right 0 0 1 9 (171771638454617) false = box27758_15_gram13_left := by decide +kernel

def box27758_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram11_right 0 0 1 9 (171771638454617) true).map Grid.toRows)
def box27758_15_gram13_right : Option (Grid 12) := box27758_15_gram13_rightRows.map Grid.ofRows
theorem box27758_15_gram13_right_eq : splitChild? row27758Orientation.signs box27758_15_gram11_right 0 0 1 9 (171771638454617) true = box27758_15_gram13_right := by decide +kernel

theorem box27758_15_gram42_run : box27758_15_gram0_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram0_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram0_right

def box27758_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram0_right 0 0 1 9 (133844419259796) false).map Grid.toRows)
def box27758_15_gram42_left : Option (Grid 12) := box27758_15_gram42_leftRows.map Grid.ofRows
theorem box27758_15_gram42_left_eq : splitChild? row27758Orientation.signs box27758_15_gram0_right 0 0 1 9 (133844419259796) false = box27758_15_gram42_left := by decide +kernel

def box27758_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram0_right 0 0 1 9 (133844419259796) true).map Grid.toRows)
def box27758_15_gram42_right : Option (Grid 12) := box27758_15_gram42_rightRows.map Grid.ofRows
theorem box27758_15_gram42_right_eq : splitChild? row27758Orientation.signs box27758_15_gram0_right 0 0 1 9 (133844419259796) true = box27758_15_gram42_right := by decide +kernel

theorem box27758_15_gram43_run : box27758_15_gram42_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram42_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram42_left

def box27758_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram42_left 0 0 4 6 (-77740127095029) false).map Grid.toRows)
def box27758_15_gram43_left : Option (Grid 12) := box27758_15_gram43_leftRows.map Grid.ofRows
theorem box27758_15_gram43_left_eq : splitChild? row27758Orientation.signs box27758_15_gram42_left 0 0 4 6 (-77740127095029) false = box27758_15_gram43_left := by decide +kernel

def box27758_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram42_left 0 0 4 6 (-77740127095029) true).map Grid.toRows)
def box27758_15_gram43_right : Option (Grid 12) := box27758_15_gram43_rightRows.map Grid.ofRows
theorem box27758_15_gram43_right_eq : splitChild? row27758Orientation.signs box27758_15_gram42_left 0 0 4 6 (-77740127095029) true = box27758_15_gram43_right := by decide +kernel

theorem box27758_15_gram104_run : box27758_15_gram42_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram42_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram42_right

def box27758_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram42_right 0 0 4 6 (-77740127095029) false).map Grid.toRows)
def box27758_15_gram104_left : Option (Grid 12) := box27758_15_gram104_leftRows.map Grid.ofRows
theorem box27758_15_gram104_left_eq : splitChild? row27758Orientation.signs box27758_15_gram42_right 0 0 4 6 (-77740127095029) false = box27758_15_gram104_left := by decide +kernel

def box27758_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram42_right 0 0 4 6 (-77740127095029) true).map Grid.toRows)
def box27758_15_gram104_right : Option (Grid 12) := box27758_15_gram104_rightRows.map Grid.ofRows
theorem box27758_15_gram104_right_eq : splitChild? row27758Orientation.signs box27758_15_gram42_right 0 0 4 6 (-77740127095029) true = box27758_15_gram104_right := by decide +kernel

theorem box27758_15_gram105_run : box27758_15_gram104_left.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram104_left :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram104_left

def box27758_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram104_left 0 0 1 9 (171771638454617) false).map Grid.toRows)
def box27758_15_gram105_left : Option (Grid 12) := box27758_15_gram105_leftRows.map Grid.ofRows
theorem box27758_15_gram105_left_eq : splitChild? row27758Orientation.signs box27758_15_gram104_left 0 0 1 9 (171771638454617) false = box27758_15_gram105_left := by decide +kernel

def box27758_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram104_left 0 0 1 9 (171771638454617) true).map Grid.toRows)
def box27758_15_gram105_right : Option (Grid 12) := box27758_15_gram105_rightRows.map Grid.ofRows
theorem box27758_15_gram105_right_eq : splitChild? row27758Orientation.signs box27758_15_gram104_left 0 0 1 9 (171771638454617) true = box27758_15_gram105_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
