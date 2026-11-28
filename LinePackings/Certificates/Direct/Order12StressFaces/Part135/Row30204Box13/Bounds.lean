module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30204_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30204_13_start : Option (Grid 12) := box30204_13_startRows.map Grid.ofRows
theorem box30204_13_start_eq : (some (angleStart row30204Pattern row30204Cuts (208959985835573, 209329421742506))) = box30204_13_start := by decide +kernel

def box30204_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_13_start.bind (run row30204Orientation.signs 7 0x98a643a682a642a66194a864a072))).map Grid.toRows)
def box30204_13_gram0_run0 : Option (Grid 12) := box30204_13_gram0_run0Rows.map Grid.ofRows
theorem box30204_13_gram0_run0_eq : (box30204_13_start.bind (run row30204Orientation.signs 7 0x98a643a682a642a66194a864a072)) = box30204_13_gram0_run0 := by decide +kernel

theorem box30204_13_gram0_run : box30204_13_start.bind (run row30204Orientation.signs 7 0x98a643a682a642a66194a864a072) = box30204_13_gram0_run0 :=
  box30204_13_gram0_run0_eq

def box30204_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_13_gram0_run0 0 0 3 4 (80461204317853) false).map Grid.toRows)
def box30204_13_gram0_left : Option (Grid 12) := box30204_13_gram0_leftRows.map Grid.ofRows
theorem box30204_13_gram0_left_eq : splitChild? row30204Orientation.signs box30204_13_gram0_run0 0 0 3 4 (80461204317853) false = box30204_13_gram0_left := by decide +kernel

def box30204_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_13_gram0_run0 0 0 3 4 (80461204317853) true).map Grid.toRows)
def box30204_13_gram0_right : Option (Grid 12) := box30204_13_gram0_rightRows.map Grid.ofRows
theorem box30204_13_gram0_right_eq : splitChild? row30204Orientation.signs box30204_13_gram0_run0 0 0 3 4 (80461204317853) true = box30204_13_gram0_right := by decide +kernel

def box30204_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_13_gram0_left.bind (run row30204Orientation.signs 1 0xa394))).map Grid.toRows)
def box30204_13_gram1_run0 : Option (Grid 12) := box30204_13_gram1_run0Rows.map Grid.ofRows
theorem box30204_13_gram1_run0_eq : (box30204_13_gram0_left.bind (run row30204Orientation.signs 1 0xa394)) = box30204_13_gram1_run0 := by decide +kernel

theorem box30204_13_gram1_run : box30204_13_gram0_left.bind (run row30204Orientation.signs 1 0xa394) = box30204_13_gram1_run0 :=
  box30204_13_gram1_run0_eq

def box30204_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_13_gram1_run0 0 0 3 4 (54619783288281) false).map Grid.toRows)
def box30204_13_gram1_left : Option (Grid 12) := box30204_13_gram1_leftRows.map Grid.ofRows
theorem box30204_13_gram1_left_eq : splitChild? row30204Orientation.signs box30204_13_gram1_run0 0 0 3 4 (54619783288281) false = box30204_13_gram1_left := by decide +kernel

def box30204_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_13_gram1_run0 0 0 3 4 (54619783288281) true).map Grid.toRows)
def box30204_13_gram1_right : Option (Grid 12) := box30204_13_gram1_rightRows.map Grid.ofRows
theorem box30204_13_gram1_right_eq : splitChild? row30204Orientation.signs box30204_13_gram1_run0 0 0 3 4 (54619783288281) true = box30204_13_gram1_right := by decide +kernel

theorem box30204_13_gram11_run : box30204_13_gram1_right.bind (run row30204Orientation.signs 0 0x0) = box30204_13_gram1_right :=
  run_from_zero row30204Orientation.signs 0 box30204_13_gram1_right

def box30204_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_13_gram1_right 0 0 3 4 (67540493803067) false).map Grid.toRows)
def box30204_13_gram11_left : Option (Grid 12) := box30204_13_gram11_leftRows.map Grid.ofRows
theorem box30204_13_gram11_left_eq : splitChild? row30204Orientation.signs box30204_13_gram1_right 0 0 3 4 (67540493803067) false = box30204_13_gram11_left := by decide +kernel

def box30204_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_13_gram1_right 0 0 3 4 (67540493803067) true).map Grid.toRows)
def box30204_13_gram11_right : Option (Grid 12) := box30204_13_gram11_rightRows.map Grid.ofRows
theorem box30204_13_gram11_right_eq : splitChild? row30204Orientation.signs box30204_13_gram1_right 0 0 3 4 (67540493803067) true = box30204_13_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
