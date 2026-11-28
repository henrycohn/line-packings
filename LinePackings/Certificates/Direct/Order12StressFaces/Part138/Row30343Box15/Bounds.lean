module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30343 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30343_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30343Pattern row30343Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30343_15_start : Option (Grid 12) := box30343_15_startRows.map Grid.ofRows
theorem box30343_15_start_eq : (some (angleStart row30343Pattern row30343Cuts (209329421742506, 209698857649439))) = box30343_15_start := by decide +kernel

def box30343_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_15_start.bind (run row30343Orientation.signs 11 0x74ba64a86398ba86a98675b4a1b471b4879371937230))).map Grid.toRows)
def box30343_15_gram0_run0 : Option (Grid 12) := box30343_15_gram0_run0Rows.map Grid.ofRows
theorem box30343_15_gram0_run0_eq : (box30343_15_start.bind (run row30343Orientation.signs 11 0x74ba64a86398ba86a98675b4a1b471b4879371937230)) = box30343_15_gram0_run0 := by decide +kernel

theorem box30343_15_gram0_run : box30343_15_start.bind (run row30343Orientation.signs 11 0x74ba64a86398ba86a98675b4a1b471b4879371937230) = box30343_15_gram0_run0 :=
  box30343_15_gram0_run0_eq

def box30343_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram0_run0 0 0 1 7 (-90813341803880) false).map Grid.toRows)
def box30343_15_gram0_left : Option (Grid 12) := box30343_15_gram0_leftRows.map Grid.ofRows
theorem box30343_15_gram0_left_eq : splitChild? row30343Orientation.signs box30343_15_gram0_run0 0 0 1 7 (-90813341803880) false = box30343_15_gram0_left := by decide +kernel

def box30343_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram0_run0 0 0 1 7 (-90813341803880) true).map Grid.toRows)
def box30343_15_gram0_right : Option (Grid 12) := box30343_15_gram0_rightRows.map Grid.ofRows
theorem box30343_15_gram0_right_eq : splitChild? row30343Orientation.signs box30343_15_gram0_run0 0 0 1 7 (-90813341803880) true = box30343_15_gram0_right := by decide +kernel

theorem box30343_15_gram1_run : box30343_15_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_15_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_15_gram0_left

def box30343_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram0_left 0 0 1 7 (-137988317948123) false).map Grid.toRows)
def box30343_15_gram1_left : Option (Grid 12) := box30343_15_gram1_leftRows.map Grid.ofRows
theorem box30343_15_gram1_left_eq : splitChild? row30343Orientation.signs box30343_15_gram0_left 0 0 1 7 (-137988317948123) false = box30343_15_gram1_left := by decide +kernel

def box30343_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram0_left 0 0 1 7 (-137988317948123) true).map Grid.toRows)
def box30343_15_gram1_right : Option (Grid 12) := box30343_15_gram1_rightRows.map Grid.ofRows
theorem box30343_15_gram1_right_eq : splitChild? row30343Orientation.signs box30343_15_gram0_left 0 0 1 7 (-137988317948123) true = box30343_15_gram1_right := by decide +kernel

theorem box30343_15_gram28_run : box30343_15_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_15_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_15_gram0_right

def box30343_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram0_right 0 0 1 7 (-43638365659637) false).map Grid.toRows)
def box30343_15_gram28_left : Option (Grid 12) := box30343_15_gram28_leftRows.map Grid.ofRows
theorem box30343_15_gram28_left_eq : splitChild? row30343Orientation.signs box30343_15_gram0_right 0 0 1 7 (-43638365659637) false = box30343_15_gram28_left := by decide +kernel

def box30343_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_15_gram0_right 0 0 1 7 (-43638365659637) true).map Grid.toRows)
def box30343_15_gram28_right : Option (Grid 12) := box30343_15_gram28_rightRows.map Grid.ofRows
theorem box30343_15_gram28_right_eq : splitChild? row30343Orientation.signs box30343_15_gram0_right 0 0 1 7 (-43638365659637) true = box30343_15_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
