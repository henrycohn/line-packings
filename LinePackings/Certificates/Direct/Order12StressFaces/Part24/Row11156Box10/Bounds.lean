module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11156_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box11156_10_start : Option (Grid 12) := box11156_10_startRows.map Grid.ofRows
theorem box11156_10_start_eq : (some (angleStart row11156Pattern row11156Cuts (207482242207841, 207851678114774))) = box11156_10_start := by decide +kernel

def box11156_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_10_start.bind (run row11156Orientation.signs 1 0xa042))).map Grid.toRows)
def box11156_10_gram0_run0 : Option (Grid 12) := box11156_10_gram0_run0Rows.map Grid.ofRows
theorem box11156_10_gram0_run0_eq : (box11156_10_start.bind (run row11156Orientation.signs 1 0xa042)) = box11156_10_gram0_run0 := by decide +kernel

theorem box11156_10_gram0_run : box11156_10_start.bind (run row11156Orientation.signs 1 0xa042) = box11156_10_gram0_run0 :=
  box11156_10_gram0_run0_eq

def box11156_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram0_run0 0 0 3 6 (113293481361525) false).map Grid.toRows)
def box11156_10_gram0_left : Option (Grid 12) := box11156_10_gram0_leftRows.map Grid.ofRows
theorem box11156_10_gram0_left_eq : splitChild? row11156Orientation.signs box11156_10_gram0_run0 0 0 3 6 (113293481361525) false = box11156_10_gram0_left := by decide +kernel

def box11156_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram0_run0 0 0 3 6 (113293481361525) true).map Grid.toRows)
def box11156_10_gram0_right : Option (Grid 12) := box11156_10_gram0_rightRows.map Grid.ofRows
theorem box11156_10_gram0_right_eq : splitChild? row11156Orientation.signs box11156_10_gram0_run0 0 0 3 6 (113293481361525) true = box11156_10_gram0_right := by decide +kernel

theorem box11156_10_gram1_run : box11156_10_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram0_left

def box11156_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram0_left 0 0 3 4 (103659857800506) false).map Grid.toRows)
def box11156_10_gram1_left : Option (Grid 12) := box11156_10_gram1_leftRows.map Grid.ofRows
theorem box11156_10_gram1_left_eq : splitChild? row11156Orientation.signs box11156_10_gram0_left 0 0 3 4 (103659857800506) false = box11156_10_gram1_left := by decide +kernel

def box11156_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram0_left 0 0 3 4 (103659857800506) true).map Grid.toRows)
def box11156_10_gram1_right : Option (Grid 12) := box11156_10_gram1_rightRows.map Grid.ofRows
theorem box11156_10_gram1_right_eq : splitChild? row11156Orientation.signs box11156_10_gram0_left 0 0 3 4 (103659857800506) true = box11156_10_gram1_right := by decide +kernel

theorem box11156_10_gram2_run : box11156_10_gram1_left.bind (run row11156Orientation.signs 0 0x0) = box11156_10_gram1_left :=
  run_from_zero row11156Orientation.signs 0 box11156_10_gram1_left

def box11156_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram1_left 0 0 3 6 (68849600112887) false).map Grid.toRows)
def box11156_10_gram2_left : Option (Grid 12) := box11156_10_gram2_leftRows.map Grid.ofRows
theorem box11156_10_gram2_left_eq : splitChild? row11156Orientation.signs box11156_10_gram1_left 0 0 3 6 (68849600112887) false = box11156_10_gram2_left := by decide +kernel

def box11156_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_10_gram1_left 0 0 3 6 (68849600112887) true).map Grid.toRows)
def box11156_10_gram2_right : Option (Grid 12) := box11156_10_gram2_rightRows.map Grid.ofRows
theorem box11156_10_gram2_right_eq : splitChild? row11156Orientation.signs box11156_10_gram1_left 0 0 3 6 (68849600112887) true = box11156_10_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
