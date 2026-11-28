module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11133_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box11133_14_start : Option (Grid 12) := box11133_14_startRows.map Grid.ofRows
theorem box11133_14_start_eq : (some (angleStart row11133Pattern row11133Cuts (208959985835573, 209329421742506))) = box11133_14_start := by decide +kernel

def box11133_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_start.bind (run row11133Orientation.signs 4 0x84a995a774a27261))).map Grid.toRows)
def box11133_14_gram0_run0 : Option (Grid 12) := box11133_14_gram0_run0Rows.map Grid.ofRows
theorem box11133_14_gram0_run0_eq : (box11133_14_start.bind (run row11133Orientation.signs 4 0x84a995a774a27261)) = box11133_14_gram0_run0 := by decide +kernel

theorem box11133_14_gram0_run : box11133_14_start.bind (run row11133Orientation.signs 4 0x84a995a774a27261) = box11133_14_gram0_run0 :=
  box11133_14_gram0_run0_eq

def box11133_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram0_run0 0 0 3 6 (112143496955442) false).map Grid.toRows)
def box11133_14_gram0_left : Option (Grid 12) := box11133_14_gram0_leftRows.map Grid.ofRows
theorem box11133_14_gram0_left_eq : splitChild? row11133Orientation.signs box11133_14_gram0_run0 0 0 3 6 (112143496955442) false = box11133_14_gram0_left := by decide +kernel

def box11133_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram0_run0 0 0 3 6 (112143496955442) true).map Grid.toRows)
def box11133_14_gram0_right : Option (Grid 12) := box11133_14_gram0_rightRows.map Grid.ofRows
theorem box11133_14_gram0_right_eq : splitChild? row11133Orientation.signs box11133_14_gram0_run0 0 0 3 6 (112143496955442) true = box11133_14_gram0_right := by decide +kernel

theorem box11133_14_gram1_run : box11133_14_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_14_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_14_gram0_left

def box11133_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram0_left 0 0 3 4 (105567968823889) false).map Grid.toRows)
def box11133_14_gram1_left : Option (Grid 12) := box11133_14_gram1_leftRows.map Grid.ofRows
theorem box11133_14_gram1_left_eq : splitChild? row11133Orientation.signs box11133_14_gram0_left 0 0 3 4 (105567968823889) false = box11133_14_gram1_left := by decide +kernel

def box11133_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram0_left 0 0 3 4 (105567968823889) true).map Grid.toRows)
def box11133_14_gram1_right : Option (Grid 12) := box11133_14_gram1_rightRows.map Grid.ofRows
theorem box11133_14_gram1_right_eq : splitChild? row11133Orientation.signs box11133_14_gram0_left 0 0 3 4 (105567968823889) true = box11133_14_gram1_right := by decide +kernel

def box11133_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_14_gram1_left.bind (run row11133Orientation.signs 1 0x3210))).map Grid.toRows)
def box11133_14_gram2_run0 : Option (Grid 12) := box11133_14_gram2_run0Rows.map Grid.ofRows
theorem box11133_14_gram2_run0_eq : (box11133_14_gram1_left.bind (run row11133Orientation.signs 1 0x3210)) = box11133_14_gram2_run0 := by decide +kernel

theorem box11133_14_gram2_run : box11133_14_gram1_left.bind (run row11133Orientation.signs 1 0x3210) = box11133_14_gram2_run0 :=
  box11133_14_gram2_run0_eq

def box11133_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram2_run0 0 0 3 6 (70460929607076) false).map Grid.toRows)
def box11133_14_gram2_left : Option (Grid 12) := box11133_14_gram2_leftRows.map Grid.ofRows
theorem box11133_14_gram2_left_eq : splitChild? row11133Orientation.signs box11133_14_gram2_run0 0 0 3 6 (70460929607076) false = box11133_14_gram2_left := by decide +kernel

def box11133_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_14_gram2_run0 0 0 3 6 (70460929607076) true).map Grid.toRows)
def box11133_14_gram2_right : Option (Grid 12) := box11133_14_gram2_rightRows.map Grid.ofRows
theorem box11133_14_gram2_right_eq : splitChild? row11133Orientation.signs box11133_14_gram2_run0 0 0 3 6 (70460929607076) true = box11133_14_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
