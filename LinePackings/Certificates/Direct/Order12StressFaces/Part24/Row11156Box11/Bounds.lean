module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11156_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box11156_11_start : Option (Grid 12) := box11156_11_startRows.map Grid.ofRows
theorem box11156_11_start_eq : (some (angleStart row11156Pattern row11156Cuts (207851678114774, 208221114021707))) = box11156_11_start := by decide +kernel

def box11156_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_start.bind (run row11156Orientation.signs 2 0xa0427261))).map Grid.toRows)
def box11156_11_gram0_run0 : Option (Grid 12) := box11156_11_gram0_run0Rows.map Grid.ofRows
theorem box11156_11_gram0_run0_eq : (box11156_11_start.bind (run row11156Orientation.signs 2 0xa0427261)) = box11156_11_gram0_run0 := by decide +kernel

theorem box11156_11_gram0_run : box11156_11_start.bind (run row11156Orientation.signs 2 0xa0427261) = box11156_11_gram0_run0 :=
  box11156_11_gram0_run0_eq

def box11156_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram0_run0 0 0 3 6 (113014422351686) false).map Grid.toRows)
def box11156_11_gram0_left : Option (Grid 12) := box11156_11_gram0_leftRows.map Grid.ofRows
theorem box11156_11_gram0_left_eq : splitChild? row11156Orientation.signs box11156_11_gram0_run0 0 0 3 6 (113014422351686) false = box11156_11_gram0_left := by decide +kernel

def box11156_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram0_run0 0 0 3 6 (113014422351686) true).map Grid.toRows)
def box11156_11_gram0_right : Option (Grid 12) := box11156_11_gram0_rightRows.map Grid.ofRows
theorem box11156_11_gram0_right_eq : splitChild? row11156Orientation.signs box11156_11_gram0_run0 0 0 3 6 (113014422351686) true = box11156_11_gram0_right := by decide +kernel

theorem box11156_11_gram1_run : box11156_11_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram0_left

def box11156_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram0_left 0 0 3 4 (104143206257738) false).map Grid.toRows)
def box11156_11_gram1_left : Option (Grid 12) := box11156_11_gram1_leftRows.map Grid.ofRows
theorem box11156_11_gram1_left_eq : splitChild? row11156Orientation.signs box11156_11_gram0_left 0 0 3 4 (104143206257738) false = box11156_11_gram1_left := by decide +kernel

def box11156_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram0_left 0 0 3 4 (104143206257738) true).map Grid.toRows)
def box11156_11_gram1_right : Option (Grid 12) := box11156_11_gram1_rightRows.map Grid.ofRows
theorem box11156_11_gram1_right_eq : splitChild? row11156Orientation.signs box11156_11_gram0_left 0 0 3 4 (104143206257738) true = box11156_11_gram1_right := by decide +kernel

theorem box11156_11_gram2_run : box11156_11_gram1_left.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram1_left :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram1_left

def box11156_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram1_left 0 0 3 6 (69255196378392) false).map Grid.toRows)
def box11156_11_gram2_left : Option (Grid 12) := box11156_11_gram2_leftRows.map Grid.ofRows
theorem box11156_11_gram2_left_eq : splitChild? row11156Orientation.signs box11156_11_gram1_left 0 0 3 6 (69255196378392) false = box11156_11_gram2_left := by decide +kernel

def box11156_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram1_left 0 0 3 6 (69255196378392) true).map Grid.toRows)
def box11156_11_gram2_right : Option (Grid 12) := box11156_11_gram2_rightRows.map Grid.ofRows
theorem box11156_11_gram2_right_eq : splitChild? row11156Orientation.signs box11156_11_gram1_left 0 0 3 6 (69255196378392) true = box11156_11_gram2_right := by decide +kernel

theorem box11156_11_gram20_run : box11156_11_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_11_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_11_gram2_right

def box11156_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram2_right 0 0 3 4 (64819588331418) false).map Grid.toRows)
def box11156_11_gram20_left : Option (Grid 12) := box11156_11_gram20_leftRows.map Grid.ofRows
theorem box11156_11_gram20_left_eq : splitChild? row11156Orientation.signs box11156_11_gram2_right 0 0 3 4 (64819588331418) false = box11156_11_gram20_left := by decide +kernel

def box11156_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram2_right 0 0 3 4 (64819588331418) true).map Grid.toRows)
def box11156_11_gram20_right : Option (Grid 12) := box11156_11_gram20_rightRows.map Grid.ofRows
theorem box11156_11_gram20_right_eq : splitChild? row11156Orientation.signs box11156_11_gram2_right 0 0 3 4 (64819588331418) true = box11156_11_gram20_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
