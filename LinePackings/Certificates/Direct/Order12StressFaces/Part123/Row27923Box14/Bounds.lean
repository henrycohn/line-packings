module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27923 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27923_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27923Pattern row27923Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27923_14_start : Option (Grid 12) := box27923_14_startRows.map Grid.ofRows
theorem box27923_14_start_eq : (some (angleStart row27923Pattern row27923Cuts (208959985835573, 209329421742506))) = box27923_14_start := by decide +kernel

def box27923_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_start.bind (run row27923Orientation.signs 5 0x71903210b15270522150))).map Grid.toRows)
def box27923_14_gram0_run0 : Option (Grid 12) := box27923_14_gram0_run0Rows.map Grid.ofRows
theorem box27923_14_gram0_run0_eq : (box27923_14_start.bind (run row27923Orientation.signs 5 0x71903210b15270522150)) = box27923_14_gram0_run0 := by decide +kernel

theorem box27923_14_gram0_run : box27923_14_start.bind (run row27923Orientation.signs 5 0x71903210b15270522150) = box27923_14_gram0_run0 :=
  box27923_14_gram0_run0_eq

def box27923_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram0_run0 0 0 3 7 (119560973964187) false).map Grid.toRows)
def box27923_14_gram0_left : Option (Grid 12) := box27923_14_gram0_leftRows.map Grid.ofRows
theorem box27923_14_gram0_left_eq : splitChild? row27923Orientation.signs box27923_14_gram0_run0 0 0 3 7 (119560973964187) false = box27923_14_gram0_left := by decide +kernel

def box27923_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram0_run0 0 0 3 7 (119560973964187) true).map Grid.toRows)
def box27923_14_gram0_right : Option (Grid 12) := box27923_14_gram0_rightRows.map Grid.ofRows
theorem box27923_14_gram0_right_eq : splitChild? row27923Orientation.signs box27923_14_gram0_run0 0 0 3 7 (119560973964187) true = box27923_14_gram0_right := by decide +kernel

theorem box27923_14_gram1_run : box27923_14_gram0_left.bind (run row27923Orientation.signs 0 0x0) = box27923_14_gram0_left :=
  run_from_zero row27923Orientation.signs 0 box27923_14_gram0_left

def box27923_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram0_left 0 0 1 7 (-112593138867130) false).map Grid.toRows)
def box27923_14_gram1_left : Option (Grid 12) := box27923_14_gram1_leftRows.map Grid.ofRows
theorem box27923_14_gram1_left_eq : splitChild? row27923Orientation.signs box27923_14_gram0_left 0 0 1 7 (-112593138867130) false = box27923_14_gram1_left := by decide +kernel

def box27923_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram0_left 0 0 1 7 (-112593138867130) true).map Grid.toRows)
def box27923_14_gram1_right : Option (Grid 12) := box27923_14_gram1_rightRows.map Grid.ofRows
theorem box27923_14_gram1_right_eq : splitChild? row27923Orientation.signs box27923_14_gram0_left 0 0 1 7 (-112593138867130) true = box27923_14_gram1_right := by decide +kernel

theorem box27923_14_gram3_run : box27923_14_gram1_right.bind (run row27923Orientation.signs 0 0x0) = box27923_14_gram1_right :=
  run_from_zero row27923Orientation.signs 0 box27923_14_gram1_right

def box27923_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram1_right 0 0 3 7 (76139246397430) false).map Grid.toRows)
def box27923_14_gram3_left : Option (Grid 12) := box27923_14_gram3_leftRows.map Grid.ofRows
theorem box27923_14_gram3_left_eq : splitChild? row27923Orientation.signs box27923_14_gram1_right 0 0 3 7 (76139246397430) false = box27923_14_gram3_left := by decide +kernel

def box27923_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram1_right 0 0 3 7 (76139246397430) true).map Grid.toRows)
def box27923_14_gram3_right : Option (Grid 12) := box27923_14_gram3_rightRows.map Grid.ofRows
theorem box27923_14_gram3_right_eq : splitChild? row27923Orientation.signs box27923_14_gram1_right 0 0 3 7 (76139246397430) true = box27923_14_gram3_right := by decide +kernel

theorem box27923_14_gram9_run : box27923_14_gram3_right.bind (run row27923Orientation.signs 0 0x0) = box27923_14_gram3_right :=
  run_from_zero row27923Orientation.signs 0 box27923_14_gram3_right

def box27923_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram3_right 0 0 1 7 (-70685750562920) false).map Grid.toRows)
def box27923_14_gram9_left : Option (Grid 12) := box27923_14_gram9_leftRows.map Grid.ofRows
theorem box27923_14_gram9_left_eq : splitChild? row27923Orientation.signs box27923_14_gram3_right 0 0 1 7 (-70685750562920) false = box27923_14_gram9_left := by decide +kernel

def box27923_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram3_right 0 0 1 7 (-70685750562920) true).map Grid.toRows)
def box27923_14_gram9_right : Option (Grid 12) := box27923_14_gram9_rightRows.map Grid.ofRows
theorem box27923_14_gram9_right_eq : splitChild? row27923Orientation.signs box27923_14_gram3_right 0 0 1 7 (-70685750562920) true = box27923_14_gram9_right := by decide +kernel

def box27923_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram9_left.bind (run row27923Orientation.signs 6 0x928382735021213082713271))).map Grid.toRows)
def box27923_14_gram10_run0 : Option (Grid 12) := box27923_14_gram10_run0Rows.map Grid.ofRows
theorem box27923_14_gram10_run0_eq : (box27923_14_gram9_left.bind (run row27923Orientation.signs 6 0x928382735021213082713271)) = box27923_14_gram10_run0 := by decide +kernel

theorem box27923_14_gram10_run : box27923_14_gram9_left.bind (run row27923Orientation.signs 6 0x928382735021213082713271) = box27923_14_gram10_run0 :=
  box27923_14_gram10_run0_eq

def box27923_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram10_run0 0 0 3 7 (97850110180808) false).map Grid.toRows)
def box27923_14_gram10_left : Option (Grid 12) := box27923_14_gram10_leftRows.map Grid.ofRows
theorem box27923_14_gram10_left_eq : splitChild? row27923Orientation.signs box27923_14_gram10_run0 0 0 3 7 (97850110180808) false = box27923_14_gram10_left := by decide +kernel

def box27923_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram10_run0 0 0 3 7 (97850110180808) true).map Grid.toRows)
def box27923_14_gram10_right : Option (Grid 12) := box27923_14_gram10_rightRows.map Grid.ofRows
theorem box27923_14_gram10_right_eq : splitChild? row27923Orientation.signs box27923_14_gram10_run0 0 0 3 7 (97850110180808) true = box27923_14_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
