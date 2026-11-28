module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box27031_5_start : Option (Grid 12) := box27031_5_startRows.map Grid.ofRows
theorem box27031_5_start_eq : (some (angleStart row27031Pattern row27031Cuts (205635062673177, 206004498580110))) = box27031_5_start := by decide +kernel

def box27031_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_start.bind (run row27031Orientation.signs 7 0x423021303210213032102130a083))).map Grid.toRows)
def box27031_5_gram0_run0 : Option (Grid 12) := box27031_5_gram0_run0Rows.map Grid.ofRows
theorem box27031_5_gram0_run0_eq : (box27031_5_start.bind (run row27031Orientation.signs 7 0x423021303210213032102130a083)) = box27031_5_gram0_run0 := by decide +kernel

theorem box27031_5_gram0_run : box27031_5_start.bind (run row27031Orientation.signs 7 0x423021303210213032102130a083) = box27031_5_gram0_run0 :=
  box27031_5_gram0_run0_eq

def box27031_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram0_run0 0 0 0 10 (-16399976435587) false).map Grid.toRows)
def box27031_5_gram0_left : Option (Grid 12) := box27031_5_gram0_leftRows.map Grid.ofRows
theorem box27031_5_gram0_left_eq : splitChild? row27031Orientation.signs box27031_5_gram0_run0 0 0 0 10 (-16399976435587) false = box27031_5_gram0_left := by decide +kernel

def box27031_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram0_run0 0 0 0 10 (-16399976435587) true).map Grid.toRows)
def box27031_5_gram0_right : Option (Grid 12) := box27031_5_gram0_rightRows.map Grid.ofRows
theorem box27031_5_gram0_right_eq : splitChild? row27031Orientation.signs box27031_5_gram0_run0 0 0 0 10 (-16399976435587) true = box27031_5_gram0_right := by decide +kernel

theorem box27031_5_gram1_run : box27031_5_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram0_left

def box27031_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram0_left 0 0 0 10 (-111202237507849) false).map Grid.toRows)
def box27031_5_gram1_left : Option (Grid 12) := box27031_5_gram1_leftRows.map Grid.ofRows
theorem box27031_5_gram1_left_eq : splitChild? row27031Orientation.signs box27031_5_gram0_left 0 0 0 10 (-111202237507849) false = box27031_5_gram1_left := by decide +kernel

def box27031_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram0_left 0 0 0 10 (-111202237507849) true).map Grid.toRows)
def box27031_5_gram1_right : Option (Grid 12) := box27031_5_gram1_rightRows.map Grid.ofRows
theorem box27031_5_gram1_right_eq : splitChild? row27031Orientation.signs box27031_5_gram0_left 0 0 0 10 (-111202237507849) true = box27031_5_gram1_right := by decide +kernel

theorem box27031_5_gram2_run : box27031_5_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram1_left

def box27031_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram1_left 0 0 0 7 (112494026408898) false).map Grid.toRows)
def box27031_5_gram2_left : Option (Grid 12) := box27031_5_gram2_leftRows.map Grid.ofRows
theorem box27031_5_gram2_left_eq : splitChild? row27031Orientation.signs box27031_5_gram1_left 0 0 0 7 (112494026408898) false = box27031_5_gram2_left := by decide +kernel

def box27031_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram1_left 0 0 0 7 (112494026408898) true).map Grid.toRows)
def box27031_5_gram2_right : Option (Grid 12) := box27031_5_gram2_rightRows.map Grid.ofRows
theorem box27031_5_gram2_right_eq : splitChild? row27031Orientation.signs box27031_5_gram1_left 0 0 0 7 (112494026408898) true = box27031_5_gram2_right := by decide +kernel

theorem box27031_5_gram127_run : box27031_5_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram1_right

def box27031_5_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram1_right 0 0 0 7 (112494026408898) false).map Grid.toRows)
def box27031_5_gram127_left : Option (Grid 12) := box27031_5_gram127_leftRows.map Grid.ofRows
theorem box27031_5_gram127_left_eq : splitChild? row27031Orientation.signs box27031_5_gram1_right 0 0 0 7 (112494026408898) false = box27031_5_gram127_left := by decide +kernel

def box27031_5_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram1_right 0 0 0 7 (112494026408898) true).map Grid.toRows)
def box27031_5_gram127_right : Option (Grid 12) := box27031_5_gram127_rightRows.map Grid.ofRows
theorem box27031_5_gram127_right_eq : splitChild? row27031Orientation.signs box27031_5_gram1_right 0 0 0 7 (112494026408898) true = box27031_5_gram127_right := by decide +kernel

def box27031_5_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram127_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_5_gram217_run0 : Option (Grid 12) := box27031_5_gram217_run0Rows.map Grid.ofRows
theorem box27031_5_gram217_run0_eq : (box27031_5_gram127_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_5_gram217_run0 := by decide +kernel

theorem box27031_5_gram217_run : box27031_5_gram127_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_5_gram217_run0 :=
  box27031_5_gram217_run0_eq

def box27031_5_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram217_run0 0 0 4 7 (-112494026408898) false).map Grid.toRows)
def box27031_5_gram217_left : Option (Grid 12) := box27031_5_gram217_leftRows.map Grid.ofRows
theorem box27031_5_gram217_left_eq : splitChild? row27031Orientation.signs box27031_5_gram217_run0 0 0 4 7 (-112494026408898) false = box27031_5_gram217_left := by decide +kernel

def box27031_5_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram217_run0 0 0 4 7 (-112494026408898) true).map Grid.toRows)
def box27031_5_gram217_right : Option (Grid 12) := box27031_5_gram217_rightRows.map Grid.ofRows
theorem box27031_5_gram217_right_eq : splitChild? row27031Orientation.signs box27031_5_gram217_run0 0 0 4 7 (-112494026408898) true = box27031_5_gram217_right := by decide +kernel

theorem box27031_5_gram344_run : box27031_5_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram0_right

def box27031_5_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram0_right 0 0 0 10 (78402284636675) false).map Grid.toRows)
def box27031_5_gram344_left : Option (Grid 12) := box27031_5_gram344_leftRows.map Grid.ofRows
theorem box27031_5_gram344_left_eq : splitChild? row27031Orientation.signs box27031_5_gram0_right 0 0 0 10 (78402284636675) false = box27031_5_gram344_left := by decide +kernel

def box27031_5_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram0_right 0 0 0 10 (78402284636675) true).map Grid.toRows)
def box27031_5_gram344_right : Option (Grid 12) := box27031_5_gram344_rightRows.map Grid.ofRows
theorem box27031_5_gram344_right_eq : splitChild? row27031Orientation.signs box27031_5_gram0_right 0 0 0 10 (78402284636675) true = box27031_5_gram344_right := by decide +kernel

theorem box27031_5_gram345_run : box27031_5_gram344_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram344_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram344_left

def box27031_5_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram344_left 0 0 4 7 (-112494026408898) false).map Grid.toRows)
def box27031_5_gram345_left : Option (Grid 12) := box27031_5_gram345_leftRows.map Grid.ofRows
theorem box27031_5_gram345_left_eq : splitChild? row27031Orientation.signs box27031_5_gram344_left 0 0 4 7 (-112494026408898) false = box27031_5_gram345_left := by decide +kernel

def box27031_5_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram344_left 0 0 4 7 (-112494026408898) true).map Grid.toRows)
def box27031_5_gram345_right : Option (Grid 12) := box27031_5_gram345_rightRows.map Grid.ofRows
theorem box27031_5_gram345_right_eq : splitChild? row27031Orientation.signs box27031_5_gram344_left 0 0 4 7 (-112494026408898) true = box27031_5_gram345_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
