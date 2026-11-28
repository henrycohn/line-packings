module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30373_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30373_12_start : Option (Grid 12) := box30373_12_startRows.map Grid.ofRows
theorem box30373_12_start_eq : (some (angleStart row30373Pattern row30373Cuts (208221114021707, 208590549928640))) = box30373_12_start := by decide +kernel

def box30373_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_start.bind (run row30373Orientation.signs 4 0x95739273a372a072))).map Grid.toRows)
def box30373_12_gram0_run0 : Option (Grid 12) := box30373_12_gram0_run0Rows.map Grid.ofRows
theorem box30373_12_gram0_run0_eq : (box30373_12_start.bind (run row30373Orientation.signs 4 0x95739273a372a072)) = box30373_12_gram0_run0 := by decide +kernel

theorem box30373_12_gram0_run : box30373_12_start.bind (run row30373Orientation.signs 4 0x95739273a372a072) = box30373_12_gram0_run0 :=
  box30373_12_gram0_run0_eq

def box30373_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram0_run0 0 0 0 9 (127225685980272) false).map Grid.toRows)
def box30373_12_gram0_left : Option (Grid 12) := box30373_12_gram0_leftRows.map Grid.ofRows
theorem box30373_12_gram0_left_eq : splitChild? row30373Orientation.signs box30373_12_gram0_run0 0 0 0 9 (127225685980272) false = box30373_12_gram0_left := by decide +kernel

def box30373_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram0_run0 0 0 0 9 (127225685980272) true).map Grid.toRows)
def box30373_12_gram0_right : Option (Grid 12) := box30373_12_gram0_rightRows.map Grid.ofRows
theorem box30373_12_gram0_right_eq : splitChild? row30373Orientation.signs box30373_12_gram0_run0 0 0 0 9 (127225685980272) true = box30373_12_gram0_right := by decide +kernel

theorem box30373_12_gram16_run : box30373_12_gram0_right.bind (run row30373Orientation.signs 0 0x0) = box30373_12_gram0_right :=
  run_from_zero row30373Orientation.signs 0 box30373_12_gram0_right

def box30373_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram0_right 0 0 0 5 (103043178308471) false).map Grid.toRows)
def box30373_12_gram16_left : Option (Grid 12) := box30373_12_gram16_leftRows.map Grid.ofRows
theorem box30373_12_gram16_left_eq : splitChild? row30373Orientation.signs box30373_12_gram0_right 0 0 0 5 (103043178308471) false = box30373_12_gram16_left := by decide +kernel

def box30373_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram0_right 0 0 0 5 (103043178308471) true).map Grid.toRows)
def box30373_12_gram16_right : Option (Grid 12) := box30373_12_gram16_rightRows.map Grid.ofRows
theorem box30373_12_gram16_right_eq : splitChild? row30373Orientation.signs box30373_12_gram0_right 0 0 0 5 (103043178308471) true = box30373_12_gram16_right := by decide +kernel

def box30373_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram16_right.bind (run row30373Orientation.signs 3 0x923032707053))).map Grid.toRows)
def box30373_12_gram40_run0 : Option (Grid 12) := box30373_12_gram40_run0Rows.map Grid.ofRows
theorem box30373_12_gram40_run0_eq : (box30373_12_gram16_right.bind (run row30373Orientation.signs 3 0x923032707053)) = box30373_12_gram40_run0 := by decide +kernel

theorem box30373_12_gram40_run : box30373_12_gram16_right.bind (run row30373Orientation.signs 3 0x923032707053) = box30373_12_gram40_run0 :=
  box30373_12_gram40_run0_eq

def box30373_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram40_run0 0 0 0 9 (167908117954456) false).map Grid.toRows)
def box30373_12_gram40_left : Option (Grid 12) := box30373_12_gram40_leftRows.map Grid.ofRows
theorem box30373_12_gram40_left_eq : splitChild? row30373Orientation.signs box30373_12_gram40_run0 0 0 0 9 (167908117954456) false = box30373_12_gram40_left := by decide +kernel

def box30373_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram40_run0 0 0 0 9 (167908117954456) true).map Grid.toRows)
def box30373_12_gram40_right : Option (Grid 12) := box30373_12_gram40_rightRows.map Grid.ofRows
theorem box30373_12_gram40_right_eq : splitChild? row30373Orientation.signs box30373_12_gram40_run0 0 0 0 9 (167908117954456) true = box30373_12_gram40_right := by decide +kernel

def box30373_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_12_gram40_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
def box30373_12_gram50_run0 : Option (Grid 12) := box30373_12_gram50_run0Rows.map Grid.ofRows
theorem box30373_12_gram50_run0_eq : (box30373_12_gram40_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_12_gram50_run0 := by decide +kernel

theorem box30373_12_gram50_run : box30373_12_gram40_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_12_gram50_run0 :=
  box30373_12_gram50_run0_eq

def box30373_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram50_run0 0 0 0 5 (135929107764639) false).map Grid.toRows)
def box30373_12_gram50_left : Option (Grid 12) := box30373_12_gram50_leftRows.map Grid.ofRows
theorem box30373_12_gram50_left_eq : splitChild? row30373Orientation.signs box30373_12_gram50_run0 0 0 0 5 (135929107764639) false = box30373_12_gram50_left := by decide +kernel

def box30373_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram50_run0 0 0 0 5 (135929107764639) true).map Grid.toRows)
def box30373_12_gram50_right : Option (Grid 12) := box30373_12_gram50_rightRows.map Grid.ofRows
theorem box30373_12_gram50_right_eq : splitChild? row30373Orientation.signs box30373_12_gram50_run0 0 0 0 5 (135929107764639) true = box30373_12_gram50_right := by decide +kernel

theorem box30373_12_gram51_run : box30373_12_gram50_left.bind (run row30373Orientation.signs 0 0x0) = box30373_12_gram50_left :=
  run_from_zero row30373Orientation.signs 0 box30373_12_gram50_left

def box30373_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram50_left 0 0 0 9 (188249333941548) false).map Grid.toRows)
def box30373_12_gram51_left : Option (Grid 12) := box30373_12_gram51_leftRows.map Grid.ofRows
theorem box30373_12_gram51_left_eq : splitChild? row30373Orientation.signs box30373_12_gram50_left 0 0 0 9 (188249333941548) false = box30373_12_gram51_left := by decide +kernel

def box30373_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_12_gram50_left 0 0 0 9 (188249333941548) true).map Grid.toRows)
def box30373_12_gram51_right : Option (Grid 12) := box30373_12_gram51_rightRows.map Grid.ofRows
theorem box30373_12_gram51_right_eq : splitChild? row30373Orientation.signs box30373_12_gram50_left 0 0 0 9 (188249333941548) true = box30373_12_gram51_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
