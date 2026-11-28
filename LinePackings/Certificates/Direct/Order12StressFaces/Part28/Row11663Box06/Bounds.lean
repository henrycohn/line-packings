module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box11663_6_start : Option (Grid 12) := box11663_6_startRows.map Grid.ofRows
theorem box11663_6_start_eq : (some (angleStart row11663Pattern row11663Cuts (206004498580110, 206373934487043))) = box11663_6_start := by decide +kernel

def box11663_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_start.bind (run row11663Orientation.signs 8 0x3260b4a9968795a4b063603290414031))).map Grid.toRows)
def box11663_6_gram0_run0 : Option (Grid 12) := box11663_6_gram0_run0Rows.map Grid.ofRows
theorem box11663_6_gram0_run0_eq : (box11663_6_start.bind (run row11663Orientation.signs 8 0x3260b4a9968795a4b063603290414031)) = box11663_6_gram0_run0 := by decide +kernel

theorem box11663_6_gram0_run : box11663_6_start.bind (run row11663Orientation.signs 8 0x3260b4a9968795a4b063603290414031) = box11663_6_gram0_run0 :=
  box11663_6_gram0_run0_eq

def box11663_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram0_run0 0 0 0 11 (57379812656762) false).map Grid.toRows)
def box11663_6_gram0_left : Option (Grid 12) := box11663_6_gram0_leftRows.map Grid.ofRows
theorem box11663_6_gram0_left_eq : splitChild? row11663Orientation.signs box11663_6_gram0_run0 0 0 0 11 (57379812656762) false = box11663_6_gram0_left := by decide +kernel

def box11663_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram0_run0 0 0 0 11 (57379812656762) true).map Grid.toRows)
def box11663_6_gram0_right : Option (Grid 12) := box11663_6_gram0_rightRows.map Grid.ofRows
theorem box11663_6_gram0_right_eq : splitChild? row11663Orientation.signs box11663_6_gram0_run0 0 0 0 11 (57379812656762) true = box11663_6_gram0_right := by decide +kernel

theorem box11663_6_gram30_run : box11663_6_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram0_right

def box11663_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram0_right 0 0 3 11 (113219021286510) false).map Grid.toRows)
def box11663_6_gram30_left : Option (Grid 12) := box11663_6_gram30_leftRows.map Grid.ofRows
theorem box11663_6_gram30_left_eq : splitChild? row11663Orientation.signs box11663_6_gram0_right 0 0 3 11 (113219021286510) false = box11663_6_gram30_left := by decide +kernel

def box11663_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram0_right 0 0 3 11 (113219021286510) true).map Grid.toRows)
def box11663_6_gram30_right : Option (Grid 12) := box11663_6_gram30_rightRows.map Grid.ofRows
theorem box11663_6_gram30_right_eq : splitChild? row11663Orientation.signs box11663_6_gram0_right 0 0 3 11 (113219021286510) true = box11663_6_gram30_right := by decide +kernel

theorem box11663_6_gram31_run : box11663_6_gram30_left.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram30_left :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram30_left

def box11663_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram30_left 0 0 8 11 (-113219021286511) false).map Grid.toRows)
def box11663_6_gram31_left : Option (Grid 12) := box11663_6_gram31_leftRows.map Grid.ofRows
theorem box11663_6_gram31_left_eq : splitChild? row11663Orientation.signs box11663_6_gram30_left 0 0 8 11 (-113219021286511) false = box11663_6_gram31_left := by decide +kernel

def box11663_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram30_left 0 0 8 11 (-113219021286511) true).map Grid.toRows)
def box11663_6_gram31_right : Option (Grid 12) := box11663_6_gram31_rightRows.map Grid.ofRows
theorem box11663_6_gram31_right_eq : splitChild? row11663Orientation.signs box11663_6_gram30_left 0 0 8 11 (-113219021286511) true = box11663_6_gram31_right := by decide +kernel

theorem box11663_6_gram51_run : box11663_6_gram31_right.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram31_right :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram31_right

def box11663_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram31_right 0 0 0 11 (131876873571902) false).map Grid.toRows)
def box11663_6_gram51_left : Option (Grid 12) := box11663_6_gram51_leftRows.map Grid.ofRows
theorem box11663_6_gram51_left_eq : splitChild? row11663Orientation.signs box11663_6_gram31_right 0 0 0 11 (131876873571902) false = box11663_6_gram51_left := by decide +kernel

def box11663_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram31_right 0 0 0 11 (131876873571902) true).map Grid.toRows)
def box11663_6_gram51_right : Option (Grid 12) := box11663_6_gram51_rightRows.map Grid.ofRows
theorem box11663_6_gram51_right_eq : splitChild? row11663Orientation.signs box11663_6_gram31_right 0 0 0 11 (131876873571902) true = box11663_6_gram51_right := by decide +kernel

def box11663_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram30_right.bind (run row11663Orientation.signs 4 0x6083a3b763b7b263))).map Grid.toRows)
def box11663_6_gram114_run0 : Option (Grid 12) := box11663_6_gram114_run0Rows.map Grid.ofRows
theorem box11663_6_gram114_run0_eq : (box11663_6_gram30_right.bind (run row11663Orientation.signs 4 0x6083a3b763b7b263)) = box11663_6_gram114_run0 := by decide +kernel

theorem box11663_6_gram114_run : box11663_6_gram30_right.bind (run row11663Orientation.signs 4 0x6083a3b763b7b263) = box11663_6_gram114_run0 :=
  box11663_6_gram114_run0_eq

def box11663_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram114_run0 0 0 0 11 (131876873571902) false).map Grid.toRows)
def box11663_6_gram114_left : Option (Grid 12) := box11663_6_gram114_leftRows.map Grid.ofRows
theorem box11663_6_gram114_left_eq : splitChild? row11663Orientation.signs box11663_6_gram114_run0 0 0 0 11 (131876873571902) false = box11663_6_gram114_left := by decide +kernel

def box11663_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram114_run0 0 0 0 11 (131876873571902) true).map Grid.toRows)
def box11663_6_gram114_right : Option (Grid 12) := box11663_6_gram114_rightRows.map Grid.ofRows
theorem box11663_6_gram114_right_eq : splitChild? row11663Orientation.signs box11663_6_gram114_run0 0 0 0 11 (131876873571902) true = box11663_6_gram114_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
