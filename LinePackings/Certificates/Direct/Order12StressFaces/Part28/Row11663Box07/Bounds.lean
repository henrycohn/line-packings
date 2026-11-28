module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box11663_7_start : Option (Grid 12) := box11663_7_startRows.map Grid.ofRows
theorem box11663_7_start_eq : (some (angleStart row11663Pattern row11663Cuts (206373934487043, 206743370393976))) = box11663_7_start := by decide +kernel

def box11663_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_start.bind (run row11663Orientation.signs 11 0x3260a49595a4b4a99687a4957263b063603290414031))).map Grid.toRows)
def box11663_7_gram0_run0 : Option (Grid 12) := box11663_7_gram0_run0Rows.map Grid.ofRows
theorem box11663_7_gram0_run0_eq : (box11663_7_start.bind (run row11663Orientation.signs 11 0x3260a49595a4b4a99687a4957263b063603290414031)) = box11663_7_gram0_run0 := by decide +kernel

theorem box11663_7_gram0_run : box11663_7_start.bind (run row11663Orientation.signs 11 0x3260a49595a4b4a99687a4957263b063603290414031) = box11663_7_gram0_run0 :=
  box11663_7_gram0_run0_eq

def box11663_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram0_run0 0 0 0 11 (59242420837233) false).map Grid.toRows)
def box11663_7_gram0_left : Option (Grid 12) := box11663_7_gram0_leftRows.map Grid.ofRows
theorem box11663_7_gram0_left_eq : splitChild? row11663Orientation.signs box11663_7_gram0_run0 0 0 0 11 (59242420837233) false = box11663_7_gram0_left := by decide +kernel

def box11663_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram0_run0 0 0 0 11 (59242420837233) true).map Grid.toRows)
def box11663_7_gram0_right : Option (Grid 12) := box11663_7_gram0_rightRows.map Grid.ofRows
theorem box11663_7_gram0_right_eq : splitChild? row11663Orientation.signs box11663_7_gram0_run0 0 0 0 11 (59242420837233) true = box11663_7_gram0_right := by decide +kernel

theorem box11663_7_gram30_run : box11663_7_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram0_right

def box11663_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram0_right 0 0 3 11 (113944985933378) false).map Grid.toRows)
def box11663_7_gram30_left : Option (Grid 12) := box11663_7_gram30_leftRows.map Grid.ofRows
theorem box11663_7_gram30_left_eq : splitChild? row11663Orientation.signs box11663_7_gram0_right 0 0 3 11 (113944985933378) false = box11663_7_gram30_left := by decide +kernel

def box11663_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram0_right 0 0 3 11 (113944985933378) true).map Grid.toRows)
def box11663_7_gram30_right : Option (Grid 12) := box11663_7_gram30_rightRows.map Grid.ofRows
theorem box11663_7_gram30_right_eq : splitChild? row11663Orientation.signs box11663_7_gram0_right 0 0 3 11 (113944985933378) true = box11663_7_gram30_right := by decide +kernel

theorem box11663_7_gram31_run : box11663_7_gram30_left.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram30_left :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram30_left

def box11663_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram30_left 0 0 8 11 (-113944985933378) false).map Grid.toRows)
def box11663_7_gram31_left : Option (Grid 12) := box11663_7_gram31_leftRows.map Grid.ofRows
theorem box11663_7_gram31_left_eq : splitChild? row11663Orientation.signs box11663_7_gram30_left 0 0 8 11 (-113944985933378) false = box11663_7_gram31_left := by decide +kernel

def box11663_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram30_left 0 0 8 11 (-113944985933378) true).map Grid.toRows)
def box11663_7_gram31_right : Option (Grid 12) := box11663_7_gram31_rightRows.map Grid.ofRows
theorem box11663_7_gram31_right_eq : splitChild? row11663Orientation.signs box11663_7_gram30_left 0 0 8 11 (-113944985933378) true = box11663_7_gram31_right := by decide +kernel

theorem box11663_7_gram49_run : box11663_7_gram31_right.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram31_right :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram31_right

def box11663_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram31_right 0 0 0 11 (132992895615604) false).map Grid.toRows)
def box11663_7_gram49_left : Option (Grid 12) := box11663_7_gram49_leftRows.map Grid.ofRows
theorem box11663_7_gram49_left_eq : splitChild? row11663Orientation.signs box11663_7_gram31_right 0 0 0 11 (132992895615604) false = box11663_7_gram49_left := by decide +kernel

def box11663_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram31_right 0 0 0 11 (132992895615604) true).map Grid.toRows)
def box11663_7_gram49_right : Option (Grid 12) := box11663_7_gram49_rightRows.map Grid.ofRows
theorem box11663_7_gram49_right_eq : splitChild? row11663Orientation.signs box11663_7_gram31_right 0 0 0 11 (132992895615604) true = box11663_7_gram49_right := by decide +kernel

theorem box11663_7_gram50_run : box11663_7_gram49_left.bind (run row11663Orientation.signs 0 0x0) = box11663_7_gram49_left :=
  run_from_zero row11663Orientation.signs 0 box11663_7_gram49_left

def box11663_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram49_left 0 0 3 11 (67545793703079) false).map Grid.toRows)
def box11663_7_gram50_left : Option (Grid 12) := box11663_7_gram50_leftRows.map Grid.ofRows
theorem box11663_7_gram50_left_eq : splitChild? row11663Orientation.signs box11663_7_gram49_left 0 0 3 11 (67545793703079) false = box11663_7_gram50_left := by decide +kernel

def box11663_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram49_left 0 0 3 11 (67545793703079) true).map Grid.toRows)
def box11663_7_gram50_right : Option (Grid 12) := box11663_7_gram50_rightRows.map Grid.ofRows
theorem box11663_7_gram50_right_eq : splitChild? row11663Orientation.signs box11663_7_gram49_left 0 0 3 11 (67545793703079) true = box11663_7_gram50_right := by decide +kernel

def box11663_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_7_gram30_right.bind (run row11663Orientation.signs 5 0x93b66083a3b763b7b263))).map Grid.toRows)
def box11663_7_gram118_run0 : Option (Grid 12) := box11663_7_gram118_run0Rows.map Grid.ofRows
theorem box11663_7_gram118_run0_eq : (box11663_7_gram30_right.bind (run row11663Orientation.signs 5 0x93b66083a3b763b7b263)) = box11663_7_gram118_run0 := by decide +kernel

theorem box11663_7_gram118_run : box11663_7_gram30_right.bind (run row11663Orientation.signs 5 0x93b66083a3b763b7b263) = box11663_7_gram118_run0 :=
  box11663_7_gram118_run0_eq

def box11663_7_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram118_run0 0 0 0 11 (132992895615604) false).map Grid.toRows)
def box11663_7_gram118_left : Option (Grid 12) := box11663_7_gram118_leftRows.map Grid.ofRows
theorem box11663_7_gram118_left_eq : splitChild? row11663Orientation.signs box11663_7_gram118_run0 0 0 0 11 (132992895615604) false = box11663_7_gram118_left := by decide +kernel

def box11663_7_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_7_gram118_run0 0 0 0 11 (132992895615604) true).map Grid.toRows)
def box11663_7_gram118_right : Option (Grid 12) := box11663_7_gram118_rightRows.map Grid.ofRows
theorem box11663_7_gram118_right_eq : splitChild? row11663Orientation.signs box11663_7_gram118_run0 0 0 0 11 (132992895615604) true = box11663_7_gram118_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
