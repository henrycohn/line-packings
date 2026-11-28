module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (199376114722296, 199805979788291)))).map Grid.toRows)
def box36653_12_start : Option (Grid 11) := box36653_12_startRows.map Grid.ofRows
theorem box36653_12_start_eq : (some (angleStart row36653Pattern row36653Cuts (199376114722296, 199805979788291))) = box36653_12_start := by decide +kernel

def box36653_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_start.bind (run row36653Orientation.signs 3 0x603254a13260))).map Grid.toRows)
def box36653_12_gram0_run0 : Option (Grid 11) := box36653_12_gram0_run0Rows.map Grid.ofRows
theorem box36653_12_gram0_run0_eq : (box36653_12_start.bind (run row36653Orientation.signs 3 0x603254a13260)) = box36653_12_gram0_run0 := by decide +kernel

theorem box36653_12_gram0_run : box36653_12_start.bind (run row36653Orientation.signs 3 0x603254a13260) = box36653_12_gram0_run0 :=
  box36653_12_gram0_run0_eq

def box36653_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram0_run0 0 0 0 5 (100388837219630) false).map Grid.toRows)
def box36653_12_gram0_left : Option (Grid 11) := box36653_12_gram0_leftRows.map Grid.ofRows
theorem box36653_12_gram0_left_eq : splitChild? row36653Orientation.signs box36653_12_gram0_run0 0 0 0 5 (100388837219630) false = box36653_12_gram0_left := by decide +kernel

def box36653_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram0_run0 0 0 0 5 (100388837219630) true).map Grid.toRows)
def box36653_12_gram0_right : Option (Grid 11) := box36653_12_gram0_rightRows.map Grid.ofRows
theorem box36653_12_gram0_right_eq : splitChild? row36653Orientation.signs box36653_12_gram0_run0 0 0 0 5 (100388837219630) true = box36653_12_gram0_right := by decide +kernel

def box36653_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram0_left.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
def box36653_12_gram1_run0 : Option (Grid 11) := box36653_12_gram1_run0Rows.map Grid.ofRows
theorem box36653_12_gram1_run0_eq : (box36653_12_gram0_left.bind (run row36653Orientation.signs 1 0x5320)) = box36653_12_gram1_run0 := by decide +kernel

theorem box36653_12_gram1_run : box36653_12_gram0_left.bind (run row36653Orientation.signs 1 0x5320) = box36653_12_gram1_run0 :=
  box36653_12_gram1_run0_eq

def box36653_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram1_run0 0 0 0 8 (100388837219630) false).map Grid.toRows)
def box36653_12_gram1_left : Option (Grid 11) := box36653_12_gram1_leftRows.map Grid.ofRows
theorem box36653_12_gram1_left_eq : splitChild? row36653Orientation.signs box36653_12_gram1_run0 0 0 0 8 (100388837219630) false = box36653_12_gram1_left := by decide +kernel

def box36653_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram1_run0 0 0 0 8 (100388837219630) true).map Grid.toRows)
def box36653_12_gram1_right : Option (Grid 11) := box36653_12_gram1_rightRows.map Grid.ofRows
theorem box36653_12_gram1_right_eq : splitChild? row36653Orientation.signs box36653_12_gram1_run0 0 0 0 8 (100388837219630) true = box36653_12_gram1_right := by decide +kernel

def box36653_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_12_gram160_run0 : Option (Grid 11) := box36653_12_gram160_run0Rows.map Grid.ofRows
theorem box36653_12_gram160_run0_eq : (box36653_12_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_12_gram160_run0 := by decide +kernel

theorem box36653_12_gram160_run : box36653_12_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_12_gram160_run0 :=
  box36653_12_gram160_run0_eq

def box36653_12_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram160_run0 0 0 0 8 (100388837219630) false).map Grid.toRows)
def box36653_12_gram160_left : Option (Grid 11) := box36653_12_gram160_leftRows.map Grid.ofRows
theorem box36653_12_gram160_left_eq : splitChild? row36653Orientation.signs box36653_12_gram160_run0 0 0 0 8 (100388837219630) false = box36653_12_gram160_left := by decide +kernel

def box36653_12_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram160_run0 0 0 0 8 (100388837219630) true).map Grid.toRows)
def box36653_12_gram160_right : Option (Grid 11) := box36653_12_gram160_rightRows.map Grid.ofRows
theorem box36653_12_gram160_right_eq : splitChild? row36653Orientation.signs box36653_12_gram160_run0 0 0 0 8 (100388837219630) true = box36653_12_gram160_right := by decide +kernel

theorem box36653_12_gram161_run : box36653_12_gram160_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram160_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram160_left

def box36653_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram160_left 0 0 5 8 (-100388837219631) false).map Grid.toRows)
def box36653_12_gram161_left : Option (Grid 11) := box36653_12_gram161_leftRows.map Grid.ofRows
theorem box36653_12_gram161_left_eq : splitChild? row36653Orientation.signs box36653_12_gram160_left 0 0 5 8 (-100388837219631) false = box36653_12_gram161_left := by decide +kernel

def box36653_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram160_left 0 0 5 8 (-100388837219631) true).map Grid.toRows)
def box36653_12_gram161_right : Option (Grid 11) := box36653_12_gram161_rightRows.map Grid.ofRows
theorem box36653_12_gram161_right_eq : splitChild? row36653Orientation.signs box36653_12_gram160_left 0 0 5 8 (-100388837219631) true = box36653_12_gram161_right := by decide +kernel

theorem box36653_12_gram162_run : box36653_12_gram161_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram161_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram161_left

def box36653_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram161_left 0 0 0 5 (150097408503960) false).map Grid.toRows)
def box36653_12_gram162_left : Option (Grid 11) := box36653_12_gram162_leftRows.map Grid.ofRows
theorem box36653_12_gram162_left_eq : splitChild? row36653Orientation.signs box36653_12_gram161_left 0 0 0 5 (150097408503960) false = box36653_12_gram162_left := by decide +kernel

def box36653_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram161_left 0 0 0 5 (150097408503960) true).map Grid.toRows)
def box36653_12_gram162_right : Option (Grid 11) := box36653_12_gram162_rightRows.map Grid.ofRows
theorem box36653_12_gram162_right_eq : splitChild? row36653Orientation.signs box36653_12_gram161_left 0 0 0 5 (150097408503960) true = box36653_12_gram162_right := by decide +kernel

def box36653_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram162_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_12_gram214_run0 : Option (Grid 11) := box36653_12_gram214_run0Rows.map Grid.ofRows
theorem box36653_12_gram214_run0_eq : (box36653_12_gram162_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_12_gram214_run0 := by decide +kernel

theorem box36653_12_gram214_run : box36653_12_gram162_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_12_gram214_run0 :=
  box36653_12_gram214_run0_eq

def box36653_12_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram214_run0 0 0 0 8 (50680265935300) false).map Grid.toRows)
def box36653_12_gram214_left : Option (Grid 11) := box36653_12_gram214_leftRows.map Grid.ofRows
theorem box36653_12_gram214_left_eq : splitChild? row36653Orientation.signs box36653_12_gram214_run0 0 0 0 8 (50680265935300) false = box36653_12_gram214_left := by decide +kernel

def box36653_12_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram214_run0 0 0 0 8 (50680265935300) true).map Grid.toRows)
def box36653_12_gram214_right : Option (Grid 11) := box36653_12_gram214_rightRows.map Grid.ofRows
theorem box36653_12_gram214_right_eq : splitChild? row36653Orientation.signs box36653_12_gram214_run0 0 0 0 8 (50680265935300) true = box36653_12_gram214_right := by decide +kernel

theorem box36653_12_gram248_run : box36653_12_gram214_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram214_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram214_right

def box36653_12_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram214_right 0 0 5 8 (-150097408503961) false).map Grid.toRows)
def box36653_12_gram248_left : Option (Grid 11) := box36653_12_gram248_leftRows.map Grid.ofRows
theorem box36653_12_gram248_left_eq : splitChild? row36653Orientation.signs box36653_12_gram214_right 0 0 5 8 (-150097408503961) false = box36653_12_gram248_left := by decide +kernel

def box36653_12_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram214_right 0 0 5 8 (-150097408503961) true).map Grid.toRows)
def box36653_12_gram248_right : Option (Grid 11) := box36653_12_gram248_rightRows.map Grid.ofRows
theorem box36653_12_gram248_right_eq : splitChild? row36653Orientation.signs box36653_12_gram214_right 0 0 5 8 (-150097408503961) true = box36653_12_gram248_right := by decide +kernel

theorem box36653_12_gram254_run : box36653_12_gram248_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram248_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram248_right

def box36653_12_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram248_right 0 0 0 5 (174951694146125) false).map Grid.toRows)
def box36653_12_gram254_left : Option (Grid 11) := box36653_12_gram254_leftRows.map Grid.ofRows
theorem box36653_12_gram254_left_eq : splitChild? row36653Orientation.signs box36653_12_gram248_right 0 0 0 5 (174951694146125) false = box36653_12_gram254_left := by decide +kernel

def box36653_12_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram248_right 0 0 0 5 (174951694146125) true).map Grid.toRows)
def box36653_12_gram254_right : Option (Grid 11) := box36653_12_gram254_rightRows.map Grid.ofRows
theorem box36653_12_gram254_right_eq : splitChild? row36653Orientation.signs box36653_12_gram248_right 0 0 0 5 (174951694146125) true = box36653_12_gram254_right := by decide +kernel

theorem box36653_12_gram307_run : box36653_12_gram161_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram161_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram161_right

def box36653_12_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram161_right 0 0 0 5 (150097408503960) false).map Grid.toRows)
def box36653_12_gram307_left : Option (Grid 11) := box36653_12_gram307_leftRows.map Grid.ofRows
theorem box36653_12_gram307_left_eq : splitChild? row36653Orientation.signs box36653_12_gram161_right 0 0 0 5 (150097408503960) false = box36653_12_gram307_left := by decide +kernel

def box36653_12_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram161_right 0 0 0 5 (150097408503960) true).map Grid.toRows)
def box36653_12_gram307_right : Option (Grid 11) := box36653_12_gram307_rightRows.map Grid.ofRows
theorem box36653_12_gram307_right_eq : splitChild? row36653Orientation.signs box36653_12_gram161_right 0 0 0 5 (150097408503960) true = box36653_12_gram307_right := by decide +kernel

def box36653_12_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram307_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_12_gram339_run0 : Option (Grid 11) := box36653_12_gram339_run0Rows.map Grid.ofRows
theorem box36653_12_gram339_run0_eq : (box36653_12_gram307_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_12_gram339_run0 := by decide +kernel

theorem box36653_12_gram339_run : box36653_12_gram307_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_12_gram339_run0 :=
  box36653_12_gram339_run0_eq

def box36653_12_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram339_run0 0 0 5 8 (-50680265935301) false).map Grid.toRows)
def box36653_12_gram339_left : Option (Grid 11) := box36653_12_gram339_leftRows.map Grid.ofRows
theorem box36653_12_gram339_left_eq : splitChild? row36653Orientation.signs box36653_12_gram339_run0 0 0 5 8 (-50680265935301) false = box36653_12_gram339_left := by decide +kernel

def box36653_12_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram339_run0 0 0 5 8 (-50680265935301) true).map Grid.toRows)
def box36653_12_gram339_right : Option (Grid 11) := box36653_12_gram339_rightRows.map Grid.ofRows
theorem box36653_12_gram339_right_eq : splitChild? row36653Orientation.signs box36653_12_gram339_run0 0 0 5 8 (-50680265935301) true = box36653_12_gram339_right := by decide +kernel

theorem box36653_12_gram340_run : box36653_12_gram339_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram339_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram339_left

def box36653_12_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram339_left 0 0 0 8 (50680265935300) false).map Grid.toRows)
def box36653_12_gram340_left : Option (Grid 11) := box36653_12_gram340_leftRows.map Grid.ofRows
theorem box36653_12_gram340_left_eq : splitChild? row36653Orientation.signs box36653_12_gram339_left 0 0 0 8 (50680265935300) false = box36653_12_gram340_left := by decide +kernel

def box36653_12_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram339_left 0 0 0 8 (50680265935300) true).map Grid.toRows)
def box36653_12_gram340_right : Option (Grid 11) := box36653_12_gram340_rightRows.map Grid.ofRows
theorem box36653_12_gram340_right_eq : splitChild? row36653Orientation.signs box36653_12_gram339_left 0 0 0 8 (50680265935300) true = box36653_12_gram340_right := by decide +kernel

theorem box36653_12_gram426_run : box36653_12_gram160_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram160_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram160_right

def box36653_12_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram160_right 0 0 5 8 (-100388837219631) false).map Grid.toRows)
def box36653_12_gram426_left : Option (Grid 11) := box36653_12_gram426_leftRows.map Grid.ofRows
theorem box36653_12_gram426_left_eq : splitChild? row36653Orientation.signs box36653_12_gram160_right 0 0 5 8 (-100388837219631) false = box36653_12_gram426_left := by decide +kernel

def box36653_12_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram160_right 0 0 5 8 (-100388837219631) true).map Grid.toRows)
def box36653_12_gram426_right : Option (Grid 11) := box36653_12_gram426_rightRows.map Grid.ofRows
theorem box36653_12_gram426_right_eq : splitChild? row36653Orientation.signs box36653_12_gram160_right 0 0 5 8 (-100388837219631) true = box36653_12_gram426_right := by decide +kernel

theorem box36653_12_gram486_run : box36653_12_gram426_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram426_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram426_right

def box36653_12_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram426_right 0 0 0 5 (150097408503960) false).map Grid.toRows)
def box36653_12_gram486_left : Option (Grid 11) := box36653_12_gram486_leftRows.map Grid.ofRows
theorem box36653_12_gram486_left_eq : splitChild? row36653Orientation.signs box36653_12_gram426_right 0 0 0 5 (150097408503960) false = box36653_12_gram486_left := by decide +kernel

def box36653_12_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram426_right 0 0 0 5 (150097408503960) true).map Grid.toRows)
def box36653_12_gram486_right : Option (Grid 11) := box36653_12_gram486_rightRows.map Grid.ofRows
theorem box36653_12_gram486_right_eq : splitChild? row36653Orientation.signs box36653_12_gram426_right 0 0 0 5 (150097408503960) true = box36653_12_gram486_right := by decide +kernel

def box36653_12_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram486_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_12_gram546_run0 : Option (Grid 11) := box36653_12_gram546_run0Rows.map Grid.ofRows
theorem box36653_12_gram546_run0_eq : (box36653_12_gram486_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_12_gram546_run0 := by decide +kernel

theorem box36653_12_gram546_run : box36653_12_gram486_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_12_gram546_run0 :=
  box36653_12_gram546_run0_eq

def box36653_12_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram546_run0 0 0 0 8 (150097408503960) false).map Grid.toRows)
def box36653_12_gram546_left : Option (Grid 11) := box36653_12_gram546_leftRows.map Grid.ofRows
theorem box36653_12_gram546_left_eq : splitChild? row36653Orientation.signs box36653_12_gram546_run0 0 0 0 8 (150097408503960) false = box36653_12_gram546_left := by decide +kernel

def box36653_12_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram546_run0 0 0 0 8 (150097408503960) true).map Grid.toRows)
def box36653_12_gram546_right : Option (Grid 11) := box36653_12_gram546_rightRows.map Grid.ofRows
theorem box36653_12_gram546_right_eq : splitChild? row36653Orientation.signs box36653_12_gram546_run0 0 0 0 8 (150097408503960) true = box36653_12_gram546_right := by decide +kernel

def box36653_12_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram546_left.bind (run row36653Orientation.signs 1 0x3180))).map Grid.toRows)
def box36653_12_gram547_run0 : Option (Grid 11) := box36653_12_gram547_run0Rows.map Grid.ofRows
theorem box36653_12_gram547_run0_eq : (box36653_12_gram546_left.bind (run row36653Orientation.signs 1 0x3180)) = box36653_12_gram547_run0 := by decide +kernel

theorem box36653_12_gram547_run : box36653_12_gram546_left.bind (run row36653Orientation.signs 1 0x3180) = box36653_12_gram547_run0 :=
  box36653_12_gram547_run0_eq

def box36653_12_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram547_run0 0 0 5 8 (-50680265935301) false).map Grid.toRows)
def box36653_12_gram547_left : Option (Grid 11) := box36653_12_gram547_leftRows.map Grid.ofRows
theorem box36653_12_gram547_left_eq : splitChild? row36653Orientation.signs box36653_12_gram547_run0 0 0 5 8 (-50680265935301) false = box36653_12_gram547_left := by decide +kernel

def box36653_12_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram547_run0 0 0 5 8 (-50680265935301) true).map Grid.toRows)
def box36653_12_gram547_right : Option (Grid 11) := box36653_12_gram547_rightRows.map Grid.ofRows
theorem box36653_12_gram547_right_eq : splitChild? row36653Orientation.signs box36653_12_gram547_run0 0 0 5 8 (-50680265935301) true = box36653_12_gram547_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
