module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (199376114722296, 199805979788291)))).map Grid.toRows)
def box36647_12_start : Option (Grid 11) := box36647_12_startRows.map Grid.ofRows
theorem box36647_12_start_eq : (some (angleStart row36647Pattern row36647Cuts (199376114722296, 199805979788291))) = box36647_12_start := by decide +kernel

def box36647_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_start.bind (run row36647Orientation.signs 2 0x63723270))).map Grid.toRows)
def box36647_12_gram0_run0 : Option (Grid 11) := box36647_12_gram0_run0Rows.map Grid.ofRows
theorem box36647_12_gram0_run0_eq : (box36647_12_start.bind (run row36647Orientation.signs 2 0x63723270)) = box36647_12_gram0_run0 := by decide +kernel

theorem box36647_12_gram0_run : box36647_12_start.bind (run row36647Orientation.signs 2 0x63723270) = box36647_12_gram0_run0 :=
  box36647_12_gram0_run0_eq

def box36647_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram0_run0 0 0 4 5 (100388837219630) false).map Grid.toRows)
def box36647_12_gram0_left : Option (Grid 11) := box36647_12_gram0_leftRows.map Grid.ofRows
theorem box36647_12_gram0_left_eq : splitChild? row36647Orientation.signs box36647_12_gram0_run0 0 0 4 5 (100388837219630) false = box36647_12_gram0_left := by decide +kernel

def box36647_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram0_run0 0 0 4 5 (100388837219630) true).map Grid.toRows)
def box36647_12_gram0_right : Option (Grid 11) := box36647_12_gram0_rightRows.map Grid.ofRows
theorem box36647_12_gram0_right_eq : splitChild? row36647Orientation.signs box36647_12_gram0_run0 0 0 4 5 (100388837219630) true = box36647_12_gram0_right := by decide +kernel

def box36647_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram0_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_12_gram1_run0 : Option (Grid 11) := box36647_12_gram1_run0Rows.map Grid.ofRows
theorem box36647_12_gram1_run0_eq : (box36647_12_gram0_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_12_gram1_run0 := by decide +kernel

theorem box36647_12_gram1_run : box36647_12_gram0_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_12_gram1_run0 :=
  box36647_12_gram1_run0_eq

def box36647_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram1_run0 0 0 4 6 (-100388837219631) false).map Grid.toRows)
def box36647_12_gram1_left : Option (Grid 11) := box36647_12_gram1_leftRows.map Grid.ofRows
theorem box36647_12_gram1_left_eq : splitChild? row36647Orientation.signs box36647_12_gram1_run0 0 0 4 6 (-100388837219631) false = box36647_12_gram1_left := by decide +kernel

def box36647_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram1_run0 0 0 4 6 (-100388837219631) true).map Grid.toRows)
def box36647_12_gram1_right : Option (Grid 11) := box36647_12_gram1_rightRows.map Grid.ofRows
theorem box36647_12_gram1_right_eq : splitChild? row36647Orientation.signs box36647_12_gram1_run0 0 0 4 6 (-100388837219631) true = box36647_12_gram1_right := by decide +kernel

theorem box36647_12_gram2_run : box36647_12_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram1_left

def box36647_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram1_left 0 0 5 6 (100388837219630) false).map Grid.toRows)
def box36647_12_gram2_left : Option (Grid 11) := box36647_12_gram2_leftRows.map Grid.ofRows
theorem box36647_12_gram2_left_eq : splitChild? row36647Orientation.signs box36647_12_gram1_left 0 0 5 6 (100388837219630) false = box36647_12_gram2_left := by decide +kernel

def box36647_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram1_left 0 0 5 6 (100388837219630) true).map Grid.toRows)
def box36647_12_gram2_right : Option (Grid 11) := box36647_12_gram2_rightRows.map Grid.ofRows
theorem box36647_12_gram2_right_eq : splitChild? row36647Orientation.signs box36647_12_gram1_left 0 0 5 6 (100388837219630) true = box36647_12_gram2_right := by decide +kernel

def box36647_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_12_gram3_run0 : Option (Grid 11) := box36647_12_gram3_run0Rows.map Grid.ofRows
theorem box36647_12_gram3_run0_eq : (box36647_12_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_12_gram3_run0 := by decide +kernel

theorem box36647_12_gram3_run : box36647_12_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_12_gram3_run0 :=
  box36647_12_gram3_run0_eq

def box36647_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram3_run0 0 0 4 5 (50680265935300) false).map Grid.toRows)
def box36647_12_gram3_left : Option (Grid 11) := box36647_12_gram3_leftRows.map Grid.ofRows
theorem box36647_12_gram3_left_eq : splitChild? row36647Orientation.signs box36647_12_gram3_run0 0 0 4 5 (50680265935300) false = box36647_12_gram3_left := by decide +kernel

def box36647_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram3_run0 0 0 4 5 (50680265935300) true).map Grid.toRows)
def box36647_12_gram3_right : Option (Grid 11) := box36647_12_gram3_rightRows.map Grid.ofRows
theorem box36647_12_gram3_right_eq : splitChild? row36647Orientation.signs box36647_12_gram3_run0 0 0 4 5 (50680265935300) true = box36647_12_gram3_right := by decide +kernel

theorem box36647_12_gram4_run : box36647_12_gram3_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram3_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram3_left

def box36647_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram3_left 0 0 4 6 (-150097408503961) false).map Grid.toRows)
def box36647_12_gram4_left : Option (Grid 11) := box36647_12_gram4_leftRows.map Grid.ofRows
theorem box36647_12_gram4_left_eq : splitChild? row36647Orientation.signs box36647_12_gram3_left 0 0 4 6 (-150097408503961) false = box36647_12_gram4_left := by decide +kernel

def box36647_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram3_left 0 0 4 6 (-150097408503961) true).map Grid.toRows)
def box36647_12_gram4_right : Option (Grid 11) := box36647_12_gram4_rightRows.map Grid.ofRows
theorem box36647_12_gram4_right_eq : splitChild? row36647Orientation.signs box36647_12_gram3_left 0 0 4 6 (-150097408503961) true = box36647_12_gram4_right := by decide +kernel

def box36647_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram4_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
def box36647_12_gram5_run0 : Option (Grid 11) := box36647_12_gram5_run0Rows.map Grid.ofRows
theorem box36647_12_gram5_run0_eq : (box36647_12_gram4_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_12_gram5_run0 := by decide +kernel

theorem box36647_12_gram5_run : box36647_12_gram4_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_12_gram5_run0 :=
  box36647_12_gram5_run0_eq

def box36647_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram5_run0 0 0 5 6 (50680265935300) false).map Grid.toRows)
def box36647_12_gram5_left : Option (Grid 11) := box36647_12_gram5_leftRows.map Grid.ofRows
theorem box36647_12_gram5_left_eq : splitChild? row36647Orientation.signs box36647_12_gram5_run0 0 0 5 6 (50680265935300) false = box36647_12_gram5_left := by decide +kernel

def box36647_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram5_run0 0 0 5 6 (50680265935300) true).map Grid.toRows)
def box36647_12_gram5_right : Option (Grid 11) := box36647_12_gram5_rightRows.map Grid.ofRows
theorem box36647_12_gram5_right_eq : splitChild? row36647Orientation.signs box36647_12_gram5_run0 0 0 5 6 (50680265935300) true = box36647_12_gram5_right := by decide +kernel

theorem box36647_12_gram23_run : box36647_12_gram5_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram5_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram5_right

def box36647_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram5_right 0 0 4 5 (25825980293135) false).map Grid.toRows)
def box36647_12_gram23_left : Option (Grid 11) := box36647_12_gram23_leftRows.map Grid.ofRows
theorem box36647_12_gram23_left_eq : splitChild? row36647Orientation.signs box36647_12_gram5_right 0 0 4 5 (25825980293135) false = box36647_12_gram23_left := by decide +kernel

def box36647_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram5_right 0 0 4 5 (25825980293135) true).map Grid.toRows)
def box36647_12_gram23_right : Option (Grid 11) := box36647_12_gram23_rightRows.map Grid.ofRows
theorem box36647_12_gram23_right_eq : splitChild? row36647Orientation.signs box36647_12_gram5_right 0 0 4 5 (25825980293135) true = box36647_12_gram23_right := by decide +kernel

def box36647_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram23_left.bind (run row36647Orientation.signs 4 0x91549564a4519541))).map Grid.toRows)
def box36647_12_gram24_run0 : Option (Grid 11) := box36647_12_gram24_run0Rows.map Grid.ofRows
theorem box36647_12_gram24_run0_eq : (box36647_12_gram23_left.bind (run row36647Orientation.signs 4 0x91549564a4519541)) = box36647_12_gram24_run0 := by decide +kernel

theorem box36647_12_gram24_run : box36647_12_gram23_left.bind (run row36647Orientation.signs 4 0x91549564a4519541) = box36647_12_gram24_run0 :=
  box36647_12_gram24_run0_eq

def box36647_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram24_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram24_left : Option (Grid 11) := box36647_12_gram24_leftRows.map Grid.ofRows
theorem box36647_12_gram24_left_eq : splitChild? row36647Orientation.signs box36647_12_gram24_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram24_left := by decide +kernel

def box36647_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram24_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram24_right : Option (Grid 11) := box36647_12_gram24_rightRows.map Grid.ofRows
theorem box36647_12_gram24_right_eq : splitChild? row36647Orientation.signs box36647_12_gram24_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram24_right := by decide +kernel

def box36647_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram23_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
def box36647_12_gram57_run0 : Option (Grid 11) := box36647_12_gram57_run0Rows.map Grid.ofRows
theorem box36647_12_gram57_run0_eq : (box36647_12_gram23_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_12_gram57_run0 := by decide +kernel

theorem box36647_12_gram57_run : box36647_12_gram23_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_12_gram57_run0 :=
  box36647_12_gram57_run0_eq

def box36647_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram57_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram57_left : Option (Grid 11) := box36647_12_gram57_leftRows.map Grid.ofRows
theorem box36647_12_gram57_left_eq : splitChild? row36647Orientation.signs box36647_12_gram57_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram57_left := by decide +kernel

def box36647_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram57_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram57_right : Option (Grid 11) := box36647_12_gram57_rightRows.map Grid.ofRows
theorem box36647_12_gram57_right_eq : splitChild? row36647Orientation.signs box36647_12_gram57_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram57_right := by decide +kernel

def box36647_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram57_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564))).map Grid.toRows)
def box36647_12_gram58_run0 : Option (Grid 11) := box36647_12_gram58_run0Rows.map Grid.ofRows
theorem box36647_12_gram58_run0_eq : (box36647_12_gram57_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564)) = box36647_12_gram58_run0 := by decide +kernel

theorem box36647_12_gram58_run : box36647_12_gram57_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564) = box36647_12_gram58_run0 :=
  box36647_12_gram58_run0_eq

def box36647_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram58_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
def box36647_12_gram58_left : Option (Grid 11) := box36647_12_gram58_leftRows.map Grid.ofRows
theorem box36647_12_gram58_left_eq : splitChild? row36647Orientation.signs box36647_12_gram58_run0 0 0 5 6 (75534551577465) false = box36647_12_gram58_left := by decide +kernel

def box36647_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram58_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
def box36647_12_gram58_right : Option (Grid 11) := box36647_12_gram58_rightRows.map Grid.ofRows
theorem box36647_12_gram58_right_eq : splitChild? row36647Orientation.signs box36647_12_gram58_run0 0 0 5 6 (75534551577465) true = box36647_12_gram58_right := by decide +kernel

def box36647_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
def box36647_12_gram104_run0 : Option (Grid 11) := box36647_12_gram104_run0Rows.map Grid.ofRows
theorem box36647_12_gram104_run0_eq : (box36647_12_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_12_gram104_run0 := by decide +kernel

theorem box36647_12_gram104_run : box36647_12_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_12_gram104_run0 :=
  box36647_12_gram104_run0_eq

def box36647_12_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram104_run0 0 0 5 6 (50680265935300) false).map Grid.toRows)
def box36647_12_gram104_left : Option (Grid 11) := box36647_12_gram104_leftRows.map Grid.ofRows
theorem box36647_12_gram104_left_eq : splitChild? row36647Orientation.signs box36647_12_gram104_run0 0 0 5 6 (50680265935300) false = box36647_12_gram104_left := by decide +kernel

def box36647_12_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram104_run0 0 0 5 6 (50680265935300) true).map Grid.toRows)
def box36647_12_gram104_right : Option (Grid 11) := box36647_12_gram104_rightRows.map Grid.ofRows
theorem box36647_12_gram104_right_eq : splitChild? row36647Orientation.signs box36647_12_gram104_run0 0 0 5 6 (50680265935300) true = box36647_12_gram104_right := by decide +kernel

theorem box36647_12_gram131_run : box36647_12_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram3_right

def box36647_12_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram3_right 0 0 4 6 (-150097408503961) false).map Grid.toRows)
def box36647_12_gram131_left : Option (Grid 11) := box36647_12_gram131_leftRows.map Grid.ofRows
theorem box36647_12_gram131_left_eq : splitChild? row36647Orientation.signs box36647_12_gram3_right 0 0 4 6 (-150097408503961) false = box36647_12_gram131_left := by decide +kernel

def box36647_12_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram3_right 0 0 4 6 (-150097408503961) true).map Grid.toRows)
def box36647_12_gram131_right : Option (Grid 11) := box36647_12_gram131_rightRows.map Grid.ofRows
theorem box36647_12_gram131_right_eq : splitChild? row36647Orientation.signs box36647_12_gram3_right 0 0 4 6 (-150097408503961) true = box36647_12_gram131_right := by decide +kernel

def box36647_12_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram131_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_12_gram132_run0 : Option (Grid 11) := box36647_12_gram132_run0Rows.map Grid.ofRows
theorem box36647_12_gram132_run0_eq : (box36647_12_gram131_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_12_gram132_run0 := by decide +kernel

theorem box36647_12_gram132_run : box36647_12_gram131_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_12_gram132_run0 :=
  box36647_12_gram132_run0_eq

def box36647_12_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram132_run0 0 0 5 6 (50680265935300) false).map Grid.toRows)
def box36647_12_gram132_left : Option (Grid 11) := box36647_12_gram132_leftRows.map Grid.ofRows
theorem box36647_12_gram132_left_eq : splitChild? row36647Orientation.signs box36647_12_gram132_run0 0 0 5 6 (50680265935300) false = box36647_12_gram132_left := by decide +kernel

def box36647_12_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram132_run0 0 0 5 6 (50680265935300) true).map Grid.toRows)
def box36647_12_gram132_right : Option (Grid 11) := box36647_12_gram132_rightRows.map Grid.ofRows
theorem box36647_12_gram132_right_eq : splitChild? row36647Orientation.signs box36647_12_gram132_run0 0 0 5 6 (50680265935300) true = box36647_12_gram132_right := by decide +kernel

theorem box36647_12_gram154_run : box36647_12_gram132_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram132_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram132_right

def box36647_12_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram132_right 0 0 4 5 (75534551577465) false).map Grid.toRows)
def box36647_12_gram154_left : Option (Grid 11) := box36647_12_gram154_leftRows.map Grid.ofRows
theorem box36647_12_gram154_left_eq : splitChild? row36647Orientation.signs box36647_12_gram132_right 0 0 4 5 (75534551577465) false = box36647_12_gram154_left := by decide +kernel

def box36647_12_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram132_right 0 0 4 5 (75534551577465) true).map Grid.toRows)
def box36647_12_gram154_right : Option (Grid 11) := box36647_12_gram154_rightRows.map Grid.ofRows
theorem box36647_12_gram154_right_eq : splitChild? row36647Orientation.signs box36647_12_gram132_right 0 0 4 5 (75534551577465) true = box36647_12_gram154_right := by decide +kernel

theorem box36647_12_gram155_run : box36647_12_gram154_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram154_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram154_left

def box36647_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram154_left 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram155_left : Option (Grid 11) := box36647_12_gram155_leftRows.map Grid.ofRows
theorem box36647_12_gram155_left_eq : splitChild? row36647Orientation.signs box36647_12_gram154_left 0 0 4 6 (-174951694146126) false = box36647_12_gram155_left := by decide +kernel

def box36647_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram154_left 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram155_right : Option (Grid 11) := box36647_12_gram155_rightRows.map Grid.ofRows
theorem box36647_12_gram155_right_eq : splitChild? row36647Orientation.signs box36647_12_gram154_left 0 0 4 6 (-174951694146126) true = box36647_12_gram155_right := by decide +kernel

def box36647_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram155_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564))).map Grid.toRows)
def box36647_12_gram156_run0 : Option (Grid 11) := box36647_12_gram156_run0Rows.map Grid.ofRows
theorem box36647_12_gram156_run0_eq : (box36647_12_gram155_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564)) = box36647_12_gram156_run0 := by decide +kernel

theorem box36647_12_gram156_run : box36647_12_gram155_left.bind (run row36647Orientation.signs 6 0x6194915442a6a49686949564) = box36647_12_gram156_run0 :=
  box36647_12_gram156_run0_eq

def box36647_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram156_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
def box36647_12_gram156_left : Option (Grid 11) := box36647_12_gram156_leftRows.map Grid.ofRows
theorem box36647_12_gram156_left_eq : splitChild? row36647Orientation.signs box36647_12_gram156_run0 0 0 5 6 (75534551577465) false = box36647_12_gram156_left := by decide +kernel

def box36647_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram156_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
def box36647_12_gram156_right : Option (Grid 11) := box36647_12_gram156_rightRows.map Grid.ofRows
theorem box36647_12_gram156_right_eq : splitChild? row36647Orientation.signs box36647_12_gram156_run0 0 0 5 6 (75534551577465) true = box36647_12_gram156_right := by decide +kernel

theorem box36647_12_gram204_run : box36647_12_gram154_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram154_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram154_right

def box36647_12_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram154_right 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram204_left : Option (Grid 11) := box36647_12_gram204_leftRows.map Grid.ofRows
theorem box36647_12_gram204_left_eq : splitChild? row36647Orientation.signs box36647_12_gram154_right 0 0 4 6 (-174951694146126) false = box36647_12_gram204_left := by decide +kernel

def box36647_12_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram154_right 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram204_right : Option (Grid 11) := box36647_12_gram204_rightRows.map Grid.ofRows
theorem box36647_12_gram204_right_eq : splitChild? row36647Orientation.signs box36647_12_gram154_right 0 0 4 6 (-174951694146126) true = box36647_12_gram204_right := by decide +kernel

def box36647_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram204_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_12_gram205_run0 : Option (Grid 11) := box36647_12_gram205_run0Rows.map Grid.ofRows
theorem box36647_12_gram205_run0_eq : (box36647_12_gram204_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_12_gram205_run0 := by decide +kernel

theorem box36647_12_gram205_run : box36647_12_gram204_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_12_gram205_run0 :=
  box36647_12_gram205_run0_eq

def box36647_12_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram205_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
def box36647_12_gram205_left : Option (Grid 11) := box36647_12_gram205_leftRows.map Grid.ofRows
theorem box36647_12_gram205_left_eq : splitChild? row36647Orientation.signs box36647_12_gram205_run0 0 0 5 6 (75534551577465) false = box36647_12_gram205_left := by decide +kernel

def box36647_12_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram205_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
def box36647_12_gram205_right : Option (Grid 11) := box36647_12_gram205_rightRows.map Grid.ofRows
theorem box36647_12_gram205_right_eq : splitChild? row36647Orientation.signs box36647_12_gram205_run0 0 0 5 6 (75534551577465) true = box36647_12_gram205_right := by decide +kernel

def box36647_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram2_right.bind (run row36647Orientation.signs 1 0x5062))).map Grid.toRows)
def box36647_12_gram252_run0 : Option (Grid 11) := box36647_12_gram252_run0Rows.map Grid.ofRows
theorem box36647_12_gram252_run0_eq : (box36647_12_gram2_right.bind (run row36647Orientation.signs 1 0x5062)) = box36647_12_gram252_run0 := by decide +kernel

theorem box36647_12_gram252_run : box36647_12_gram2_right.bind (run row36647Orientation.signs 1 0x5062) = box36647_12_gram252_run0 :=
  box36647_12_gram252_run0_eq

def box36647_12_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram252_run0 0 0 5 6 (150097408503960) false).map Grid.toRows)
def box36647_12_gram252_left : Option (Grid 11) := box36647_12_gram252_leftRows.map Grid.ofRows
theorem box36647_12_gram252_left_eq : splitChild? row36647Orientation.signs box36647_12_gram252_run0 0 0 5 6 (150097408503960) false = box36647_12_gram252_left := by decide +kernel

def box36647_12_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram252_run0 0 0 5 6 (150097408503960) true).map Grid.toRows)
def box36647_12_gram252_right : Option (Grid 11) := box36647_12_gram252_rightRows.map Grid.ofRows
theorem box36647_12_gram252_right_eq : splitChild? row36647Orientation.signs box36647_12_gram252_run0 0 0 5 6 (150097408503960) true = box36647_12_gram252_right := by decide +kernel

def box36647_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram252_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
def box36647_12_gram253_run0 : Option (Grid 11) := box36647_12_gram253_run0Rows.map Grid.ofRows
theorem box36647_12_gram253_run0_eq : (box36647_12_gram252_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_12_gram253_run0 := by decide +kernel

theorem box36647_12_gram253_run : box36647_12_gram252_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_12_gram253_run0 :=
  box36647_12_gram253_run0_eq

def box36647_12_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram253_run0 0 0 4 5 (50680265935300) false).map Grid.toRows)
def box36647_12_gram253_left : Option (Grid 11) := box36647_12_gram253_leftRows.map Grid.ofRows
theorem box36647_12_gram253_left_eq : splitChild? row36647Orientation.signs box36647_12_gram253_run0 0 0 4 5 (50680265935300) false = box36647_12_gram253_left := by decide +kernel

def box36647_12_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram253_run0 0 0 4 5 (50680265935300) true).map Grid.toRows)
def box36647_12_gram253_right : Option (Grid 11) := box36647_12_gram253_rightRows.map Grid.ofRows
theorem box36647_12_gram253_right_eq : splitChild? row36647Orientation.signs box36647_12_gram253_run0 0 0 4 5 (50680265935300) true = box36647_12_gram253_right := by decide +kernel

theorem box36647_12_gram254_run : box36647_12_gram253_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram253_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram253_left

def box36647_12_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram253_left 0 0 4 6 (-150097408503961) false).map Grid.toRows)
def box36647_12_gram254_left : Option (Grid 11) := box36647_12_gram254_leftRows.map Grid.ofRows
theorem box36647_12_gram254_left_eq : splitChild? row36647Orientation.signs box36647_12_gram253_left 0 0 4 6 (-150097408503961) false = box36647_12_gram254_left := by decide +kernel

def box36647_12_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram253_left 0 0 4 6 (-150097408503961) true).map Grid.toRows)
def box36647_12_gram254_right : Option (Grid 11) := box36647_12_gram254_rightRows.map Grid.ofRows
theorem box36647_12_gram254_right_eq : splitChild? row36647Orientation.signs box36647_12_gram253_left 0 0 4 6 (-150097408503961) true = box36647_12_gram254_right := by decide +kernel

def box36647_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram254_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_12_gram255_run0 : Option (Grid 11) := box36647_12_gram255_run0Rows.map Grid.ofRows
theorem box36647_12_gram255_run0_eq : (box36647_12_gram254_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_12_gram255_run0 := by decide +kernel

theorem box36647_12_gram255_run : box36647_12_gram254_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_12_gram255_run0 :=
  box36647_12_gram255_run0_eq

def box36647_12_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram255_run0 0 0 4 5 (25825980293135) false).map Grid.toRows)
def box36647_12_gram255_left : Option (Grid 11) := box36647_12_gram255_leftRows.map Grid.ofRows
theorem box36647_12_gram255_left_eq : splitChild? row36647Orientation.signs box36647_12_gram255_run0 0 0 4 5 (25825980293135) false = box36647_12_gram255_left := by decide +kernel

def box36647_12_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram255_run0 0 0 4 5 (25825980293135) true).map Grid.toRows)
def box36647_12_gram255_right : Option (Grid 11) := box36647_12_gram255_rightRows.map Grid.ofRows
theorem box36647_12_gram255_right_eq : splitChild? row36647Orientation.signs box36647_12_gram255_run0 0 0 4 5 (25825980293135) true = box36647_12_gram255_right := by decide +kernel

def box36647_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram255_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
def box36647_12_gram256_run0 : Option (Grid 11) := box36647_12_gram256_run0Rows.map Grid.ofRows
theorem box36647_12_gram256_run0_eq : (box36647_12_gram255_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_12_gram256_run0 := by decide +kernel

theorem box36647_12_gram256_run : box36647_12_gram255_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_12_gram256_run0 :=
  box36647_12_gram256_run0_eq

def box36647_12_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram256_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram256_left : Option (Grid 11) := box36647_12_gram256_leftRows.map Grid.ofRows
theorem box36647_12_gram256_left_eq : splitChild? row36647Orientation.signs box36647_12_gram256_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram256_left := by decide +kernel

def box36647_12_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram256_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram256_right : Option (Grid 11) := box36647_12_gram256_rightRows.map Grid.ofRows
theorem box36647_12_gram256_right_eq : splitChild? row36647Orientation.signs box36647_12_gram256_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram256_right := by decide +kernel

theorem box36647_12_gram307_run : box36647_12_gram255_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram255_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram255_right

def box36647_12_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram255_right 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram307_left : Option (Grid 11) := box36647_12_gram307_leftRows.map Grid.ofRows
theorem box36647_12_gram307_left_eq : splitChild? row36647Orientation.signs box36647_12_gram255_right 0 0 4 6 (-174951694146126) false = box36647_12_gram307_left := by decide +kernel

def box36647_12_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram255_right 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram307_right : Option (Grid 11) := box36647_12_gram307_rightRows.map Grid.ofRows
theorem box36647_12_gram307_right_eq : splitChild? row36647Orientation.signs box36647_12_gram255_right 0 0 4 6 (-174951694146126) true = box36647_12_gram307_right := by decide +kernel

def box36647_12_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram307_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_12_gram308_run0 : Option (Grid 11) := box36647_12_gram308_run0Rows.map Grid.ofRows
theorem box36647_12_gram308_run0_eq : (box36647_12_gram307_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_12_gram308_run0 := by decide +kernel

theorem box36647_12_gram308_run : box36647_12_gram307_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_12_gram308_run0 :=
  box36647_12_gram308_run0_eq

def box36647_12_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram308_run0 0 0 5 6 (125243122861795) false).map Grid.toRows)
def box36647_12_gram308_left : Option (Grid 11) := box36647_12_gram308_leftRows.map Grid.ofRows
theorem box36647_12_gram308_left_eq : splitChild? row36647Orientation.signs box36647_12_gram308_run0 0 0 5 6 (125243122861795) false = box36647_12_gram308_left := by decide +kernel

def box36647_12_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram308_run0 0 0 5 6 (125243122861795) true).map Grid.toRows)
def box36647_12_gram308_right : Option (Grid 11) := box36647_12_gram308_rightRows.map Grid.ofRows
theorem box36647_12_gram308_right_eq : splitChild? row36647Orientation.signs box36647_12_gram308_run0 0 0 5 6 (125243122861795) true = box36647_12_gram308_right := by decide +kernel

def box36647_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram308_left.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
def box36647_12_gram309_run0 : Option (Grid 11) := box36647_12_gram309_run0Rows.map Grid.ofRows
theorem box36647_12_gram309_run0_eq : (box36647_12_gram308_left.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_12_gram309_run0 := by decide +kernel

theorem box36647_12_gram309_run : box36647_12_gram308_left.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_12_gram309_run0 :=
  box36647_12_gram309_run0_eq

def box36647_12_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram309_run0 0 0 4 5 (38253123114217) false).map Grid.toRows)
def box36647_12_gram309_left : Option (Grid 11) := box36647_12_gram309_leftRows.map Grid.ofRows
theorem box36647_12_gram309_left_eq : splitChild? row36647Orientation.signs box36647_12_gram309_run0 0 0 4 5 (38253123114217) false = box36647_12_gram309_left := by decide +kernel

def box36647_12_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram309_run0 0 0 4 5 (38253123114217) true).map Grid.toRows)
def box36647_12_gram309_right : Option (Grid 11) := box36647_12_gram309_rightRows.map Grid.ofRows
theorem box36647_12_gram309_right_eq : splitChild? row36647Orientation.signs box36647_12_gram309_run0 0 0 4 5 (38253123114217) true = box36647_12_gram309_right := by decide +kernel

theorem box36647_12_gram381_run : box36647_12_gram253_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram253_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram253_right

def box36647_12_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram253_right 0 0 4 6 (-150097408503961) false).map Grid.toRows)
def box36647_12_gram381_left : Option (Grid 11) := box36647_12_gram381_leftRows.map Grid.ofRows
theorem box36647_12_gram381_left_eq : splitChild? row36647Orientation.signs box36647_12_gram253_right 0 0 4 6 (-150097408503961) false = box36647_12_gram381_left := by decide +kernel

def box36647_12_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram253_right 0 0 4 6 (-150097408503961) true).map Grid.toRows)
def box36647_12_gram381_right : Option (Grid 11) := box36647_12_gram381_rightRows.map Grid.ofRows
theorem box36647_12_gram381_right_eq : splitChild? row36647Orientation.signs box36647_12_gram253_right 0 0 4 6 (-150097408503961) true = box36647_12_gram381_right := by decide +kernel

def box36647_12_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram381_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_12_gram382_run0 : Option (Grid 11) := box36647_12_gram382_run0Rows.map Grid.ofRows
theorem box36647_12_gram382_run0_eq : (box36647_12_gram381_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_12_gram382_run0 := by decide +kernel

theorem box36647_12_gram382_run : box36647_12_gram381_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_12_gram382_run0 :=
  box36647_12_gram382_run0_eq

def box36647_12_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram382_run0 0 0 4 5 (75534551577465) false).map Grid.toRows)
def box36647_12_gram382_left : Option (Grid 11) := box36647_12_gram382_leftRows.map Grid.ofRows
theorem box36647_12_gram382_left_eq : splitChild? row36647Orientation.signs box36647_12_gram382_run0 0 0 4 5 (75534551577465) false = box36647_12_gram382_left := by decide +kernel

def box36647_12_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram382_run0 0 0 4 5 (75534551577465) true).map Grid.toRows)
def box36647_12_gram382_right : Option (Grid 11) := box36647_12_gram382_rightRows.map Grid.ofRows
theorem box36647_12_gram382_right_eq : splitChild? row36647Orientation.signs box36647_12_gram382_run0 0 0 4 5 (75534551577465) true = box36647_12_gram382_right := by decide +kernel

theorem box36647_12_gram383_run : box36647_12_gram382_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram382_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram382_left

def box36647_12_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram382_left 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram383_left : Option (Grid 11) := box36647_12_gram383_leftRows.map Grid.ofRows
theorem box36647_12_gram383_left_eq : splitChild? row36647Orientation.signs box36647_12_gram382_left 0 0 4 6 (-174951694146126) false = box36647_12_gram383_left := by decide +kernel

def box36647_12_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram382_left 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram383_right : Option (Grid 11) := box36647_12_gram383_rightRows.map Grid.ofRows
theorem box36647_12_gram383_right_eq : splitChild? row36647Orientation.signs box36647_12_gram382_left 0 0 4 6 (-174951694146126) true = box36647_12_gram383_right := by decide +kernel

def box36647_12_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram383_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_12_gram384_run0 : Option (Grid 11) := box36647_12_gram384_run0Rows.map Grid.ofRows
theorem box36647_12_gram384_run0_eq : (box36647_12_gram383_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_12_gram384_run0 := by decide +kernel

theorem box36647_12_gram384_run : box36647_12_gram383_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_12_gram384_run0 :=
  box36647_12_gram384_run0_eq

def box36647_12_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram384_run0 0 0 5 6 (125243122861795) false).map Grid.toRows)
def box36647_12_gram384_left : Option (Grid 11) := box36647_12_gram384_leftRows.map Grid.ofRows
theorem box36647_12_gram384_left_eq : splitChild? row36647Orientation.signs box36647_12_gram384_run0 0 0 5 6 (125243122861795) false = box36647_12_gram384_left := by decide +kernel

def box36647_12_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram384_run0 0 0 5 6 (125243122861795) true).map Grid.toRows)
def box36647_12_gram384_right : Option (Grid 11) := box36647_12_gram384_rightRows.map Grid.ofRows
theorem box36647_12_gram384_right_eq : splitChild? row36647Orientation.signs box36647_12_gram384_run0 0 0 5 6 (125243122861795) true = box36647_12_gram384_right := by decide +kernel

theorem box36647_12_gram432_run : box36647_12_gram382_right.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram382_right :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram382_right

def box36647_12_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram382_right 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram432_left : Option (Grid 11) := box36647_12_gram432_leftRows.map Grid.ofRows
theorem box36647_12_gram432_left_eq : splitChild? row36647Orientation.signs box36647_12_gram382_right 0 0 4 6 (-174951694146126) false = box36647_12_gram432_left := by decide +kernel

def box36647_12_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram382_right 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram432_right : Option (Grid 11) := box36647_12_gram432_rightRows.map Grid.ofRows
theorem box36647_12_gram432_right_eq : splitChild? row36647Orientation.signs box36647_12_gram382_right 0 0 4 6 (-174951694146126) true = box36647_12_gram432_right := by decide +kernel

def box36647_12_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram432_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_12_gram433_run0 : Option (Grid 11) := box36647_12_gram433_run0Rows.map Grid.ofRows
theorem box36647_12_gram433_run0_eq : (box36647_12_gram432_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_12_gram433_run0 := by decide +kernel

theorem box36647_12_gram433_run : box36647_12_gram432_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_12_gram433_run0 :=
  box36647_12_gram433_run0_eq

def box36647_12_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram433_run0 0 0 5 6 (125243122861795) false).map Grid.toRows)
def box36647_12_gram433_left : Option (Grid 11) := box36647_12_gram433_leftRows.map Grid.ofRows
theorem box36647_12_gram433_left_eq : splitChild? row36647Orientation.signs box36647_12_gram433_run0 0 0 5 6 (125243122861795) false = box36647_12_gram433_left := by decide +kernel

def box36647_12_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram433_run0 0 0 5 6 (125243122861795) true).map Grid.toRows)
def box36647_12_gram433_right : Option (Grid 11) := box36647_12_gram433_rightRows.map Grid.ofRows
theorem box36647_12_gram433_right_eq : splitChild? row36647Orientation.signs box36647_12_gram433_run0 0 0 5 6 (125243122861795) true = box36647_12_gram433_right := by decide +kernel

def box36647_12_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram433_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_12_gram434_run0 : Option (Grid 11) := box36647_12_gram434_run0Rows.map Grid.ofRows
theorem box36647_12_gram434_run0_eq : (box36647_12_gram433_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_12_gram434_run0 := by decide +kernel

theorem box36647_12_gram434_run : box36647_12_gram433_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_12_gram434_run0 :=
  box36647_12_gram434_run0_eq

def box36647_12_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram434_run0 0 0 4 5 (87961694398547) false).map Grid.toRows)
def box36647_12_gram434_left : Option (Grid 11) := box36647_12_gram434_leftRows.map Grid.ofRows
theorem box36647_12_gram434_left_eq : splitChild? row36647Orientation.signs box36647_12_gram434_run0 0 0 4 5 (87961694398547) false = box36647_12_gram434_left := by decide +kernel

def box36647_12_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram434_run0 0 0 4 5 (87961694398547) true).map Grid.toRows)
def box36647_12_gram434_right : Option (Grid 11) := box36647_12_gram434_rightRows.map Grid.ofRows
theorem box36647_12_gram434_right_eq : splitChild? row36647Orientation.signs box36647_12_gram434_run0 0 0 4 5 (87961694398547) true = box36647_12_gram434_right := by decide +kernel

def box36647_12_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram252_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052))).map Grid.toRows)
def box36647_12_gram482_run0 : Option (Grid 11) := box36647_12_gram482_run0Rows.map Grid.ofRows
theorem box36647_12_gram482_run0_eq : (box36647_12_gram252_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052)) = box36647_12_gram482_run0 := by decide +kernel

theorem box36647_12_gram482_run : box36647_12_gram252_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052) = box36647_12_gram482_run0 :=
  box36647_12_gram482_run0_eq

def box36647_12_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram482_run0 0 0 4 5 (50680265935300) false).map Grid.toRows)
def box36647_12_gram482_left : Option (Grid 11) := box36647_12_gram482_leftRows.map Grid.ofRows
theorem box36647_12_gram482_left_eq : splitChild? row36647Orientation.signs box36647_12_gram482_run0 0 0 4 5 (50680265935300) false = box36647_12_gram482_left := by decide +kernel

def box36647_12_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram482_run0 0 0 4 5 (50680265935300) true).map Grid.toRows)
def box36647_12_gram482_right : Option (Grid 11) := box36647_12_gram482_rightRows.map Grid.ofRows
theorem box36647_12_gram482_right_eq : splitChild? row36647Orientation.signs box36647_12_gram482_run0 0 0 4 5 (50680265935300) true = box36647_12_gram482_right := by decide +kernel

theorem box36647_12_gram483_run : box36647_12_gram482_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram482_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram482_left

def box36647_12_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram482_left 0 0 4 6 (-150097408503961) false).map Grid.toRows)
def box36647_12_gram483_left : Option (Grid 11) := box36647_12_gram483_leftRows.map Grid.ofRows
theorem box36647_12_gram483_left_eq : splitChild? row36647Orientation.signs box36647_12_gram482_left 0 0 4 6 (-150097408503961) false = box36647_12_gram483_left := by decide +kernel

def box36647_12_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram482_left 0 0 4 6 (-150097408503961) true).map Grid.toRows)
def box36647_12_gram483_right : Option (Grid 11) := box36647_12_gram483_rightRows.map Grid.ofRows
theorem box36647_12_gram483_right_eq : splitChild? row36647Orientation.signs box36647_12_gram482_left 0 0 4 6 (-150097408503961) true = box36647_12_gram483_right := by decide +kernel

def box36647_12_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram483_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_12_gram484_run0 : Option (Grid 11) := box36647_12_gram484_run0Rows.map Grid.ofRows
theorem box36647_12_gram484_run0_eq : (box36647_12_gram483_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_12_gram484_run0 := by decide +kernel

theorem box36647_12_gram484_run : box36647_12_gram483_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_12_gram484_run0 :=
  box36647_12_gram484_run0_eq

def box36647_12_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram484_run0 0 0 5 6 (174951694146125) false).map Grid.toRows)
def box36647_12_gram484_left : Option (Grid 11) := box36647_12_gram484_leftRows.map Grid.ofRows
theorem box36647_12_gram484_left_eq : splitChild? row36647Orientation.signs box36647_12_gram484_run0 0 0 5 6 (174951694146125) false = box36647_12_gram484_left := by decide +kernel

def box36647_12_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram484_run0 0 0 5 6 (174951694146125) true).map Grid.toRows)
def box36647_12_gram484_right : Option (Grid 11) := box36647_12_gram484_rightRows.map Grid.ofRows
theorem box36647_12_gram484_right_eq : splitChild? row36647Orientation.signs box36647_12_gram484_run0 0 0 5 6 (174951694146125) true = box36647_12_gram484_right := by decide +kernel

def box36647_12_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram484_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
def box36647_12_gram485_run0 : Option (Grid 11) := box36647_12_gram485_run0Rows.map Grid.ofRows
theorem box36647_12_gram485_run0_eq : (box36647_12_gram484_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_12_gram485_run0 := by decide +kernel

theorem box36647_12_gram485_run : box36647_12_gram484_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_12_gram485_run0 :=
  box36647_12_gram485_run0_eq

def box36647_12_gram485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram485_run0 0 0 4 5 (25825980293135) false).map Grid.toRows)
def box36647_12_gram485_left : Option (Grid 11) := box36647_12_gram485_leftRows.map Grid.ofRows
theorem box36647_12_gram485_left_eq : splitChild? row36647Orientation.signs box36647_12_gram485_run0 0 0 4 5 (25825980293135) false = box36647_12_gram485_left := by decide +kernel

def box36647_12_gram485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram485_run0 0 0 4 5 (25825980293135) true).map Grid.toRows)
def box36647_12_gram485_right : Option (Grid 11) := box36647_12_gram485_rightRows.map Grid.ofRows
theorem box36647_12_gram485_right_eq : splitChild? row36647Orientation.signs box36647_12_gram485_run0 0 0 4 5 (25825980293135) true = box36647_12_gram485_right := by decide +kernel

def box36647_12_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram485_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_12_gram486_run0 : Option (Grid 11) := box36647_12_gram486_run0Rows.map Grid.ofRows
theorem box36647_12_gram486_run0_eq : (box36647_12_gram485_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_12_gram486_run0 := by decide +kernel

theorem box36647_12_gram486_run : box36647_12_gram485_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_12_gram486_run0 :=
  box36647_12_gram486_run0_eq

def box36647_12_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram486_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram486_left : Option (Grid 11) := box36647_12_gram486_leftRows.map Grid.ofRows
theorem box36647_12_gram486_left_eq : splitChild? row36647Orientation.signs box36647_12_gram486_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram486_left := by decide +kernel

def box36647_12_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram486_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram486_right : Option (Grid 11) := box36647_12_gram486_rightRows.map Grid.ofRows
theorem box36647_12_gram486_right_eq : splitChild? row36647Orientation.signs box36647_12_gram486_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram486_right := by decide +kernel

def box36647_12_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_12_gram684_run0 : Option (Grid 11) := box36647_12_gram684_run0Rows.map Grid.ofRows
theorem box36647_12_gram684_run0_eq : (box36647_12_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_12_gram684_run0 := by decide +kernel

theorem box36647_12_gram684_run : box36647_12_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_12_gram684_run0 :=
  box36647_12_gram684_run0_eq

def box36647_12_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram684_run0 0 0 4 6 (-100388837219631) false).map Grid.toRows)
def box36647_12_gram684_left : Option (Grid 11) := box36647_12_gram684_leftRows.map Grid.ofRows
theorem box36647_12_gram684_left_eq : splitChild? row36647Orientation.signs box36647_12_gram684_run0 0 0 4 6 (-100388837219631) false = box36647_12_gram684_left := by decide +kernel

def box36647_12_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram684_run0 0 0 4 6 (-100388837219631) true).map Grid.toRows)
def box36647_12_gram684_right : Option (Grid 11) := box36647_12_gram684_rightRows.map Grid.ofRows
theorem box36647_12_gram684_right_eq : splitChild? row36647Orientation.signs box36647_12_gram684_run0 0 0 4 6 (-100388837219631) true = box36647_12_gram684_right := by decide +kernel

theorem box36647_12_gram685_run : box36647_12_gram684_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram684_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram684_left

def box36647_12_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram684_left 0 0 5 6 (100388837219630) false).map Grid.toRows)
def box36647_12_gram685_left : Option (Grid 11) := box36647_12_gram685_leftRows.map Grid.ofRows
theorem box36647_12_gram685_left_eq : splitChild? row36647Orientation.signs box36647_12_gram684_left 0 0 5 6 (100388837219630) false = box36647_12_gram685_left := by decide +kernel

def box36647_12_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram684_left 0 0 5 6 (100388837219630) true).map Grid.toRows)
def box36647_12_gram685_right : Option (Grid 11) := box36647_12_gram685_rightRows.map Grid.ofRows
theorem box36647_12_gram685_right_eq : splitChild? row36647Orientation.signs box36647_12_gram684_left 0 0 5 6 (100388837219630) true = box36647_12_gram685_right := by decide +kernel

def box36647_12_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram685_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
def box36647_12_gram686_run0 : Option (Grid 11) := box36647_12_gram686_run0Rows.map Grid.ofRows
theorem box36647_12_gram686_run0_eq : (box36647_12_gram685_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_12_gram686_run0 := by decide +kernel

theorem box36647_12_gram686_run : box36647_12_gram685_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_12_gram686_run0 :=
  box36647_12_gram686_run0_eq

def box36647_12_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram686_run0 0 0 4 5 (150097408503960) false).map Grid.toRows)
def box36647_12_gram686_left : Option (Grid 11) := box36647_12_gram686_leftRows.map Grid.ofRows
theorem box36647_12_gram686_left_eq : splitChild? row36647Orientation.signs box36647_12_gram686_run0 0 0 4 5 (150097408503960) false = box36647_12_gram686_left := by decide +kernel

def box36647_12_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram686_run0 0 0 4 5 (150097408503960) true).map Grid.toRows)
def box36647_12_gram686_right : Option (Grid 11) := box36647_12_gram686_rightRows.map Grid.ofRows
theorem box36647_12_gram686_right_eq : splitChild? row36647Orientation.signs box36647_12_gram686_run0 0 0 4 5 (150097408503960) true = box36647_12_gram686_right := by decide +kernel

def box36647_12_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram686_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_12_gram687_run0 : Option (Grid 11) := box36647_12_gram687_run0Rows.map Grid.ofRows
theorem box36647_12_gram687_run0_eq : (box36647_12_gram686_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_12_gram687_run0 := by decide +kernel

theorem box36647_12_gram687_run : box36647_12_gram686_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_12_gram687_run0 :=
  box36647_12_gram687_run0_eq

def box36647_12_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram687_run0 0 0 4 6 (-150097408503961) false).map Grid.toRows)
def box36647_12_gram687_left : Option (Grid 11) := box36647_12_gram687_leftRows.map Grid.ofRows
theorem box36647_12_gram687_left_eq : splitChild? row36647Orientation.signs box36647_12_gram687_run0 0 0 4 6 (-150097408503961) false = box36647_12_gram687_left := by decide +kernel

def box36647_12_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram687_run0 0 0 4 6 (-150097408503961) true).map Grid.toRows)
def box36647_12_gram687_right : Option (Grid 11) := box36647_12_gram687_rightRows.map Grid.ofRows
theorem box36647_12_gram687_right_eq : splitChild? row36647Orientation.signs box36647_12_gram687_run0 0 0 4 6 (-150097408503961) true = box36647_12_gram687_right := by decide +kernel

def box36647_12_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram687_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_12_gram688_run0 : Option (Grid 11) := box36647_12_gram688_run0Rows.map Grid.ofRows
theorem box36647_12_gram688_run0_eq : (box36647_12_gram687_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_12_gram688_run0 := by decide +kernel

theorem box36647_12_gram688_run : box36647_12_gram687_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_12_gram688_run0 :=
  box36647_12_gram688_run0_eq

def box36647_12_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram688_run0 0 0 5 6 (50680265935300) false).map Grid.toRows)
def box36647_12_gram688_left : Option (Grid 11) := box36647_12_gram688_leftRows.map Grid.ofRows
theorem box36647_12_gram688_left_eq : splitChild? row36647Orientation.signs box36647_12_gram688_run0 0 0 5 6 (50680265935300) false = box36647_12_gram688_left := by decide +kernel

def box36647_12_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram688_run0 0 0 5 6 (50680265935300) true).map Grid.toRows)
def box36647_12_gram688_right : Option (Grid 11) := box36647_12_gram688_rightRows.map Grid.ofRows
theorem box36647_12_gram688_right_eq : splitChild? row36647Orientation.signs box36647_12_gram688_run0 0 0 5 6 (50680265935300) true = box36647_12_gram688_right := by decide +kernel

def box36647_12_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram688_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_12_gram700_run0 : Option (Grid 11) := box36647_12_gram700_run0Rows.map Grid.ofRows
theorem box36647_12_gram700_run0_eq : (box36647_12_gram688_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_12_gram700_run0 := by decide +kernel

theorem box36647_12_gram700_run : box36647_12_gram688_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_12_gram700_run0 :=
  box36647_12_gram700_run0_eq

def box36647_12_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram700_run0 0 0 4 5 (125243122861795) false).map Grid.toRows)
def box36647_12_gram700_left : Option (Grid 11) := box36647_12_gram700_leftRows.map Grid.ofRows
theorem box36647_12_gram700_left_eq : splitChild? row36647Orientation.signs box36647_12_gram700_run0 0 0 4 5 (125243122861795) false = box36647_12_gram700_left := by decide +kernel

def box36647_12_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram700_run0 0 0 4 5 (125243122861795) true).map Grid.toRows)
def box36647_12_gram700_right : Option (Grid 11) := box36647_12_gram700_rightRows.map Grid.ofRows
theorem box36647_12_gram700_right_eq : splitChild? row36647Orientation.signs box36647_12_gram700_run0 0 0 4 5 (125243122861795) true = box36647_12_gram700_right := by decide +kernel

theorem box36647_12_gram701_run : box36647_12_gram700_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram700_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram700_left

def box36647_12_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram700_left 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram701_left : Option (Grid 11) := box36647_12_gram701_leftRows.map Grid.ofRows
theorem box36647_12_gram701_left_eq : splitChild? row36647Orientation.signs box36647_12_gram700_left 0 0 4 6 (-174951694146126) false = box36647_12_gram701_left := by decide +kernel

def box36647_12_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram700_left 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram701_right : Option (Grid 11) := box36647_12_gram701_rightRows.map Grid.ofRows
theorem box36647_12_gram701_right_eq : splitChild? row36647Orientation.signs box36647_12_gram700_left 0 0 4 6 (-174951694146126) true = box36647_12_gram701_right := by decide +kernel

def box36647_12_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram701_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_12_gram702_run0 : Option (Grid 11) := box36647_12_gram702_run0Rows.map Grid.ofRows
theorem box36647_12_gram702_run0_eq : (box36647_12_gram701_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_12_gram702_run0 := by decide +kernel

theorem box36647_12_gram702_run : box36647_12_gram701_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_12_gram702_run0 :=
  box36647_12_gram702_run0_eq

def box36647_12_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram702_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
def box36647_12_gram702_left : Option (Grid 11) := box36647_12_gram702_leftRows.map Grid.ofRows
theorem box36647_12_gram702_left_eq : splitChild? row36647Orientation.signs box36647_12_gram702_run0 0 0 5 6 (75534551577465) false = box36647_12_gram702_left := by decide +kernel

def box36647_12_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram702_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
def box36647_12_gram702_right : Option (Grid 11) := box36647_12_gram702_rightRows.map Grid.ofRows
theorem box36647_12_gram702_right_eq : splitChild? row36647Orientation.signs box36647_12_gram702_run0 0 0 5 6 (75534551577465) true = box36647_12_gram702_right := by decide +kernel

def box36647_12_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram700_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
def box36647_12_gram746_run0 : Option (Grid 11) := box36647_12_gram746_run0Rows.map Grid.ofRows
theorem box36647_12_gram746_run0_eq : (box36647_12_gram700_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_12_gram746_run0 := by decide +kernel

theorem box36647_12_gram746_run : box36647_12_gram700_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_12_gram746_run0 :=
  box36647_12_gram746_run0_eq

def box36647_12_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram746_run0 0 0 4 6 (-174951694146126) false).map Grid.toRows)
def box36647_12_gram746_left : Option (Grid 11) := box36647_12_gram746_leftRows.map Grid.ofRows
theorem box36647_12_gram746_left_eq : splitChild? row36647Orientation.signs box36647_12_gram746_run0 0 0 4 6 (-174951694146126) false = box36647_12_gram746_left := by decide +kernel

def box36647_12_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram746_run0 0 0 4 6 (-174951694146126) true).map Grid.toRows)
def box36647_12_gram746_right : Option (Grid 11) := box36647_12_gram746_rightRows.map Grid.ofRows
theorem box36647_12_gram746_right_eq : splitChild? row36647Orientation.signs box36647_12_gram746_run0 0 0 4 6 (-174951694146126) true = box36647_12_gram746_right := by decide +kernel

def box36647_12_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram686_right.bind (run row36647Orientation.signs 3 0xa45140515041))).map Grid.toRows)
def box36647_12_gram794_run0 : Option (Grid 11) := box36647_12_gram794_run0Rows.map Grid.ofRows
theorem box36647_12_gram794_run0_eq : (box36647_12_gram686_right.bind (run row36647Orientation.signs 3 0xa45140515041)) = box36647_12_gram794_run0 := by decide +kernel

theorem box36647_12_gram794_run : box36647_12_gram686_right.bind (run row36647Orientation.signs 3 0xa45140515041) = box36647_12_gram794_run0 :=
  box36647_12_gram794_run0_eq

def box36647_12_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram794_run0 0 0 4 6 (-150097408503961) false).map Grid.toRows)
def box36647_12_gram794_left : Option (Grid 11) := box36647_12_gram794_leftRows.map Grid.ofRows
theorem box36647_12_gram794_left_eq : splitChild? row36647Orientation.signs box36647_12_gram794_run0 0 0 4 6 (-150097408503961) false = box36647_12_gram794_left := by decide +kernel

def box36647_12_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram794_run0 0 0 4 6 (-150097408503961) true).map Grid.toRows)
def box36647_12_gram794_right : Option (Grid 11) := box36647_12_gram794_rightRows.map Grid.ofRows
theorem box36647_12_gram794_right_eq : splitChild? row36647Orientation.signs box36647_12_gram794_run0 0 0 4 6 (-150097408503961) true = box36647_12_gram794_right := by decide +kernel

def box36647_12_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram794_left.bind (run row36647Orientation.signs 3 0x9864a49686a4))).map Grid.toRows)
def box36647_12_gram795_run0 : Option (Grid 11) := box36647_12_gram795_run0Rows.map Grid.ofRows
theorem box36647_12_gram795_run0_eq : (box36647_12_gram794_left.bind (run row36647Orientation.signs 3 0x9864a49686a4)) = box36647_12_gram795_run0 := by decide +kernel

theorem box36647_12_gram795_run : box36647_12_gram794_left.bind (run row36647Orientation.signs 3 0x9864a49686a4) = box36647_12_gram795_run0 :=
  box36647_12_gram795_run0_eq

def box36647_12_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram795_run0 0 0 5 6 (50680265935300) false).map Grid.toRows)
def box36647_12_gram795_left : Option (Grid 11) := box36647_12_gram795_leftRows.map Grid.ofRows
theorem box36647_12_gram795_left_eq : splitChild? row36647Orientation.signs box36647_12_gram795_run0 0 0 5 6 (50680265935300) false = box36647_12_gram795_left := by decide +kernel

def box36647_12_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram795_run0 0 0 5 6 (50680265935300) true).map Grid.toRows)
def box36647_12_gram795_right : Option (Grid 11) := box36647_12_gram795_rightRows.map Grid.ofRows
theorem box36647_12_gram795_right_eq : splitChild? row36647Orientation.signs box36647_12_gram795_run0 0 0 5 6 (50680265935300) true = box36647_12_gram795_right := by decide +kernel

def box36647_12_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram685_right.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
def box36647_12_gram835_run0 : Option (Grid 11) := box36647_12_gram835_run0Rows.map Grid.ofRows
theorem box36647_12_gram835_run0_eq : (box36647_12_gram685_right.bind (run row36647Orientation.signs 1 0x9276)) = box36647_12_gram835_run0 := by decide +kernel

theorem box36647_12_gram835_run : box36647_12_gram685_right.bind (run row36647Orientation.signs 1 0x9276) = box36647_12_gram835_run0 :=
  box36647_12_gram835_run0_eq

def box36647_12_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram835_run0 0 0 4 5 (150097408503960) false).map Grid.toRows)
def box36647_12_gram835_left : Option (Grid 11) := box36647_12_gram835_leftRows.map Grid.ofRows
theorem box36647_12_gram835_left_eq : splitChild? row36647Orientation.signs box36647_12_gram835_run0 0 0 4 5 (150097408503960) false = box36647_12_gram835_left := by decide +kernel

def box36647_12_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram835_run0 0 0 4 5 (150097408503960) true).map Grid.toRows)
def box36647_12_gram835_right : Option (Grid 11) := box36647_12_gram835_rightRows.map Grid.ofRows
theorem box36647_12_gram835_right_eq : splitChild? row36647Orientation.signs box36647_12_gram835_run0 0 0 4 5 (150097408503960) true = box36647_12_gram835_right := by decide +kernel

theorem box36647_12_gram836_run : box36647_12_gram835_left.bind (run row36647Orientation.signs 0 0x0) = box36647_12_gram835_left :=
  run_from_zero row36647Orientation.signs 0 box36647_12_gram835_left

def box36647_12_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram835_left 0 0 5 6 (150097408503960) false).map Grid.toRows)
def box36647_12_gram836_left : Option (Grid 11) := box36647_12_gram836_leftRows.map Grid.ofRows
theorem box36647_12_gram836_left_eq : splitChild? row36647Orientation.signs box36647_12_gram835_left 0 0 5 6 (150097408503960) false = box36647_12_gram836_left := by decide +kernel

def box36647_12_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram835_left 0 0 5 6 (150097408503960) true).map Grid.toRows)
def box36647_12_gram836_right : Option (Grid 11) := box36647_12_gram836_rightRows.map Grid.ofRows
theorem box36647_12_gram836_right_eq : splitChild? row36647Orientation.signs box36647_12_gram835_left 0 0 5 6 (150097408503960) true = box36647_12_gram836_right := by decide +kernel

def box36647_12_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram836_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_12_gram837_run0 : Option (Grid 11) := box36647_12_gram837_run0Rows.map Grid.ofRows
theorem box36647_12_gram837_run0_eq : (box36647_12_gram836_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_12_gram837_run0 := by decide +kernel

theorem box36647_12_gram837_run : box36647_12_gram836_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_12_gram837_run0 :=
  box36647_12_gram837_run0_eq

def box36647_12_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram837_run0 0 0 4 6 (-150097408503961) false).map Grid.toRows)
def box36647_12_gram837_left : Option (Grid 11) := box36647_12_gram837_leftRows.map Grid.ofRows
theorem box36647_12_gram837_left_eq : splitChild? row36647Orientation.signs box36647_12_gram837_run0 0 0 4 6 (-150097408503961) false = box36647_12_gram837_left := by decide +kernel

def box36647_12_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram837_run0 0 0 4 6 (-150097408503961) true).map Grid.toRows)
def box36647_12_gram837_right : Option (Grid 11) := box36647_12_gram837_rightRows.map Grid.ofRows
theorem box36647_12_gram837_right_eq : splitChild? row36647Orientation.signs box36647_12_gram837_run0 0 0 4 6 (-150097408503961) true = box36647_12_gram837_right := by decide +kernel

def box36647_12_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram837_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_12_gram838_run0 : Option (Grid 11) := box36647_12_gram838_run0Rows.map Grid.ofRows
theorem box36647_12_gram838_run0_eq : (box36647_12_gram837_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_12_gram838_run0 := by decide +kernel

theorem box36647_12_gram838_run : box36647_12_gram837_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_12_gram838_run0 :=
  box36647_12_gram838_run0_eq

def box36647_12_gram838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram838_run0 0 0 4 5 (125243122861795) false).map Grid.toRows)
def box36647_12_gram838_left : Option (Grid 11) := box36647_12_gram838_leftRows.map Grid.ofRows
theorem box36647_12_gram838_left_eq : splitChild? row36647Orientation.signs box36647_12_gram838_run0 0 0 4 5 (125243122861795) false = box36647_12_gram838_left := by decide +kernel

def box36647_12_gram838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram838_run0 0 0 4 5 (125243122861795) true).map Grid.toRows)
def box36647_12_gram838_right : Option (Grid 11) := box36647_12_gram838_rightRows.map Grid.ofRows
theorem box36647_12_gram838_right_eq : splitChild? row36647Orientation.signs box36647_12_gram838_run0 0 0 4 5 (125243122861795) true = box36647_12_gram838_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
