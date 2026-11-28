module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27034_15_start : Option (Grid 12) := box27034_15_startRows.map Grid.ofRows
theorem box27034_15_start_eq : (some (angleStart row27034Pattern row27034Cuts (209329421742506, 209698857649439))) = box27034_15_start := by decide +kernel

def box27034_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_start.bind (run row27034Orientation.signs 8 0x4210321021303210213032102130b051))).map Grid.toRows)
def box27034_15_gram0_run0 : Option (Grid 12) := box27034_15_gram0_run0Rows.map Grid.ofRows
theorem box27034_15_gram0_run0_eq : (box27034_15_start.bind (run row27034Orientation.signs 8 0x4210321021303210213032102130b051)) = box27034_15_gram0_run0 := by decide +kernel

theorem box27034_15_gram0_run : box27034_15_start.bind (run row27034Orientation.signs 8 0x4210321021303210213032102130b051) = box27034_15_gram0_run0 :=
  box27034_15_gram0_run0_eq

def box27034_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram0_run0 0 0 0 11 (24297489449324) false).map Grid.toRows)
def box27034_15_gram0_left : Option (Grid 12) := box27034_15_gram0_leftRows.map Grid.ofRows
theorem box27034_15_gram0_left_eq : splitChild? row27034Orientation.signs box27034_15_gram0_run0 0 0 0 11 (24297489449324) false = box27034_15_gram0_left := by decide +kernel

def box27034_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram0_run0 0 0 0 11 (24297489449324) true).map Grid.toRows)
def box27034_15_gram0_right : Option (Grid 12) := box27034_15_gram0_rightRows.map Grid.ofRows
theorem box27034_15_gram0_right_eq : splitChild? row27034Orientation.signs box27034_15_gram0_run0 0 0 0 11 (24297489449324) true = box27034_15_gram0_right := by decide +kernel

theorem box27034_15_gram1_run : box27034_15_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram0_left

def box27034_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram0_left 0 0 0 11 (-68403194650733) false).map Grid.toRows)
def box27034_15_gram1_left : Option (Grid 12) := box27034_15_gram1_leftRows.map Grid.ofRows
theorem box27034_15_gram1_left_eq : splitChild? row27034Orientation.signs box27034_15_gram0_left 0 0 0 11 (-68403194650733) false = box27034_15_gram1_left := by decide +kernel

def box27034_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram0_left 0 0 0 11 (-68403194650733) true).map Grid.toRows)
def box27034_15_gram1_right : Option (Grid 12) := box27034_15_gram1_rightRows.map Grid.ofRows
theorem box27034_15_gram1_right_eq : splitChild? row27034Orientation.signs box27034_15_gram0_left 0 0 0 11 (-68403194650733) true = box27034_15_gram1_right := by decide +kernel

theorem box27034_15_gram9_run : box27034_15_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram1_right

def box27034_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram1_right 0 0 4 6 (-119787614801521) false).map Grid.toRows)
def box27034_15_gram9_left : Option (Grid 12) := box27034_15_gram9_leftRows.map Grid.ofRows
theorem box27034_15_gram9_left_eq : splitChild? row27034Orientation.signs box27034_15_gram1_right 0 0 4 6 (-119787614801521) false = box27034_15_gram9_left := by decide +kernel

def box27034_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram1_right 0 0 4 6 (-119787614801521) true).map Grid.toRows)
def box27034_15_gram9_right : Option (Grid 12) := box27034_15_gram9_rightRows.map Grid.ofRows
theorem box27034_15_gram9_right_eq : splitChild? row27034Orientation.signs box27034_15_gram1_right 0 0 4 6 (-119787614801521) true = box27034_15_gram9_right := by decide +kernel

theorem box27034_15_gram152_run : box27034_15_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram0_right

def box27034_15_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram0_right 0 0 0 11 (116998173549381) false).map Grid.toRows)
def box27034_15_gram152_left : Option (Grid 12) := box27034_15_gram152_leftRows.map Grid.ofRows
theorem box27034_15_gram152_left_eq : splitChild? row27034Orientation.signs box27034_15_gram0_right 0 0 0 11 (116998173549381) false = box27034_15_gram152_left := by decide +kernel

def box27034_15_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram0_right 0 0 0 11 (116998173549381) true).map Grid.toRows)
def box27034_15_gram152_right : Option (Grid 12) := box27034_15_gram152_rightRows.map Grid.ofRows
theorem box27034_15_gram152_right_eq : splitChild? row27034Orientation.signs box27034_15_gram0_right 0 0 0 11 (116998173549381) true = box27034_15_gram152_right := by decide +kernel

theorem box27034_15_gram153_run : box27034_15_gram152_left.bind (run row27034Orientation.signs 0 0x0) = box27034_15_gram152_left :=
  run_from_zero row27034Orientation.signs 0 box27034_15_gram152_left

def box27034_15_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram152_left 0 0 0 6 (119787614801520) false).map Grid.toRows)
def box27034_15_gram153_left : Option (Grid 12) := box27034_15_gram153_leftRows.map Grid.ofRows
theorem box27034_15_gram153_left_eq : splitChild? row27034Orientation.signs box27034_15_gram152_left 0 0 0 6 (119787614801520) false = box27034_15_gram153_left := by decide +kernel

def box27034_15_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram152_left 0 0 0 6 (119787614801520) true).map Grid.toRows)
def box27034_15_gram153_right : Option (Grid 12) := box27034_15_gram153_rightRows.map Grid.ofRows
theorem box27034_15_gram153_right_eq : splitChild? row27034Orientation.signs box27034_15_gram152_left 0 0 0 6 (119787614801520) true = box27034_15_gram153_right := by decide +kernel

def box27034_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_15_gram153_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_15_gram255_run0 : Option (Grid 12) := box27034_15_gram255_run0Rows.map Grid.ofRows
theorem box27034_15_gram255_run0_eq : (box27034_15_gram153_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_15_gram255_run0 := by decide +kernel

theorem box27034_15_gram255_run : box27034_15_gram153_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_15_gram255_run0 :=
  box27034_15_gram255_run0_eq

def box27034_15_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram255_run0 0 0 4 6 (-119787614801521) false).map Grid.toRows)
def box27034_15_gram255_left : Option (Grid 12) := box27034_15_gram255_leftRows.map Grid.ofRows
theorem box27034_15_gram255_left_eq : splitChild? row27034Orientation.signs box27034_15_gram255_run0 0 0 4 6 (-119787614801521) false = box27034_15_gram255_left := by decide +kernel

def box27034_15_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_15_gram255_run0 0 0 4 6 (-119787614801521) true).map Grid.toRows)
def box27034_15_gram255_right : Option (Grid 12) := box27034_15_gram255_rightRows.map Grid.ofRows
theorem box27034_15_gram255_right_eq : splitChild? row27034Orientation.signs box27034_15_gram255_run0 0 0 4 6 (-119787614801521) true = box27034_15_gram255_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
