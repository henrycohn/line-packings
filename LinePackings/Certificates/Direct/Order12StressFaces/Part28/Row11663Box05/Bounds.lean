module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box11663_5_start : Option (Grid 12) := box11663_5_startRows.map Grid.ofRows
theorem box11663_5_start_eq : (some (angleStart row11663Pattern row11663Cuts (205635062673177, 206004498580110))) = box11663_5_start := by decide +kernel

def box11663_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_5_start.bind (run row11663Orientation.signs 9 0x6032a49595a4b2637263b063904140313260))).map Grid.toRows)
def box11663_5_gram0_run0 : Option (Grid 12) := box11663_5_gram0_run0Rows.map Grid.ofRows
theorem box11663_5_gram0_run0_eq : (box11663_5_start.bind (run row11663Orientation.signs 9 0x6032a49595a4b2637263b063904140313260)) = box11663_5_gram0_run0 := by decide +kernel

theorem box11663_5_gram0_run : box11663_5_start.bind (run row11663Orientation.signs 9 0x6032a49595a4b2637263b063904140313260) = box11663_5_gram0_run0 :=
  box11663_5_gram0_run0_eq

def box11663_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram0_run0 0 0 0 11 (55545836594040) false).map Grid.toRows)
def box11663_5_gram0_left : Option (Grid 12) := box11663_5_gram0_leftRows.map Grid.ofRows
theorem box11663_5_gram0_left_eq : splitChild? row11663Orientation.signs box11663_5_gram0_run0 0 0 0 11 (55545836594040) false = box11663_5_gram0_left := by decide +kernel

def box11663_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram0_run0 0 0 0 11 (55545836594040) true).map Grid.toRows)
def box11663_5_gram0_right : Option (Grid 12) := box11663_5_gram0_rightRows.map Grid.ofRows
theorem box11663_5_gram0_right_eq : splitChild? row11663Orientation.signs box11663_5_gram0_run0 0 0 0 11 (55545836594040) true = box11663_5_gram0_right := by decide +kernel

theorem box11663_5_gram32_run : box11663_5_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_5_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_5_gram0_right

def box11663_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram0_right 0 0 3 11 (112494026408898) false).map Grid.toRows)
def box11663_5_gram32_left : Option (Grid 12) := box11663_5_gram32_leftRows.map Grid.ofRows
theorem box11663_5_gram32_left_eq : splitChild? row11663Orientation.signs box11663_5_gram0_right 0 0 3 11 (112494026408898) false = box11663_5_gram32_left := by decide +kernel

def box11663_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram0_right 0 0 3 11 (112494026408898) true).map Grid.toRows)
def box11663_5_gram32_right : Option (Grid 12) := box11663_5_gram32_rightRows.map Grid.ofRows
theorem box11663_5_gram32_right_eq : splitChild? row11663Orientation.signs box11663_5_gram0_right 0 0 3 11 (112494026408898) true = box11663_5_gram32_right := by decide +kernel

theorem box11663_5_gram33_run : box11663_5_gram32_left.bind (run row11663Orientation.signs 0 0x0) = box11663_5_gram32_left :=
  run_from_zero row11663Orientation.signs 0 box11663_5_gram32_left

def box11663_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram32_left 0 0 8 11 (-112494026408898) false).map Grid.toRows)
def box11663_5_gram33_left : Option (Grid 12) := box11663_5_gram33_leftRows.map Grid.ofRows
theorem box11663_5_gram33_left_eq : splitChild? row11663Orientation.signs box11663_5_gram32_left 0 0 8 11 (-112494026408898) false = box11663_5_gram33_left := by decide +kernel

def box11663_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram32_left 0 0 8 11 (-112494026408898) true).map Grid.toRows)
def box11663_5_gram33_right : Option (Grid 12) := box11663_5_gram33_rightRows.map Grid.ofRows
theorem box11663_5_gram33_right_eq : splitChild? row11663Orientation.signs box11663_5_gram32_left 0 0 8 11 (-112494026408898) true = box11663_5_gram33_right := by decide +kernel

theorem box11663_5_gram53_run : box11663_5_gram33_right.bind (run row11663Orientation.signs 0 0x0) = box11663_5_gram33_right :=
  run_from_zero row11663Orientation.signs 0 box11663_5_gram33_right

def box11663_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram33_right 0 0 0 11 (130775167587075) false).map Grid.toRows)
def box11663_5_gram53_left : Option (Grid 12) := box11663_5_gram53_leftRows.map Grid.ofRows
theorem box11663_5_gram53_left_eq : splitChild? row11663Orientation.signs box11663_5_gram33_right 0 0 0 11 (130775167587075) false = box11663_5_gram53_left := by decide +kernel

def box11663_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram33_right 0 0 0 11 (130775167587075) true).map Grid.toRows)
def box11663_5_gram53_right : Option (Grid 12) := box11663_5_gram53_rightRows.map Grid.ofRows
theorem box11663_5_gram53_right_eq : splitChild? row11663Orientation.signs box11663_5_gram33_right 0 0 0 11 (130775167587075) true = box11663_5_gram53_right := by decide +kernel

theorem box11663_5_gram54_run : box11663_5_gram53_left.bind (run row11663Orientation.signs 0 0x0) = box11663_5_gram53_left :=
  run_from_zero row11663Orientation.signs 0 box11663_5_gram53_left

def box11663_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram53_left 0 0 3 11 (65738790323292) false).map Grid.toRows)
def box11663_5_gram54_left : Option (Grid 12) := box11663_5_gram54_leftRows.map Grid.ofRows
theorem box11663_5_gram54_left_eq : splitChild? row11663Orientation.signs box11663_5_gram53_left 0 0 3 11 (65738790323292) false = box11663_5_gram54_left := by decide +kernel

def box11663_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_5_gram53_left 0 0 3 11 (65738790323292) true).map Grid.toRows)
def box11663_5_gram54_right : Option (Grid 12) := box11663_5_gram54_rightRows.map Grid.ofRows
theorem box11663_5_gram54_right_eq : splitChild? row11663Orientation.signs box11663_5_gram53_left 0 0 3 11 (65738790323292) true = box11663_5_gram54_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
