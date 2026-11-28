module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box11663_3_start : Option (Grid 12) := box11663_3_startRows.map Grid.ofRows
theorem box11663_3_start_eq : (some (angleStart row11663Pattern row11663Cuts (204896190859312, 205265626766245))) = box11663_3_start := by decide +kernel

def box11663_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_start.bind (run row11663Orientation.signs 10 0x95a460323260a495b263b0636032904140313260))).map Grid.toRows)
def box11663_3_gram0_run0 : Option (Grid 12) := box11663_3_gram0_run0Rows.map Grid.ofRows
theorem box11663_3_gram0_run0_eq : (box11663_3_start.bind (run row11663Orientation.signs 10 0x95a460323260a495b263b0636032904140313260)) = box11663_3_gram0_run0 := by decide +kernel

theorem box11663_3_gram0_run : box11663_3_start.bind (run row11663Orientation.signs 10 0x95a460323260a495b263b0636032904140313260) = box11663_3_gram0_run0 :=
  box11663_3_gram0_run0_eq

def box11663_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram0_run0 0 0 0 11 (51961886253140) false).map Grid.toRows)
def box11663_3_gram0_left : Option (Grid 12) := box11663_3_gram0_leftRows.map Grid.ofRows
theorem box11663_3_gram0_left_eq : splitChild? row11663Orientation.signs box11663_3_gram0_run0 0 0 0 11 (51961886253140) false = box11663_3_gram0_left := by decide +kernel

def box11663_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram0_run0 0 0 0 11 (51961886253140) true).map Grid.toRows)
def box11663_3_gram0_right : Option (Grid 12) := box11663_3_gram0_rightRows.map Grid.ofRows
theorem box11663_3_gram0_right_eq : splitChild? row11663Orientation.signs box11663_3_gram0_run0 0 0 0 11 (51961886253140) true = box11663_3_gram0_right := by decide +kernel

theorem box11663_3_gram32_run : box11663_3_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram0_right

def box11663_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram0_right 0 0 3 11 (111046945961443) false).map Grid.toRows)
def box11663_3_gram32_left : Option (Grid 12) := box11663_3_gram32_leftRows.map Grid.ofRows
theorem box11663_3_gram32_left_eq : splitChild? row11663Orientation.signs box11663_3_gram0_right 0 0 3 11 (111046945961443) false = box11663_3_gram32_left := by decide +kernel

def box11663_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram0_right 0 0 3 11 (111046945961443) true).map Grid.toRows)
def box11663_3_gram32_right : Option (Grid 12) := box11663_3_gram32_rightRows.map Grid.ofRows
theorem box11663_3_gram32_right_eq : splitChild? row11663Orientation.signs box11663_3_gram0_right 0 0 3 11 (111046945961443) true = box11663_3_gram32_right := by decide +kernel

theorem box11663_3_gram33_run : box11663_3_gram32_left.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram32_left :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram32_left

def box11663_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram32_left 0 0 8 11 (-111046945961444) false).map Grid.toRows)
def box11663_3_gram33_left : Option (Grid 12) := box11663_3_gram33_leftRows.map Grid.ofRows
theorem box11663_3_gram33_left_eq : splitChild? row11663Orientation.signs box11663_3_gram32_left 0 0 8 11 (-111046945961444) false = box11663_3_gram33_left := by decide +kernel

def box11663_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram32_left 0 0 8 11 (-111046945961444) true).map Grid.toRows)
def box11663_3_gram33_right : Option (Grid 12) := box11663_3_gram33_rightRows.map Grid.ofRows
theorem box11663_3_gram33_right_eq : splitChild? row11663Orientation.signs box11663_3_gram32_left 0 0 8 11 (-111046945961444) true = box11663_3_gram33_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
