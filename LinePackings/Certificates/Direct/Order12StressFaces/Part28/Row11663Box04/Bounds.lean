module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box11663_4_start : Option (Grid 12) := box11663_4_startRows.map Grid.ofRows
theorem box11663_4_start_eq : (some (angleStart row11663Pattern row11663Cuts (205265626766245, 205635062673177))) = box11663_4_start := by decide +kernel

def box11663_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_4_start.bind (run row11663Orientation.signs 8 0x95a460323260b263b063603290414031))).map Grid.toRows)
def box11663_4_gram0_run0 : Option (Grid 12) := box11663_4_gram0_run0Rows.map Grid.ofRows
theorem box11663_4_gram0_run0_eq : (box11663_4_start.bind (run row11663Orientation.signs 8 0x95a460323260b263b063603290414031)) = box11663_4_gram0_run0 := by decide +kernel

theorem box11663_4_gram0_run : box11663_4_start.bind (run row11663Orientation.signs 8 0x95a460323260b263b063603290414031) = box11663_4_gram0_run0 :=
  box11663_4_gram0_run0_eq

def box11663_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram0_run0 0 0 0 11 (53740016632864) false).map Grid.toRows)
def box11663_4_gram0_left : Option (Grid 12) := box11663_4_gram0_leftRows.map Grid.ofRows
theorem box11663_4_gram0_left_eq : splitChild? row11663Orientation.signs box11663_4_gram0_run0 0 0 0 11 (53740016632864) false = box11663_4_gram0_left := by decide +kernel

def box11663_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram0_run0 0 0 0 11 (53740016632864) true).map Grid.toRows)
def box11663_4_gram0_right : Option (Grid 12) := box11663_4_gram0_rightRows.map Grid.ofRows
theorem box11663_4_gram0_right_eq : splitChild? row11663Orientation.signs box11663_4_gram0_run0 0 0 0 11 (53740016632864) true = box11663_4_gram0_right := by decide +kernel

theorem box11663_4_gram32_run : box11663_4_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_4_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_4_gram0_right

def box11663_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram0_right 0 0 3 11 (111770001300543) false).map Grid.toRows)
def box11663_4_gram32_left : Option (Grid 12) := box11663_4_gram32_leftRows.map Grid.ofRows
theorem box11663_4_gram32_left_eq : splitChild? row11663Orientation.signs box11663_4_gram0_right 0 0 3 11 (111770001300543) false = box11663_4_gram32_left := by decide +kernel

def box11663_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram0_right 0 0 3 11 (111770001300543) true).map Grid.toRows)
def box11663_4_gram32_right : Option (Grid 12) := box11663_4_gram32_rightRows.map Grid.ofRows
theorem box11663_4_gram32_right_eq : splitChild? row11663Orientation.signs box11663_4_gram0_right 0 0 3 11 (111770001300543) true = box11663_4_gram32_right := by decide +kernel

theorem box11663_4_gram33_run : box11663_4_gram32_left.bind (run row11663Orientation.signs 0 0x0) = box11663_4_gram32_left :=
  run_from_zero row11663Orientation.signs 0 box11663_4_gram32_left

def box11663_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram32_left 0 0 8 11 (-111770001300544) false).map Grid.toRows)
def box11663_4_gram33_left : Option (Grid 12) := box11663_4_gram33_leftRows.map Grid.ofRows
theorem box11663_4_gram33_left_eq : splitChild? row11663Orientation.signs box11663_4_gram32_left 0 0 8 11 (-111770001300544) false = box11663_4_gram33_left := by decide +kernel

def box11663_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram32_left 0 0 8 11 (-111770001300544) true).map Grid.toRows)
def box11663_4_gram33_right : Option (Grid 12) := box11663_4_gram33_rightRows.map Grid.ofRows
theorem box11663_4_gram33_right_eq : splitChild? row11663Orientation.signs box11663_4_gram32_left 0 0 8 11 (-111770001300544) true = box11663_4_gram33_right := by decide +kernel

theorem box11663_4_gram53_run : box11663_4_gram33_right.bind (run row11663Orientation.signs 0 0x0) = box11663_4_gram33_right :=
  run_from_zero row11663Orientation.signs 0 box11663_4_gram33_right

def box11663_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram33_right 0 0 0 11 (129687539653020) false).map Grid.toRows)
def box11663_4_gram53_left : Option (Grid 12) := box11663_4_gram53_leftRows.map Grid.ofRows
theorem box11663_4_gram53_left_eq : splitChild? row11663Orientation.signs box11663_4_gram33_right 0 0 0 11 (129687539653020) false = box11663_4_gram53_left := by decide +kernel

def box11663_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_4_gram33_right 0 0 0 11 (129687539653020) true).map Grid.toRows)
def box11663_4_gram53_right : Option (Grid 12) := box11663_4_gram53_rightRows.map Grid.ofRows
theorem box11663_4_gram53_right_eq : splitChild? row11663Orientation.signs box11663_4_gram33_right 0 0 0 11 (129687539653020) true = box11663_4_gram53_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
