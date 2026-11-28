module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11439 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11439_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11439Pattern row11439Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box11439_4_start : Option (Grid 12) := box11439_4_startRows.map Grid.ofRows
theorem box11439_4_start_eq : (some (angleStart row11439Pattern row11439Cuts (205265626766245, 205635062673177))) = box11439_4_start := by decide +kernel

def box11439_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_start.bind (run row11439Orientation.signs 6 0x213042536372617240313270))).map Grid.toRows)
def box11439_4_gram0_run0 : Option (Grid 12) := box11439_4_gram0_run0Rows.map Grid.ofRows
theorem box11439_4_gram0_run0_eq : (box11439_4_start.bind (run row11439Orientation.signs 6 0x213042536372617240313270)) = box11439_4_gram0_run0 := by decide +kernel

theorem box11439_4_gram0_run : box11439_4_start.bind (run row11439Orientation.signs 6 0x213042536372617240313270) = box11439_4_gram0_run0 :=
  box11439_4_gram0_run0_eq

def box11439_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram0_run0 0 0 0 5 (111770001300543) false).map Grid.toRows)
def box11439_4_gram0_left : Option (Grid 12) := box11439_4_gram0_leftRows.map Grid.ofRows
theorem box11439_4_gram0_left_eq : splitChild? row11439Orientation.signs box11439_4_gram0_run0 0 0 0 5 (111770001300543) false = box11439_4_gram0_left := by decide +kernel

def box11439_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram0_run0 0 0 0 5 (111770001300543) true).map Grid.toRows)
def box11439_4_gram0_right : Option (Grid 12) := box11439_4_gram0_rightRows.map Grid.ofRows
theorem box11439_4_gram0_right_eq : splitChild? row11439Orientation.signs box11439_4_gram0_run0 0 0 0 5 (111770001300543) true = box11439_4_gram0_right := by decide +kernel

theorem box11439_4_gram1_run : box11439_4_gram0_left.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram0_left :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram0_left

def box11439_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram0_left 0 0 3 10 (-111770001300544) false).map Grid.toRows)
def box11439_4_gram1_left : Option (Grid 12) := box11439_4_gram1_leftRows.map Grid.ofRows
theorem box11439_4_gram1_left_eq : splitChild? row11439Orientation.signs box11439_4_gram0_left 0 0 3 10 (-111770001300544) false = box11439_4_gram1_left := by decide +kernel

def box11439_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram0_left 0 0 3 10 (-111770001300544) true).map Grid.toRows)
def box11439_4_gram1_right : Option (Grid 12) := box11439_4_gram1_rightRows.map Grid.ofRows
theorem box11439_4_gram1_right_eq : splitChild? row11439Orientation.signs box11439_4_gram0_left 0 0 3 10 (-111770001300544) true = box11439_4_gram1_right := by decide +kernel

theorem box11439_4_gram2_run : box11439_4_gram1_left.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram1_left :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram1_left

def box11439_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram1_left 0 0 3 5 (-103692110081250) false).map Grid.toRows)
def box11439_4_gram2_left : Option (Grid 12) := box11439_4_gram2_leftRows.map Grid.ofRows
theorem box11439_4_gram2_left_eq : splitChild? row11439Orientation.signs box11439_4_gram1_left 0 0 3 5 (-103692110081250) false = box11439_4_gram2_left := by decide +kernel

def box11439_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram1_left 0 0 3 5 (-103692110081250) true).map Grid.toRows)
def box11439_4_gram2_right : Option (Grid 12) := box11439_4_gram2_rightRows.map Grid.ofRows
theorem box11439_4_gram2_right_eq : splitChild? row11439Orientation.signs box11439_4_gram1_left 0 0 3 5 (-103692110081250) true = box11439_4_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
