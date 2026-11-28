module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box30493_4_start : Option (Grid 12) := box30493_4_startRows.map Grid.ofRows
theorem box30493_4_start_eq : (some (angleStart row30493Pattern row30493Cuts (205265626766245, 205635062673177))) = box30493_4_start := by decide +kernel

def box30493_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_4_gram0_run0 : Option (Grid 12) := box30493_4_gram0_run0Rows.map Grid.ofRows
theorem box30493_4_gram0_run0_eq : (box30493_4_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_4_gram0_run0 := by decide +kernel

theorem box30493_4_gram0_run : box30493_4_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_4_gram0_run0 :=
  box30493_4_gram0_run0_eq

def box30493_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram0_run0 0 0 2 3 (111770001300543) false).map Grid.toRows)
def box30493_4_gram0_left : Option (Grid 12) := box30493_4_gram0_leftRows.map Grid.ofRows
theorem box30493_4_gram0_left_eq : splitChild? row30493Orientation.signs box30493_4_gram0_run0 0 0 2 3 (111770001300543) false = box30493_4_gram0_left := by decide +kernel

def box30493_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram0_run0 0 0 2 3 (111770001300543) true).map Grid.toRows)
def box30493_4_gram0_right : Option (Grid 12) := box30493_4_gram0_rightRows.map Grid.ofRows
theorem box30493_4_gram0_right_eq : splitChild? row30493Orientation.signs box30493_4_gram0_run0 0 0 2 3 (111770001300543) true = box30493_4_gram0_right := by decide +kernel

theorem box30493_4_gram1_run : box30493_4_gram0_left.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram0_left :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram0_left

def box30493_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram0_left 0 0 3 5 (-111770001300544) false).map Grid.toRows)
def box30493_4_gram1_left : Option (Grid 12) := box30493_4_gram1_leftRows.map Grid.ofRows
theorem box30493_4_gram1_left_eq : splitChild? row30493Orientation.signs box30493_4_gram0_left 0 0 3 5 (-111770001300544) false = box30493_4_gram1_left := by decide +kernel

def box30493_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram0_left 0 0 3 5 (-111770001300544) true).map Grid.toRows)
def box30493_4_gram1_right : Option (Grid 12) := box30493_4_gram1_rightRows.map Grid.ofRows
theorem box30493_4_gram1_right_eq : splitChild? row30493Orientation.signs box30493_4_gram0_left 0 0 3 5 (-111770001300544) true = box30493_4_gram1_right := by decide +kernel

theorem box30493_4_gram29_run : box30493_4_gram1_right.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram1_right :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram1_right

def box30493_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram1_right 0 0 3 5 (-64837470614227) false).map Grid.toRows)
def box30493_4_gram29_left : Option (Grid 12) := box30493_4_gram29_leftRows.map Grid.ofRows
theorem box30493_4_gram29_left_eq : splitChild? row30493Orientation.signs box30493_4_gram1_right 0 0 3 5 (-64837470614227) false = box30493_4_gram29_left := by decide +kernel

def box30493_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram1_right 0 0 3 5 (-64837470614227) true).map Grid.toRows)
def box30493_4_gram29_right : Option (Grid 12) := box30493_4_gram29_rightRows.map Grid.ofRows
theorem box30493_4_gram29_right_eq : splitChild? row30493Orientation.signs box30493_4_gram1_right 0 0 3 5 (-64837470614227) true = box30493_4_gram29_right := by decide +kernel

theorem box30493_4_gram30_run : box30493_4_gram29_left.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram29_left :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram29_left

def box30493_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram29_left 0 0 2 3 (64837470614226) false).map Grid.toRows)
def box30493_4_gram30_left : Option (Grid 12) := box30493_4_gram30_leftRows.map Grid.ofRows
theorem box30493_4_gram30_left_eq : splitChild? row30493Orientation.signs box30493_4_gram29_left 0 0 2 3 (64837470614226) false = box30493_4_gram30_left := by decide +kernel

def box30493_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram29_left 0 0 2 3 (64837470614226) true).map Grid.toRows)
def box30493_4_gram30_right : Option (Grid 12) := box30493_4_gram30_rightRows.map Grid.ofRows
theorem box30493_4_gram30_right_eq : splitChild? row30493Orientation.signs box30493_4_gram29_left 0 0 2 3 (64837470614226) true = box30493_4_gram30_right := by decide +kernel

def box30493_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram30_right.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
def box30493_4_gram36_run0 : Option (Grid 12) := box30493_4_gram36_run0Rows.map Grid.ofRows
theorem box30493_4_gram36_run0_eq : (box30493_4_gram30_right.bind (run row30493Orientation.signs 1 0x2153)) = box30493_4_gram36_run0 := by decide +kernel

theorem box30493_4_gram36_run : box30493_4_gram30_right.bind (run row30493Orientation.signs 1 0x2153) = box30493_4_gram36_run0 :=
  box30493_4_gram36_run0_eq

def box30493_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram36_run0 0 0 2 3 (88303735957384) false).map Grid.toRows)
def box30493_4_gram36_left : Option (Grid 12) := box30493_4_gram36_leftRows.map Grid.ofRows
theorem box30493_4_gram36_left_eq : splitChild? row30493Orientation.signs box30493_4_gram36_run0 0 0 2 3 (88303735957384) false = box30493_4_gram36_left := by decide +kernel

def box30493_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram36_run0 0 0 2 3 (88303735957384) true).map Grid.toRows)
def box30493_4_gram36_right : Option (Grid 12) := box30493_4_gram36_rightRows.map Grid.ofRows
theorem box30493_4_gram36_right_eq : splitChild? row30493Orientation.signs box30493_4_gram36_run0 0 0 2 3 (88303735957384) true = box30493_4_gram36_right := by decide +kernel

def box30493_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram36_right.bind (run row30493Orientation.signs 3 0x9532b3613120))).map Grid.toRows)
def box30493_4_gram66_run0 : Option (Grid 12) := box30493_4_gram66_run0Rows.map Grid.ofRows
theorem box30493_4_gram66_run0_eq : (box30493_4_gram36_right.bind (run row30493Orientation.signs 3 0x9532b3613120)) = box30493_4_gram66_run0 := by decide +kernel

theorem box30493_4_gram66_run : box30493_4_gram36_right.bind (run row30493Orientation.signs 3 0x9532b3613120) = box30493_4_gram66_run0 :=
  box30493_4_gram66_run0_eq

def box30493_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram66_run0 0 0 3 5 (-88303735957386) false).map Grid.toRows)
def box30493_4_gram66_left : Option (Grid 12) := box30493_4_gram66_leftRows.map Grid.ofRows
theorem box30493_4_gram66_left_eq : splitChild? row30493Orientation.signs box30493_4_gram66_run0 0 0 3 5 (-88303735957386) false = box30493_4_gram66_left := by decide +kernel

def box30493_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram66_run0 0 0 3 5 (-88303735957386) true).map Grid.toRows)
def box30493_4_gram66_right : Option (Grid 12) := box30493_4_gram66_rightRows.map Grid.ofRows
theorem box30493_4_gram66_right_eq : splitChild? row30493Orientation.signs box30493_4_gram66_run0 0 0 3 5 (-88303735957386) true = box30493_4_gram66_right := by decide +kernel

def box30493_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram29_right.bind (run row30493Orientation.signs 1 0xb375))).map Grid.toRows)
def box30493_4_gram93_run0 : Option (Grid 12) := box30493_4_gram93_run0Rows.map Grid.ofRows
theorem box30493_4_gram93_run0_eq : (box30493_4_gram29_right.bind (run row30493Orientation.signs 1 0xb375)) = box30493_4_gram93_run0 := by decide +kernel

theorem box30493_4_gram93_run : box30493_4_gram29_right.bind (run row30493Orientation.signs 1 0xb375) = box30493_4_gram93_run0 :=
  box30493_4_gram93_run0_eq

def box30493_4_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram93_run0 0 0 2 3 (64837470614226) false).map Grid.toRows)
def box30493_4_gram93_left : Option (Grid 12) := box30493_4_gram93_leftRows.map Grid.ofRows
theorem box30493_4_gram93_left_eq : splitChild? row30493Orientation.signs box30493_4_gram93_run0 0 0 2 3 (64837470614226) false = box30493_4_gram93_left := by decide +kernel

def box30493_4_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram93_run0 0 0 2 3 (64837470614226) true).map Grid.toRows)
def box30493_4_gram93_right : Option (Grid 12) := box30493_4_gram93_rightRows.map Grid.ofRows
theorem box30493_4_gram93_right_eq : splitChild? row30493Orientation.signs box30493_4_gram93_run0 0 0 2 3 (64837470614226) true = box30493_4_gram93_right := by decide +kernel

theorem box30493_4_gram95_run : box30493_4_gram93_right.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram93_right :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram93_right

def box30493_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram93_right 0 0 2 3 (88303735957384) false).map Grid.toRows)
def box30493_4_gram95_left : Option (Grid 12) := box30493_4_gram95_leftRows.map Grid.ofRows
theorem box30493_4_gram95_left_eq : splitChild? row30493Orientation.signs box30493_4_gram93_right 0 0 2 3 (88303735957384) false = box30493_4_gram95_left := by decide +kernel

def box30493_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram93_right 0 0 2 3 (88303735957384) true).map Grid.toRows)
def box30493_4_gram95_right : Option (Grid 12) := box30493_4_gram95_rightRows.map Grid.ofRows
theorem box30493_4_gram95_right_eq : splitChild? row30493Orientation.signs box30493_4_gram93_right 0 0 2 3 (88303735957384) true = box30493_4_gram95_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
