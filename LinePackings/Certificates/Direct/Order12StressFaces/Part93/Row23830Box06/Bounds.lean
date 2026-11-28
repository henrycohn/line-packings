module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23830 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23830_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23830Pattern row23830Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box23830_6_start : Option (Grid 12) := box23830_6_startRows.map Grid.ofRows
theorem box23830_6_start_eq : (some (angleStart row23830Pattern row23830Cuts (206004498580110, 206373934487043))) = box23830_6_start := by decide +kernel

def box23830_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_start.bind (run row23830Orientation.signs 8 0x80515021213032106194215343902130))).map Grid.toRows)
def box23830_6_gram0_run0 : Option (Grid 12) := box23830_6_gram0_run0Rows.map Grid.ofRows
theorem box23830_6_gram0_run0_eq : (box23830_6_start.bind (run row23830Orientation.signs 8 0x80515021213032106194215343902130)) = box23830_6_gram0_run0 := by decide +kernel

theorem box23830_6_gram0_run : box23830_6_start.bind (run row23830Orientation.signs 8 0x80515021213032106194215343902130) = box23830_6_gram0_run0 :=
  box23830_6_gram0_run0_eq

def box23830_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram0_run0 0 0 1 11 (113065928756824) false).map Grid.toRows)
def box23830_6_gram0_left : Option (Grid 12) := box23830_6_gram0_leftRows.map Grid.ofRows
theorem box23830_6_gram0_left_eq : splitChild? row23830Orientation.signs box23830_6_gram0_run0 0 0 1 11 (113065928756824) false = box23830_6_gram0_left := by decide +kernel

def box23830_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram0_run0 0 0 1 11 (113065928756824) true).map Grid.toRows)
def box23830_6_gram0_right : Option (Grid 12) := box23830_6_gram0_rightRows.map Grid.ofRows
theorem box23830_6_gram0_right_eq : splitChild? row23830Orientation.signs box23830_6_gram0_run0 0 0 1 11 (113065928756824) true = box23830_6_gram0_right := by decide +kernel

def box23830_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_6_gram0_left.bind (run row23830Orientation.signs 14 0x50212130321021534251213032102153213032102153213032102153))).map Grid.toRows)
def box23830_6_gram1_run0 : Option (Grid 12) := box23830_6_gram1_run0Rows.map Grid.ofRows
theorem box23830_6_gram1_run0_eq : (box23830_6_gram0_left.bind (run row23830Orientation.signs 14 0x50212130321021534251213032102153213032102153213032102153)) = box23830_6_gram1_run0 := by decide +kernel

theorem box23830_6_gram1_run : box23830_6_gram0_left.bind (run row23830Orientation.signs 14 0x50212130321021534251213032102153213032102153213032102153) = box23830_6_gram1_run0 :=
  box23830_6_gram1_run0_eq

def box23830_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram1_run0 0 0 1 11 (66565018421401) false).map Grid.toRows)
def box23830_6_gram1_left : Option (Grid 12) := box23830_6_gram1_leftRows.map Grid.ofRows
theorem box23830_6_gram1_left_eq : splitChild? row23830Orientation.signs box23830_6_gram1_run0 0 0 1 11 (66565018421401) false = box23830_6_gram1_left := by decide +kernel

def box23830_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_6_gram1_run0 0 0 1 11 (66565018421401) true).map Grid.toRows)
def box23830_6_gram1_right : Option (Grid 12) := box23830_6_gram1_rightRows.map Grid.ofRows
theorem box23830_6_gram1_right_eq : splitChild? row23830Orientation.signs box23830_6_gram1_run0 0 0 1 11 (66565018421401) true = box23830_6_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
