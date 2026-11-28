module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box11663_0_start : Option (Grid 12) := box11663_0_startRows.map Grid.ofRows
theorem box11663_0_start_eq : (some (angleStart row11663Pattern row11663Cuts (203787883138514, 204157319045446))) = box11663_0_start := by decide +kernel

def box11663_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_start.bind (run row11663Orientation.signs 7 0x60323260a49595a4b263b0634031))).map Grid.toRows)
def box11663_0_gram0_run0 : Option (Grid 12) := box11663_0_gram0_run0Rows.map Grid.ofRows
theorem box11663_0_gram0_run0_eq : (box11663_0_start.bind (run row11663Orientation.signs 7 0x60323260a49595a4b263b0634031)) = box11663_0_gram0_run0 := by decide +kernel

theorem box11663_0_gram0_run : box11663_0_start.bind (run row11663Orientation.signs 7 0x60323260a49595a4b263b0634031) = box11663_0_gram0_run0 :=
  box11663_0_gram0_run0_eq

def box11663_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram0_run0 0 0 0 11 (46789105062251) false).map Grid.toRows)
def box11663_0_gram0_left : Option (Grid 12) := box11663_0_gram0_leftRows.map Grid.ofRows
theorem box11663_0_gram0_left_eq : splitChild? row11663Orientation.signs box11663_0_gram0_run0 0 0 0 11 (46789105062251) false = box11663_0_gram0_left := by decide +kernel

def box11663_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram0_run0 0 0 0 11 (46789105062251) true).map Grid.toRows)
def box11663_0_gram0_right : Option (Grid 12) := box11663_0_gram0_rightRows.map Grid.ofRows
theorem box11663_0_gram0_right_eq : splitChild? row11663Orientation.signs box11663_0_gram0_run0 0 0 0 11 (46789105062251) true = box11663_0_gram0_right := by decide +kernel

theorem box11663_0_gram28_run : box11663_0_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram0_right

def box11663_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram0_right 0 0 3 11 (108883598559678) false).map Grid.toRows)
def box11663_0_gram28_left : Option (Grid 12) := box11663_0_gram28_leftRows.map Grid.ofRows
theorem box11663_0_gram28_left_eq : splitChild? row11663Orientation.signs box11663_0_gram0_right 0 0 3 11 (108883598559678) false = box11663_0_gram28_left := by decide +kernel

def box11663_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram0_right 0 0 3 11 (108883598559678) true).map Grid.toRows)
def box11663_0_gram28_right : Option (Grid 12) := box11663_0_gram28_rightRows.map Grid.ofRows
theorem box11663_0_gram28_right_eq : splitChild? row11663Orientation.signs box11663_0_gram0_right 0 0 3 11 (108883598559678) true = box11663_0_gram28_right := by decide +kernel

theorem box11663_0_gram29_run : box11663_0_gram28_left.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram28_left :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram28_left

def box11663_0_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram28_left 0 0 8 11 (-108883598559678) false).map Grid.toRows)
def box11663_0_gram29_left : Option (Grid 12) := box11663_0_gram29_leftRows.map Grid.ofRows
theorem box11663_0_gram29_left_eq : splitChild? row11663Orientation.signs box11663_0_gram28_left 0 0 8 11 (-108883598559678) false = box11663_0_gram29_left := by decide +kernel

def box11663_0_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram28_left 0 0 8 11 (-108883598559678) true).map Grid.toRows)
def box11663_0_gram29_right : Option (Grid 12) := box11663_0_gram29_rightRows.map Grid.ofRows
theorem box11663_0_gram29_right_eq : splitChild? row11663Orientation.signs box11663_0_gram28_left 0 0 8 11 (-108883598559678) true = box11663_0_gram29_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
