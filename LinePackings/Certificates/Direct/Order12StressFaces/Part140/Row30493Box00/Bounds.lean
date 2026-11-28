module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box30493_0_start : Option (Grid 12) := box30493_0_startRows.map Grid.ofRows
theorem box30493_0_start_eq : (some (angleStart row30493Pattern row30493Cuts (203787883138514, 204157319045446))) = box30493_0_start := by decide +kernel

def box30493_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_start.bind (run row30493Orientation.signs 3 0xb275b1655061))).map Grid.toRows)
def box30493_0_gram0_run0 : Option (Grid 12) := box30493_0_gram0_run0Rows.map Grid.ofRows
theorem box30493_0_gram0_run0_eq : (box30493_0_start.bind (run row30493Orientation.signs 3 0xb275b1655061)) = box30493_0_gram0_run0 := by decide +kernel

theorem box30493_0_gram0_run : box30493_0_start.bind (run row30493Orientation.signs 3 0xb275b1655061) = box30493_0_gram0_run0 :=
  box30493_0_gram0_run0_eq

def box30493_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram0_run0 0 0 2 3 (108883598559678) false).map Grid.toRows)
def box30493_0_gram0_left : Option (Grid 12) := box30493_0_gram0_leftRows.map Grid.ofRows
theorem box30493_0_gram0_left_eq : splitChild? row30493Orientation.signs box30493_0_gram0_run0 0 0 2 3 (108883598559678) false = box30493_0_gram0_left := by decide +kernel

def box30493_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram0_run0 0 0 2 3 (108883598559678) true).map Grid.toRows)
def box30493_0_gram0_right : Option (Grid 12) := box30493_0_gram0_rightRows.map Grid.ofRows
theorem box30493_0_gram0_right_eq : splitChild? row30493Orientation.signs box30493_0_gram0_run0 0 0 2 3 (108883598559678) true = box30493_0_gram0_right := by decide +kernel

theorem box30493_0_gram1_run : box30493_0_gram0_left.bind (run row30493Orientation.signs 0 0x0) = box30493_0_gram0_left :=
  run_from_zero row30493Orientation.signs 0 box30493_0_gram0_left

def box30493_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram0_left 0 0 3 5 (-108883598559678) false).map Grid.toRows)
def box30493_0_gram1_left : Option (Grid 12) := box30493_0_gram1_leftRows.map Grid.ofRows
theorem box30493_0_gram1_left_eq : splitChild? row30493Orientation.signs box30493_0_gram0_left 0 0 3 5 (-108883598559678) false = box30493_0_gram1_left := by decide +kernel

def box30493_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram0_left 0 0 3 5 (-108883598559678) true).map Grid.toRows)
def box30493_0_gram1_right : Option (Grid 12) := box30493_0_gram1_rightRows.map Grid.ofRows
theorem box30493_0_gram1_right_eq : splitChild? row30493Orientation.signs box30493_0_gram0_left 0 0 3 5 (-108883598559678) true = box30493_0_gram1_right := by decide +kernel

theorem box30493_0_gram37_run : box30493_0_gram1_right.bind (run row30493Orientation.signs 0 0x0) = box30493_0_gram1_right :=
  run_from_zero row30493Orientation.signs 0 box30493_0_gram1_right

def box30493_0_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram1_right 0 0 2 3 (61246738316794) false).map Grid.toRows)
def box30493_0_gram37_left : Option (Grid 12) := box30493_0_gram37_leftRows.map Grid.ofRows
theorem box30493_0_gram37_left_eq : splitChild? row30493Orientation.signs box30493_0_gram1_right 0 0 2 3 (61246738316794) false = box30493_0_gram37_left := by decide +kernel

def box30493_0_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram1_right 0 0 2 3 (61246738316794) true).map Grid.toRows)
def box30493_0_gram37_right : Option (Grid 12) := box30493_0_gram37_rightRows.map Grid.ofRows
theorem box30493_0_gram37_right_eq : splitChild? row30493Orientation.signs box30493_0_gram1_right 0 0 2 3 (61246738316794) true = box30493_0_gram37_right := by decide +kernel

def box30493_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram37_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_0_gram45_run0 : Option (Grid 12) := box30493_0_gram45_run0Rows.map Grid.ofRows
theorem box30493_0_gram45_run0_eq : (box30493_0_gram37_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_0_gram45_run0 := by decide +kernel

theorem box30493_0_gram45_run : box30493_0_gram37_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_0_gram45_run0 :=
  box30493_0_gram45_run0_eq

def box30493_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram45_run0 0 0 3 5 (-61246738316794) false).map Grid.toRows)
def box30493_0_gram45_left : Option (Grid 12) := box30493_0_gram45_leftRows.map Grid.ofRows
theorem box30493_0_gram45_left_eq : splitChild? row30493Orientation.signs box30493_0_gram45_run0 0 0 3 5 (-61246738316794) false = box30493_0_gram45_left := by decide +kernel

def box30493_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram45_run0 0 0 3 5 (-61246738316794) true).map Grid.toRows)
def box30493_0_gram45_right : Option (Grid 12) := box30493_0_gram45_rightRows.map Grid.ofRows
theorem box30493_0_gram45_right_eq : splitChild? row30493Orientation.signs box30493_0_gram45_run0 0 0 3 5 (-61246738316794) true = box30493_0_gram45_right := by decide +kernel

theorem box30493_0_gram46_run : box30493_0_gram45_left.bind (run row30493Orientation.signs 0 0x0) = box30493_0_gram45_left :=
  run_from_zero row30493Orientation.signs 0 box30493_0_gram45_left

def box30493_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram45_left 0 0 2 3 (85065168438236) false).map Grid.toRows)
def box30493_0_gram46_left : Option (Grid 12) := box30493_0_gram46_leftRows.map Grid.ofRows
theorem box30493_0_gram46_left_eq : splitChild? row30493Orientation.signs box30493_0_gram45_left 0 0 2 3 (85065168438236) false = box30493_0_gram46_left := by decide +kernel

def box30493_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram45_left 0 0 2 3 (85065168438236) true).map Grid.toRows)
def box30493_0_gram46_right : Option (Grid 12) := box30493_0_gram46_rightRows.map Grid.ofRows
theorem box30493_0_gram46_right_eq : splitChild? row30493Orientation.signs box30493_0_gram45_left 0 0 2 3 (85065168438236) true = box30493_0_gram46_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
