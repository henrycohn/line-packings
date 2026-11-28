module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box27658_0_start : Option (Grid 12) := box27658_0_startRows.map Grid.ofRows
theorem box27658_0_start_eq : (some (angleStart row27658Pattern row27658Cuts (203787883138514, 204157319045446))) = box27658_0_start := by decide +kernel

def box27658_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_start.bind (run row27658Orientation.signs 2 0xb1849563))).map Grid.toRows)
def box27658_0_gram0_run0 : Option (Grid 12) := box27658_0_gram0_run0Rows.map Grid.ofRows
theorem box27658_0_gram0_run0_eq : (box27658_0_start.bind (run row27658Orientation.signs 2 0xb1849563)) = box27658_0_gram0_run0 := by decide +kernel

theorem box27658_0_gram0_run : box27658_0_start.bind (run row27658Orientation.signs 2 0xb1849563) = box27658_0_gram0_run0 :=
  box27658_0_gram0_run0_eq

def box27658_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram0_run0 0 0 0 7 (108883598559678) false).map Grid.toRows)
def box27658_0_gram0_left : Option (Grid 12) := box27658_0_gram0_leftRows.map Grid.ofRows
theorem box27658_0_gram0_left_eq : splitChild? row27658Orientation.signs box27658_0_gram0_run0 0 0 0 7 (108883598559678) false = box27658_0_gram0_left := by decide +kernel

def box27658_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram0_run0 0 0 0 7 (108883598559678) true).map Grid.toRows)
def box27658_0_gram0_right : Option (Grid 12) := box27658_0_gram0_rightRows.map Grid.ofRows
theorem box27658_0_gram0_right_eq : splitChild? row27658Orientation.signs box27658_0_gram0_run0 0 0 0 7 (108883598559678) true = box27658_0_gram0_right := by decide +kernel

theorem box27658_0_gram1_run : box27658_0_gram0_left.bind (run row27658Orientation.signs 0 0x0) = box27658_0_gram0_left :=
  run_from_zero row27658Orientation.signs 0 box27658_0_gram0_left

def box27658_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram0_left 0 0 1 7 (-104283252478444) false).map Grid.toRows)
def box27658_0_gram1_left : Option (Grid 12) := box27658_0_gram1_leftRows.map Grid.ofRows
theorem box27658_0_gram1_left_eq : splitChild? row27658Orientation.signs box27658_0_gram0_left 0 0 1 7 (-104283252478444) false = box27658_0_gram1_left := by decide +kernel

def box27658_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram0_left 0 0 1 7 (-104283252478444) true).map Grid.toRows)
def box27658_0_gram1_right : Option (Grid 12) := box27658_0_gram1_rightRows.map Grid.ofRows
theorem box27658_0_gram1_right_eq : splitChild? row27658Orientation.signs box27658_0_gram0_left 0 0 1 7 (-104283252478444) true = box27658_0_gram1_right := by decide +kernel

def box27658_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram1_left.bind (run row27658Orientation.signs 1 0x8271))).map Grid.toRows)
def box27658_0_gram2_run0 : Option (Grid 12) := box27658_0_gram2_run0Rows.map Grid.ofRows
theorem box27658_0_gram2_run0_eq : (box27658_0_gram1_left.bind (run row27658Orientation.signs 1 0x8271)) = box27658_0_gram2_run0 := by decide +kernel

theorem box27658_0_gram2_run : box27658_0_gram1_left.bind (run row27658Orientation.signs 1 0x8271) = box27658_0_gram2_run0 :=
  box27658_0_gram2_run0_eq

def box27658_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram2_run0 0 0 0 7 (61246738316794) false).map Grid.toRows)
def box27658_0_gram2_left : Option (Grid 12) := box27658_0_gram2_leftRows.map Grid.ofRows
theorem box27658_0_gram2_left_eq : splitChild? row27658Orientation.signs box27658_0_gram2_run0 0 0 0 7 (61246738316794) false = box27658_0_gram2_left := by decide +kernel

def box27658_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram2_run0 0 0 0 7 (61246738316794) true).map Grid.toRows)
def box27658_0_gram2_right : Option (Grid 12) := box27658_0_gram2_rightRows.map Grid.ofRows
theorem box27658_0_gram2_right_eq : splitChild? row27658Orientation.signs box27658_0_gram2_run0 0 0 0 7 (61246738316794) true = box27658_0_gram2_right := by decide +kernel

theorem box27658_0_gram43_run : box27658_0_gram1_right.bind (run row27658Orientation.signs 0 0x0) = box27658_0_gram1_right :=
  run_from_zero row27658Orientation.signs 0 box27658_0_gram1_right

def box27658_0_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram1_right 0 0 0 7 (61246738316794) false).map Grid.toRows)
def box27658_0_gram43_left : Option (Grid 12) := box27658_0_gram43_leftRows.map Grid.ofRows
theorem box27658_0_gram43_left_eq : splitChild? row27658Orientation.signs box27658_0_gram1_right 0 0 0 7 (61246738316794) false = box27658_0_gram43_left := by decide +kernel

def box27658_0_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram1_right 0 0 0 7 (61246738316794) true).map Grid.toRows)
def box27658_0_gram43_right : Option (Grid 12) := box27658_0_gram43_rightRows.map Grid.ofRows
theorem box27658_0_gram43_right_eq : splitChild? row27658Orientation.signs box27658_0_gram1_right 0 0 0 7 (61246738316794) true = box27658_0_gram43_right := by decide +kernel

theorem box27658_0_gram45_run : box27658_0_gram43_right.bind (run row27658Orientation.signs 0 0x0) = box27658_0_gram43_right :=
  run_from_zero row27658Orientation.signs 0 box27658_0_gram43_right

def box27658_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram43_right 0 0 1 7 (-58946565276177) false).map Grid.toRows)
def box27658_0_gram45_left : Option (Grid 12) := box27658_0_gram45_leftRows.map Grid.ofRows
theorem box27658_0_gram45_left_eq : splitChild? row27658Orientation.signs box27658_0_gram43_right 0 0 1 7 (-58946565276177) false = box27658_0_gram45_left := by decide +kernel

def box27658_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram43_right 0 0 1 7 (-58946565276177) true).map Grid.toRows)
def box27658_0_gram45_right : Option (Grid 12) := box27658_0_gram45_rightRows.map Grid.ofRows
theorem box27658_0_gram45_right_eq : splitChild? row27658Orientation.signs box27658_0_gram43_right 0 0 1 7 (-58946565276177) true = box27658_0_gram45_right := by decide +kernel

def box27658_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram45_left.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
def box27658_0_gram46_run0 : Option (Grid 12) := box27658_0_gram46_run0Rows.map Grid.ofRows
theorem box27658_0_gram46_run0_eq : (box27658_0_gram45_left.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_0_gram46_run0 := by decide +kernel

theorem box27658_0_gram46_run : box27658_0_gram45_left.bind (run row27658Orientation.signs 2 0x85415471) = box27658_0_gram46_run0 :=
  box27658_0_gram46_run0_eq

def box27658_0_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram46_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
def box27658_0_gram46_left : Option (Grid 12) := box27658_0_gram46_leftRows.map Grid.ofRows
theorem box27658_0_gram46_left_eq : splitChild? row27658Orientation.signs box27658_0_gram46_run0 0 0 0 7 (85065168438236) false = box27658_0_gram46_left := by decide +kernel

def box27658_0_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram46_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
def box27658_0_gram46_right : Option (Grid 12) := box27658_0_gram46_rightRows.map Grid.ofRows
theorem box27658_0_gram46_right_eq : splitChild? row27658Orientation.signs box27658_0_gram46_run0 0 0 0 7 (85065168438236) true = box27658_0_gram46_right := by decide +kernel

def box27658_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_0_gram0_right.bind (run row27658Orientation.signs 1 0x6072))).map Grid.toRows)
def box27658_0_gram76_run0 : Option (Grid 12) := box27658_0_gram76_run0Rows.map Grid.ofRows
theorem box27658_0_gram76_run0_eq : (box27658_0_gram0_right.bind (run row27658Orientation.signs 1 0x6072)) = box27658_0_gram76_run0 := by decide +kernel

theorem box27658_0_gram76_run : box27658_0_gram0_right.bind (run row27658Orientation.signs 1 0x6072) = box27658_0_gram76_run0 :=
  box27658_0_gram76_run0_eq

def box27658_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram76_run0 0 0 1 7 (-77661377087125) false).map Grid.toRows)
def box27658_0_gram76_left : Option (Grid 12) := box27658_0_gram76_leftRows.map Grid.ofRows
theorem box27658_0_gram76_left_eq : splitChild? row27658Orientation.signs box27658_0_gram76_run0 0 0 1 7 (-77661377087125) false = box27658_0_gram76_left := by decide +kernel

def box27658_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_0_gram76_run0 0 0 1 7 (-77661377087125) true).map Grid.toRows)
def box27658_0_gram76_right : Option (Grid 12) := box27658_0_gram76_rightRows.map Grid.ofRows
theorem box27658_0_gram76_right_eq : splitChild? row27658Orientation.signs box27658_0_gram76_run0 0 0 1 7 (-77661377087125) true = box27658_0_gram76_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
