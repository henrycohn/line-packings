module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box27031_0_start : Option (Grid 12) := box27031_0_startRows.map Grid.ofRows
theorem box27031_0_start_eq : (some (angleStart row27031Pattern row27031Cuts (203787883138514, 204157319045446))) = box27031_0_start := by decide +kernel

def box27031_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_start.bind (run row27031Orientation.signs 10 0x4210213032102130321021303210213032102130))).map Grid.toRows)
def box27031_0_gram0_run0 : Option (Grid 12) := box27031_0_gram0_run0Rows.map Grid.ofRows
theorem box27031_0_gram0_run0_eq : (box27031_0_start.bind (run row27031Orientation.signs 10 0x4210213032102130321021303210213032102130)) = box27031_0_gram0_run0 := by decide +kernel

theorem box27031_0_gram0_run : box27031_0_start.bind (run row27031Orientation.signs 10 0x4210213032102130321021303210213032102130) = box27031_0_gram0_run0 :=
  box27031_0_gram0_run0_eq

def box27031_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram0_run0 0 0 0 10 (-12623496467615) false).map Grid.toRows)
def box27031_0_gram0_left : Option (Grid 12) := box27031_0_gram0_leftRows.map Grid.ofRows
theorem box27031_0_gram0_left_eq : splitChild? row27031Orientation.signs box27031_0_gram0_run0 0 0 0 10 (-12623496467615) false = box27031_0_gram0_left := by decide +kernel

def box27031_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram0_run0 0 0 0 10 (-12623496467615) true).map Grid.toRows)
def box27031_0_gram0_right : Option (Grid 12) := box27031_0_gram0_rightRows.map Grid.ofRows
theorem box27031_0_gram0_right_eq : splitChild? row27031Orientation.signs box27031_0_gram0_run0 0 0 0 10 (-12623496467615) true = box27031_0_gram0_right := by decide +kernel

theorem box27031_0_gram1_run : box27031_0_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram0_left

def box27031_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram0_left 0 0 0 10 (-108390407756531) false).map Grid.toRows)
def box27031_0_gram1_left : Option (Grid 12) := box27031_0_gram1_leftRows.map Grid.ofRows
theorem box27031_0_gram1_left_eq : splitChild? row27031Orientation.signs box27031_0_gram0_left 0 0 0 10 (-108390407756531) false = box27031_0_gram1_left := by decide +kernel

def box27031_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram0_left 0 0 0 10 (-108390407756531) true).map Grid.toRows)
def box27031_0_gram1_right : Option (Grid 12) := box27031_0_gram1_rightRows.map Grid.ofRows
theorem box27031_0_gram1_right_eq : splitChild? row27031Orientation.signs box27031_0_gram0_left 0 0 0 10 (-108390407756531) true = box27031_0_gram1_right := by decide +kernel

theorem box27031_0_gram2_run : box27031_0_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram1_left

def box27031_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram1_left 0 0 0 7 (108883598559678) false).map Grid.toRows)
def box27031_0_gram2_left : Option (Grid 12) := box27031_0_gram2_leftRows.map Grid.ofRows
theorem box27031_0_gram2_left_eq : splitChild? row27031Orientation.signs box27031_0_gram1_left 0 0 0 7 (108883598559678) false = box27031_0_gram2_left := by decide +kernel

def box27031_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram1_left 0 0 0 7 (108883598559678) true).map Grid.toRows)
def box27031_0_gram2_right : Option (Grid 12) := box27031_0_gram2_rightRows.map Grid.ofRows
theorem box27031_0_gram2_right_eq : splitChild? row27031Orientation.signs box27031_0_gram1_left 0 0 0 7 (108883598559678) true = box27031_0_gram2_right := by decide +kernel

theorem box27031_0_gram125_run : box27031_0_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram1_right

def box27031_0_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram1_right 0 0 0 7 (108883598559678) false).map Grid.toRows)
def box27031_0_gram125_left : Option (Grid 12) := box27031_0_gram125_leftRows.map Grid.ofRows
theorem box27031_0_gram125_left_eq : splitChild? row27031Orientation.signs box27031_0_gram1_right 0 0 0 7 (108883598559678) false = box27031_0_gram125_left := by decide +kernel

def box27031_0_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram1_right 0 0 0 7 (108883598559678) true).map Grid.toRows)
def box27031_0_gram125_right : Option (Grid 12) := box27031_0_gram125_rightRows.map Grid.ofRows
theorem box27031_0_gram125_right_eq : splitChild? row27031Orientation.signs box27031_0_gram1_right 0 0 0 7 (108883598559678) true = box27031_0_gram125_right := by decide +kernel

def box27031_0_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram125_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_0_gram205_run0 : Option (Grid 12) := box27031_0_gram205_run0Rows.map Grid.ofRows
theorem box27031_0_gram205_run0_eq : (box27031_0_gram125_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_0_gram205_run0 := by decide +kernel

theorem box27031_0_gram205_run : box27031_0_gram125_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_0_gram205_run0 :=
  box27031_0_gram205_run0_eq

def box27031_0_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram205_run0 0 0 4 7 (-108883598559678) false).map Grid.toRows)
def box27031_0_gram205_left : Option (Grid 12) := box27031_0_gram205_leftRows.map Grid.ofRows
theorem box27031_0_gram205_left_eq : splitChild? row27031Orientation.signs box27031_0_gram205_run0 0 0 4 7 (-108883598559678) false = box27031_0_gram205_left := by decide +kernel

def box27031_0_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram205_run0 0 0 4 7 (-108883598559678) true).map Grid.toRows)
def box27031_0_gram205_right : Option (Grid 12) := box27031_0_gram205_rightRows.map Grid.ofRows
theorem box27031_0_gram205_right_eq : splitChild? row27031Orientation.signs box27031_0_gram205_run0 0 0 4 7 (-108883598559678) true = box27031_0_gram205_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
