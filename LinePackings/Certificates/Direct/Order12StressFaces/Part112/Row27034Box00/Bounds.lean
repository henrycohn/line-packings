module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box27034_0_start : Option (Grid 12) := box27034_0_startRows.map Grid.ofRows
theorem box27034_0_start_eq : (some (angleStart row27034Pattern row27034Cuts (203787883138514, 204157319045446))) = box27034_0_start := by decide +kernel

def box27034_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_start.bind (run row27034Orientation.signs 10 0x4210321021303210213032102130321021303210))).map Grid.toRows)
def box27034_0_gram0_run0 : Option (Grid 12) := box27034_0_gram0_run0Rows.map Grid.ofRows
theorem box27034_0_gram0_run0_eq : (box27034_0_start.bind (run row27034Orientation.signs 10 0x4210321021303210213032102130321021303210)) = box27034_0_gram0_run0 := by decide +kernel

theorem box27034_0_gram0_run : box27034_0_start.bind (run row27034Orientation.signs 10 0x4210321021303210213032102130321021303210) = box27034_0_gram0_run0 :=
  box27034_0_gram0_run0_eq

def box27034_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram0_run0 0 0 0 11 (12623496467615) false).map Grid.toRows)
def box27034_0_gram0_left : Option (Grid 12) := box27034_0_gram0_leftRows.map Grid.ofRows
theorem box27034_0_gram0_left_eq : splitChild? row27034Orientation.signs box27034_0_gram0_run0 0 0 0 11 (12623496467615) false = box27034_0_gram0_left := by decide +kernel

def box27034_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram0_run0 0 0 0 11 (12623496467615) true).map Grid.toRows)
def box27034_0_gram0_right : Option (Grid 12) := box27034_0_gram0_rightRows.map Grid.ofRows
theorem box27034_0_gram0_right_eq : splitChild? row27034Orientation.signs box27034_0_gram0_run0 0 0 0 11 (12623496467615) true = box27034_0_gram0_right := by decide +kernel

theorem box27034_0_gram84_run : box27034_0_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram0_right

def box27034_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram0_right 0 0 0 11 (108390407756530) false).map Grid.toRows)
def box27034_0_gram84_left : Option (Grid 12) := box27034_0_gram84_leftRows.map Grid.ofRows
theorem box27034_0_gram84_left_eq : splitChild? row27034Orientation.signs box27034_0_gram0_right 0 0 0 11 (108390407756530) false = box27034_0_gram84_left := by decide +kernel

def box27034_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram0_right 0 0 0 11 (108390407756530) true).map Grid.toRows)
def box27034_0_gram84_right : Option (Grid 12) := box27034_0_gram84_rightRows.map Grid.ofRows
theorem box27034_0_gram84_right_eq : splitChild? row27034Orientation.signs box27034_0_gram0_right 0 0 0 11 (108390407756530) true = box27034_0_gram84_right := by decide +kernel

theorem box27034_0_gram85_run : box27034_0_gram84_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram84_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram84_left

def box27034_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram84_left 0 0 0 6 (108883598559678) false).map Grid.toRows)
def box27034_0_gram85_left : Option (Grid 12) := box27034_0_gram85_leftRows.map Grid.ofRows
theorem box27034_0_gram85_left_eq : splitChild? row27034Orientation.signs box27034_0_gram84_left 0 0 0 6 (108883598559678) false = box27034_0_gram85_left := by decide +kernel

def box27034_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram84_left 0 0 0 6 (108883598559678) true).map Grid.toRows)
def box27034_0_gram85_right : Option (Grid 12) := box27034_0_gram85_rightRows.map Grid.ofRows
theorem box27034_0_gram85_right_eq : splitChild? row27034Orientation.signs box27034_0_gram84_left 0 0 0 6 (108883598559678) true = box27034_0_gram85_right := by decide +kernel

def box27034_0_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram85_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_0_gram165_run0 : Option (Grid 12) := box27034_0_gram165_run0Rows.map Grid.ofRows
theorem box27034_0_gram165_run0_eq : (box27034_0_gram85_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_0_gram165_run0 := by decide +kernel

theorem box27034_0_gram165_run : box27034_0_gram85_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_0_gram165_run0 :=
  box27034_0_gram165_run0_eq

def box27034_0_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram165_run0 0 0 4 6 (-108883598559678) false).map Grid.toRows)
def box27034_0_gram165_left : Option (Grid 12) := box27034_0_gram165_leftRows.map Grid.ofRows
theorem box27034_0_gram165_left_eq : splitChild? row27034Orientation.signs box27034_0_gram165_run0 0 0 4 6 (-108883598559678) false = box27034_0_gram165_left := by decide +kernel

def box27034_0_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram165_run0 0 0 4 6 (-108883598559678) true).map Grid.toRows)
def box27034_0_gram165_right : Option (Grid 12) := box27034_0_gram165_rightRows.map Grid.ofRows
theorem box27034_0_gram165_right_eq : splitChild? row27034Orientation.signs box27034_0_gram165_run0 0 0 4 6 (-108883598559678) true = box27034_0_gram165_right := by decide +kernel

theorem box27034_0_gram280_run : box27034_0_gram84_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram84_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram84_right

def box27034_0_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram84_right 0 0 0 6 (108883598559678) false).map Grid.toRows)
def box27034_0_gram280_left : Option (Grid 12) := box27034_0_gram280_leftRows.map Grid.ofRows
theorem box27034_0_gram280_left_eq : splitChild? row27034Orientation.signs box27034_0_gram84_right 0 0 0 6 (108883598559678) false = box27034_0_gram280_left := by decide +kernel

def box27034_0_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram84_right 0 0 0 6 (108883598559678) true).map Grid.toRows)
def box27034_0_gram280_right : Option (Grid 12) := box27034_0_gram280_rightRows.map Grid.ofRows
theorem box27034_0_gram280_right_eq : splitChild? row27034Orientation.signs box27034_0_gram84_right 0 0 0 6 (108883598559678) true = box27034_0_gram280_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
