module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27773_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27773_13_start : Option (Grid 12) := box27773_13_startRows.map Grid.ofRows
theorem box27773_13_start_eq : (some (angleStart row27773Pattern row27773Cuts (208590549928640, 208959985835573))) = box27773_13_start := by decide +kernel

def box27773_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_start.bind (run row27773Orientation.signs 4 0xa6b4b2649264a781))).map Grid.toRows)
def box27773_13_gram0_run0 : Option (Grid 12) := box27773_13_gram0_run0Rows.map Grid.ofRows
theorem box27773_13_gram0_run0_eq : (box27773_13_start.bind (run row27773Orientation.signs 4 0xa6b4b2649264a781)) = box27773_13_gram0_run0 := by decide +kernel

theorem box27773_13_gram0_run : box27773_13_start.bind (run row27773Orientation.signs 4 0xa6b4b2649264a781) = box27773_13_gram0_run0 :=
  box27773_13_gram0_run0_eq

def box27773_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram0_run0 0 0 0 5 (120321873988820) false).map Grid.toRows)
def box27773_13_gram0_left : Option (Grid 12) := box27773_13_gram0_leftRows.map Grid.ofRows
theorem box27773_13_gram0_left_eq : splitChild? row27773Orientation.signs box27773_13_gram0_run0 0 0 0 5 (120321873988820) false = box27773_13_gram0_left := by decide +kernel

def box27773_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram0_run0 0 0 0 5 (120321873988820) true).map Grid.toRows)
def box27773_13_gram0_right : Option (Grid 12) := box27773_13_gram0_rightRows.map Grid.ofRows
theorem box27773_13_gram0_right_eq : splitChild? row27773Orientation.signs box27773_13_gram0_run0 0 0 0 5 (120321873988820) true = box27773_13_gram0_right := by decide +kernel

theorem box27773_13_gram1_run : box27773_13_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_13_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_13_gram0_left

def box27773_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram0_left 0 0 1 2 (91611540559708) false).map Grid.toRows)
def box27773_13_gram1_left : Option (Grid 12) := box27773_13_gram1_leftRows.map Grid.ofRows
theorem box27773_13_gram1_left_eq : splitChild? row27773Orientation.signs box27773_13_gram0_left 0 0 1 2 (91611540559708) false = box27773_13_gram1_left := by decide +kernel

def box27773_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram0_left 0 0 1 2 (91611540559708) true).map Grid.toRows)
def box27773_13_gram1_right : Option (Grid 12) := box27773_13_gram1_rightRows.map Grid.ofRows
theorem box27773_13_gram1_right_eq : splitChild? row27773Orientation.signs box27773_13_gram0_left 0 0 1 2 (91611540559708) true = box27773_13_gram1_right := by decide +kernel

theorem box27773_13_gram2_run : box27773_13_gram1_left.bind (run row27773Orientation.signs 0 0x0) = box27773_13_gram1_left :=
  run_from_zero row27773Orientation.signs 0 box27773_13_gram1_left

def box27773_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram1_left 0 0 0 5 (76002818065444) false).map Grid.toRows)
def box27773_13_gram2_left : Option (Grid 12) := box27773_13_gram2_leftRows.map Grid.ofRows
theorem box27773_13_gram2_left_eq : splitChild? row27773Orientation.signs box27773_13_gram1_left 0 0 0 5 (76002818065444) false = box27773_13_gram2_left := by decide +kernel

def box27773_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram1_left 0 0 0 5 (76002818065444) true).map Grid.toRows)
def box27773_13_gram2_right : Option (Grid 12) := box27773_13_gram2_rightRows.map Grid.ofRows
theorem box27773_13_gram2_right_eq : splitChild? row27773Orientation.signs box27773_13_gram1_left 0 0 0 5 (76002818065444) true = box27773_13_gram2_right := by decide +kernel

theorem box27773_13_gram10_run : box27773_13_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_13_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_13_gram2_right

def box27773_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram2_right 0 0 1 2 (59646916331018) false).map Grid.toRows)
def box27773_13_gram10_left : Option (Grid 12) := box27773_13_gram10_leftRows.map Grid.ofRows
theorem box27773_13_gram10_left_eq : splitChild? row27773Orientation.signs box27773_13_gram2_right 0 0 1 2 (59646916331018) false = box27773_13_gram10_left := by decide +kernel

def box27773_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram2_right 0 0 1 2 (59646916331018) true).map Grid.toRows)
def box27773_13_gram10_right : Option (Grid 12) := box27773_13_gram10_rightRows.map Grid.ofRows
theorem box27773_13_gram10_right_eq : splitChild? row27773Orientation.signs box27773_13_gram2_right 0 0 1 2 (59646916331018) true = box27773_13_gram10_right := by decide +kernel

def box27773_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram10_right.bind (run row27773Orientation.signs 3 0x637276423210))).map Grid.toRows)
def box27773_13_gram22_run0 : Option (Grid 12) := box27773_13_gram22_run0Rows.map Grid.ofRows
theorem box27773_13_gram22_run0_eq : (box27773_13_gram10_right.bind (run row27773Orientation.signs 3 0x637276423210)) = box27773_13_gram22_run0 := by decide +kernel

theorem box27773_13_gram22_run : box27773_13_gram10_right.bind (run row27773Orientation.signs 3 0x637276423210) = box27773_13_gram22_run0 :=
  box27773_13_gram22_run0_eq

def box27773_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram22_run0 0 0 0 5 (98162346027132) false).map Grid.toRows)
def box27773_13_gram22_left : Option (Grid 12) := box27773_13_gram22_leftRows.map Grid.ofRows
theorem box27773_13_gram22_left_eq : splitChild? row27773Orientation.signs box27773_13_gram22_run0 0 0 0 5 (98162346027132) false = box27773_13_gram22_left := by decide +kernel

def box27773_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram22_run0 0 0 0 5 (98162346027132) true).map Grid.toRows)
def box27773_13_gram22_right : Option (Grid 12) := box27773_13_gram22_rightRows.map Grid.ofRows
theorem box27773_13_gram22_right_eq : splitChild? row27773Orientation.signs box27773_13_gram22_run0 0 0 0 5 (98162346027132) true = box27773_13_gram22_right := by decide +kernel

theorem box27773_13_gram60_run : box27773_13_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_13_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_13_gram0_right

def box27773_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram0_right 0 0 1 2 (91611540559708) false).map Grid.toRows)
def box27773_13_gram60_left : Option (Grid 12) := box27773_13_gram60_leftRows.map Grid.ofRows
theorem box27773_13_gram60_left_eq : splitChild? row27773Orientation.signs box27773_13_gram0_right 0 0 1 2 (91611540559708) false = box27773_13_gram60_left := by decide +kernel

def box27773_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram0_right 0 0 1 2 (91611540559708) true).map Grid.toRows)
def box27773_13_gram60_right : Option (Grid 12) := box27773_13_gram60_rightRows.map Grid.ofRows
theorem box27773_13_gram60_right_eq : splitChild? row27773Orientation.signs box27773_13_gram0_right 0 0 1 2 (91611540559708) true = box27773_13_gram60_right := by decide +kernel

theorem box27773_13_gram61_run : box27773_13_gram60_left.bind (run row27773Orientation.signs 0 0x0) = box27773_13_gram60_left :=
  run_from_zero row27773Orientation.signs 0 box27773_13_gram60_left

def box27773_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram60_left 0 0 0 5 (164640929912196) false).map Grid.toRows)
def box27773_13_gram61_left : Option (Grid 12) := box27773_13_gram61_leftRows.map Grid.ofRows
theorem box27773_13_gram61_left_eq : splitChild? row27773Orientation.signs box27773_13_gram60_left 0 0 0 5 (164640929912196) false = box27773_13_gram61_left := by decide +kernel

def box27773_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram60_left 0 0 0 5 (164640929912196) true).map Grid.toRows)
def box27773_13_gram61_right : Option (Grid 12) := box27773_13_gram61_rightRows.map Grid.ofRows
theorem box27773_13_gram61_right_eq : splitChild? row27773Orientation.signs box27773_13_gram60_left 0 0 0 5 (164640929912196) true = box27773_13_gram61_right := by decide +kernel

def box27773_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram61_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
def box27773_13_gram62_run0 : Option (Grid 12) := box27773_13_gram62_run0Rows.map Grid.ofRows
theorem box27773_13_gram62_run0_eq : (box27773_13_gram61_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_13_gram62_run0 := by decide +kernel

theorem box27773_13_gram62_run : box27773_13_gram61_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_13_gram62_run0 :=
  box27773_13_gram62_run0_eq

def box27773_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram62_run0 0 0 1 2 (59646916331018) false).map Grid.toRows)
def box27773_13_gram62_left : Option (Grid 12) := box27773_13_gram62_leftRows.map Grid.ofRows
theorem box27773_13_gram62_left_eq : splitChild? row27773Orientation.signs box27773_13_gram62_run0 0 0 1 2 (59646916331018) false = box27773_13_gram62_left := by decide +kernel

def box27773_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram62_run0 0 0 1 2 (59646916331018) true).map Grid.toRows)
def box27773_13_gram62_right : Option (Grid 12) := box27773_13_gram62_rightRows.map Grid.ofRows
theorem box27773_13_gram62_right_eq : splitChild? row27773Orientation.signs box27773_13_gram62_run0 0 0 1 2 (59646916331018) true = box27773_13_gram62_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
