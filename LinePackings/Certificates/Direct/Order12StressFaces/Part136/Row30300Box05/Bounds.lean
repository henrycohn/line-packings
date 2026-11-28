module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box30300_5_start : Option (Grid 12) := box30300_5_startRows.map Grid.ofRows
theorem box30300_5_start_eq : (some (angleStart row30300Pattern row30300Cuts (205635062673177, 206004498580110))) = box30300_5_start := by decide +kernel

def box30300_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_start.bind (run row30300Orientation.signs 5 0x6032326096b8b4987263))).map Grid.toRows)
def box30300_5_gram0_run0 : Option (Grid 12) := box30300_5_gram0_run0Rows.map Grid.ofRows
theorem box30300_5_gram0_run0_eq : (box30300_5_start.bind (run row30300Orientation.signs 5 0x6032326096b8b4987263)) = box30300_5_gram0_run0 := by decide +kernel

theorem box30300_5_gram0_run : box30300_5_start.bind (run row30300Orientation.signs 5 0x6032326096b8b4987263) = box30300_5_gram0_run0 :=
  box30300_5_gram0_run0_eq

def box30300_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram0_run0 0 0 4 5 (112494026408898) false).map Grid.toRows)
def box30300_5_gram0_left : Option (Grid 12) := box30300_5_gram0_leftRows.map Grid.ofRows
theorem box30300_5_gram0_left_eq : splitChild? row30300Orientation.signs box30300_5_gram0_run0 0 0 4 5 (112494026408898) false = box30300_5_gram0_left := by decide +kernel

def box30300_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram0_run0 0 0 4 5 (112494026408898) true).map Grid.toRows)
def box30300_5_gram0_right : Option (Grid 12) := box30300_5_gram0_rightRows.map Grid.ofRows
theorem box30300_5_gram0_right_eq : splitChild? row30300Orientation.signs box30300_5_gram0_run0 0 0 4 5 (112494026408898) true = box30300_5_gram0_right := by decide +kernel

theorem box30300_5_gram1_run : box30300_5_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram0_left

def box30300_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram0_left 0 0 5 6 (105616240065913) false).map Grid.toRows)
def box30300_5_gram1_left : Option (Grid 12) := box30300_5_gram1_leftRows.map Grid.ofRows
theorem box30300_5_gram1_left_eq : splitChild? row30300Orientation.signs box30300_5_gram0_left 0 0 5 6 (105616240065913) false = box30300_5_gram1_left := by decide +kernel

def box30300_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram0_left 0 0 5 6 (105616240065913) true).map Grid.toRows)
def box30300_5_gram1_right : Option (Grid 12) := box30300_5_gram1_rightRows.map Grid.ofRows
theorem box30300_5_gram1_right_eq : splitChild? row30300Orientation.signs box30300_5_gram0_left 0 0 5 6 (105616240065913) true = box30300_5_gram1_right := by decide +kernel

theorem box30300_5_gram2_run : box30300_5_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram1_left

def box30300_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram1_left 0 0 4 5 (65738790323292) false).map Grid.toRows)
def box30300_5_gram2_left : Option (Grid 12) := box30300_5_gram2_leftRows.map Grid.ofRows
theorem box30300_5_gram2_left_eq : splitChild? row30300Orientation.signs box30300_5_gram1_left 0 0 4 5 (65738790323292) false = box30300_5_gram2_left := by decide +kernel

def box30300_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram1_left 0 0 4 5 (65738790323292) true).map Grid.toRows)
def box30300_5_gram2_right : Option (Grid 12) := box30300_5_gram2_rightRows.map Grid.ofRows
theorem box30300_5_gram2_right_eq : splitChild? row30300Orientation.signs box30300_5_gram1_left 0 0 4 5 (65738790323292) true = box30300_5_gram2_right := by decide +kernel

theorem box30300_5_gram6_run : box30300_5_gram2_right.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram2_right :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram2_right

def box30300_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram2_right 0 0 5 6 (62299897151799) false).map Grid.toRows)
def box30300_5_gram6_left : Option (Grid 12) := box30300_5_gram6_leftRows.map Grid.ofRows
theorem box30300_5_gram6_left_eq : splitChild? row30300Orientation.signs box30300_5_gram2_right 0 0 5 6 (62299897151799) false = box30300_5_gram6_left := by decide +kernel

def box30300_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram2_right 0 0 5 6 (62299897151799) true).map Grid.toRows)
def box30300_5_gram6_right : Option (Grid 12) := box30300_5_gram6_rightRows.map Grid.ofRows
theorem box30300_5_gram6_right_eq : splitChild? row30300Orientation.signs box30300_5_gram2_right 0 0 5 6 (62299897151799) true = box30300_5_gram6_right := by decide +kernel

theorem box30300_5_gram18_run : box30300_5_gram6_right.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram6_right :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram6_right

def box30300_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram6_right 0 0 4 5 (89116408366095) false).map Grid.toRows)
def box30300_5_gram18_left : Option (Grid 12) := box30300_5_gram18_leftRows.map Grid.ofRows
theorem box30300_5_gram18_left_eq : splitChild? row30300Orientation.signs box30300_5_gram6_right 0 0 4 5 (89116408366095) false = box30300_5_gram18_left := by decide +kernel

def box30300_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram6_right 0 0 4 5 (89116408366095) true).map Grid.toRows)
def box30300_5_gram18_right : Option (Grid 12) := box30300_5_gram18_rightRows.map Grid.ofRows
theorem box30300_5_gram18_right_eq : splitChild? row30300Orientation.signs box30300_5_gram6_right 0 0 4 5 (89116408366095) true = box30300_5_gram18_right := by decide +kernel

def box30300_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram0_right.bind (run row30300Orientation.signs 4 0x5320a25450425041))).map Grid.toRows)
def box30300_5_gram78_run0 : Option (Grid 12) := box30300_5_gram78_run0Rows.map Grid.ofRows
theorem box30300_5_gram78_run0_eq : (box30300_5_gram0_right.bind (run row30300Orientation.signs 4 0x5320a25450425041)) = box30300_5_gram78_run0 := by decide +kernel

theorem box30300_5_gram78_run : box30300_5_gram0_right.bind (run row30300Orientation.signs 4 0x5320a25450425041) = box30300_5_gram78_run0 :=
  box30300_5_gram78_run0_eq

def box30300_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram78_run0 0 0 5 6 (77946171322582) false).map Grid.toRows)
def box30300_5_gram78_left : Option (Grid 12) := box30300_5_gram78_leftRows.map Grid.ofRows
theorem box30300_5_gram78_left_eq : splitChild? row30300Orientation.signs box30300_5_gram78_run0 0 0 5 6 (77946171322582) false = box30300_5_gram78_left := by decide +kernel

def box30300_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram78_run0 0 0 5 6 (77946171322582) true).map Grid.toRows)
def box30300_5_gram78_right : Option (Grid 12) := box30300_5_gram78_rightRows.map Grid.ofRows
theorem box30300_5_gram78_right_eq : splitChild? row30300Orientation.signs box30300_5_gram78_run0 0 0 5 6 (77946171322582) true = box30300_5_gram78_right := by decide +kernel

def box30300_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_5_gram78_left.bind (run row30300Orientation.signs 3 0x904140515486))).map Grid.toRows)
def box30300_5_gram79_run0 : Option (Grid 12) := box30300_5_gram79_run0Rows.map Grid.ofRows
theorem box30300_5_gram79_run0_eq : (box30300_5_gram78_left.bind (run row30300Orientation.signs 3 0x904140515486)) = box30300_5_gram79_run0 := by decide +kernel

theorem box30300_5_gram79_run : box30300_5_gram78_left.bind (run row30300Orientation.signs 3 0x904140515486) = box30300_5_gram79_run0 :=
  box30300_5_gram79_run0_eq

def box30300_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram79_run0 0 0 4 5 (144897181660515) false).map Grid.toRows)
def box30300_5_gram79_left : Option (Grid 12) := box30300_5_gram79_leftRows.map Grid.ofRows
theorem box30300_5_gram79_left_eq : splitChild? row30300Orientation.signs box30300_5_gram79_run0 0 0 4 5 (144897181660515) false = box30300_5_gram79_left := by decide +kernel

def box30300_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram79_run0 0 0 4 5 (144897181660515) true).map Grid.toRows)
def box30300_5_gram79_right : Option (Grid 12) := box30300_5_gram79_rightRows.map Grid.ofRows
theorem box30300_5_gram79_right_eq : splitChild? row30300Orientation.signs box30300_5_gram79_run0 0 0 4 5 (144897181660515) true = box30300_5_gram79_right := by decide +kernel

theorem box30300_5_gram80_run : box30300_5_gram79_left.bind (run row30300Orientation.signs 0 0x0) = box30300_5_gram79_left :=
  run_from_zero row30300Orientation.signs 0 box30300_5_gram79_left

def box30300_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram79_left 0 0 5 6 (48464862780134) false).map Grid.toRows)
def box30300_5_gram80_left : Option (Grid 12) := box30300_5_gram80_leftRows.map Grid.ofRows
theorem box30300_5_gram80_left_eq : splitChild? row30300Orientation.signs box30300_5_gram79_left 0 0 5 6 (48464862780134) false = box30300_5_gram80_left := by decide +kernel

def box30300_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_5_gram79_left 0 0 5 6 (48464862780134) true).map Grid.toRows)
def box30300_5_gram80_right : Option (Grid 12) := box30300_5_gram80_rightRows.map Grid.ofRows
theorem box30300_5_gram80_right_eq : splitChild? row30300Orientation.signs box30300_5_gram79_left 0 0 5 6 (48464862780134) true = box30300_5_gram80_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
