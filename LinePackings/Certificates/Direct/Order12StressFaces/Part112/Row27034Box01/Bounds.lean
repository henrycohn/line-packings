module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box27034_1_start : Option (Grid 12) := box27034_1_startRows.map Grid.ofRows
theorem box27034_1_start_eq : (some (angleStart row27034Pattern row27034Cuts (204157319045446, 204526754952379))) = box27034_1_start := by decide +kernel

def box27034_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_start.bind (run row27034Orientation.signs 6 0x421032102130321021303210))).map Grid.toRows)
def box27034_1_gram0_run0 : Option (Grid 12) := box27034_1_gram0_run0Rows.map Grid.ofRows
theorem box27034_1_gram0_run0_eq : (box27034_1_start.bind (run row27034Orientation.signs 6 0x421032102130321021303210)) = box27034_1_gram0_run0 := by decide +kernel

theorem box27034_1_gram0_run : box27034_1_start.bind (run row27034Orientation.signs 6 0x421032102130321021303210) = box27034_1_gram0_run0 :=
  box27034_1_gram0_run0_eq

def box27034_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram0_run0 0 0 0 11 (13369673883156) false).map Grid.toRows)
def box27034_1_gram0_left : Option (Grid 12) := box27034_1_gram0_leftRows.map Grid.ofRows
theorem box27034_1_gram0_left_eq : splitChild? row27034Orientation.signs box27034_1_gram0_run0 0 0 0 11 (13369673883156) false = box27034_1_gram0_left := by decide +kernel

def box27034_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram0_run0 0 0 0 11 (13369673883156) true).map Grid.toRows)
def box27034_1_gram0_right : Option (Grid 12) := box27034_1_gram0_rightRows.map Grid.ofRows
theorem box27034_1_gram0_right_eq : splitChild? row27034Orientation.signs box27034_1_gram0_run0 0 0 0 11 (13369673883156) true = box27034_1_gram0_right := by decide +kernel

theorem box27034_1_gram1_run : box27034_1_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram0_left

def box27034_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram0_left 0 0 0 11 (-82208866651456) false).map Grid.toRows)
def box27034_1_gram1_left : Option (Grid 12) := box27034_1_gram1_leftRows.map Grid.ofRows
theorem box27034_1_gram1_left_eq : splitChild? row27034Orientation.signs box27034_1_gram0_left 0 0 0 11 (-82208866651456) false = box27034_1_gram1_left := by decide +kernel

def box27034_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram0_left 0 0 0 11 (-82208866651456) true).map Grid.toRows)
def box27034_1_gram1_right : Option (Grid 12) := box27034_1_gram1_rightRows.map Grid.ofRows
theorem box27034_1_gram1_right_eq : splitChild? row27034Orientation.signs box27034_1_gram0_left 0 0 0 11 (-82208866651456) true = box27034_1_gram1_right := by decide +kernel

theorem box27034_1_gram88_run : box27034_1_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram0_right

def box27034_1_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram0_right 0 0 0 11 (108948214417767) false).map Grid.toRows)
def box27034_1_gram88_left : Option (Grid 12) := box27034_1_gram88_leftRows.map Grid.ofRows
theorem box27034_1_gram88_left_eq : splitChild? row27034Orientation.signs box27034_1_gram0_right 0 0 0 11 (108948214417767) false = box27034_1_gram88_left := by decide +kernel

def box27034_1_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram0_right 0 0 0 11 (108948214417767) true).map Grid.toRows)
def box27034_1_gram88_right : Option (Grid 12) := box27034_1_gram88_rightRows.map Grid.ofRows
theorem box27034_1_gram88_right_eq : splitChild? row27034Orientation.signs box27034_1_gram0_right 0 0 0 11 (108948214417767) true = box27034_1_gram88_right := by decide +kernel

theorem box27034_1_gram89_run : box27034_1_gram88_left.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram88_left :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram88_left

def box27034_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram88_left 0 0 0 6 (109603744591009) false).map Grid.toRows)
def box27034_1_gram89_left : Option (Grid 12) := box27034_1_gram89_leftRows.map Grid.ofRows
theorem box27034_1_gram89_left_eq : splitChild? row27034Orientation.signs box27034_1_gram88_left 0 0 0 6 (109603744591009) false = box27034_1_gram89_left := by decide +kernel

def box27034_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram88_left 0 0 0 6 (109603744591009) true).map Grid.toRows)
def box27034_1_gram89_right : Option (Grid 12) := box27034_1_gram89_rightRows.map Grid.ofRows
theorem box27034_1_gram89_right_eq : splitChild? row27034Orientation.signs box27034_1_gram88_left 0 0 0 6 (109603744591009) true = box27034_1_gram89_right := by decide +kernel

def box27034_1_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_1_gram89_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_1_gram181_run0 : Option (Grid 12) := box27034_1_gram181_run0Rows.map Grid.ofRows
theorem box27034_1_gram181_run0_eq : (box27034_1_gram89_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_1_gram181_run0 := by decide +kernel

theorem box27034_1_gram181_run : box27034_1_gram89_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_1_gram181_run0 :=
  box27034_1_gram181_run0_eq

def box27034_1_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram181_run0 0 0 4 6 (-109603744591010) false).map Grid.toRows)
def box27034_1_gram181_left : Option (Grid 12) := box27034_1_gram181_leftRows.map Grid.ofRows
theorem box27034_1_gram181_left_eq : splitChild? row27034Orientation.signs box27034_1_gram181_run0 0 0 4 6 (-109603744591010) false = box27034_1_gram181_left := by decide +kernel

def box27034_1_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram181_run0 0 0 4 6 (-109603744591010) true).map Grid.toRows)
def box27034_1_gram181_right : Option (Grid 12) := box27034_1_gram181_rightRows.map Grid.ofRows
theorem box27034_1_gram181_right_eq : splitChild? row27034Orientation.signs box27034_1_gram181_run0 0 0 4 6 (-109603744591010) true = box27034_1_gram181_right := by decide +kernel

theorem box27034_1_gram298_run : box27034_1_gram88_right.bind (run row27034Orientation.signs 0 0x0) = box27034_1_gram88_right :=
  run_from_zero row27034Orientation.signs 0 box27034_1_gram88_right

def box27034_1_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram88_right 0 0 0 6 (109603744591009) false).map Grid.toRows)
def box27034_1_gram298_left : Option (Grid 12) := box27034_1_gram298_leftRows.map Grid.ofRows
theorem box27034_1_gram298_left_eq : splitChild? row27034Orientation.signs box27034_1_gram88_right 0 0 0 6 (109603744591009) false = box27034_1_gram298_left := by decide +kernel

def box27034_1_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_1_gram88_right 0 0 0 6 (109603744591009) true).map Grid.toRows)
def box27034_1_gram298_right : Option (Grid 12) := box27034_1_gram298_rightRows.map Grid.ofRows
theorem box27034_1_gram298_right_eq : splitChild? row27034Orientation.signs box27034_1_gram88_right 0 0 0 6 (109603744591009) true = box27034_1_gram298_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
