module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box12133_5_start : Option (Grid 12) := box12133_5_startRows.map Grid.ofRows
theorem box12133_5_start_eq : (some (angleStart row12133Pattern row12133Cuts (205635062673177, 206004498580110))) = box12133_5_start := by decide +kernel

def box12133_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_start.bind (run row12133Orientation.signs 13 0x321021303210213032102130321021303210213084b9b083b173))).map Grid.toRows)
def box12133_5_gram0_run0 : Option (Grid 12) := box12133_5_gram0_run0Rows.map Grid.ofRows
theorem box12133_5_gram0_run0_eq : (box12133_5_start.bind (run row12133Orientation.signs 13 0x321021303210213032102130321021303210213084b9b083b173)) = box12133_5_gram0_run0 := by decide +kernel

theorem box12133_5_gram0_run : box12133_5_start.bind (run row12133Orientation.signs 13 0x321021303210213032102130321021303210213084b9b083b173) = box12133_5_gram0_run0 :=
  box12133_5_gram0_run0_eq

def box12133_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram0_run0 0 0 1 10 (112494026408898) false).map Grid.toRows)
def box12133_5_gram0_left : Option (Grid 12) := box12133_5_gram0_leftRows.map Grid.ofRows
theorem box12133_5_gram0_left_eq : splitChild? row12133Orientation.signs box12133_5_gram0_run0 0 0 1 10 (112494026408898) false = box12133_5_gram0_left := by decide +kernel

def box12133_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram0_run0 0 0 1 10 (112494026408898) true).map Grid.toRows)
def box12133_5_gram0_right : Option (Grid 12) := box12133_5_gram0_rightRows.map Grid.ofRows
theorem box12133_5_gram0_right_eq : splitChild? row12133Orientation.signs box12133_5_gram0_run0 0 0 1 10 (112494026408898) true = box12133_5_gram0_right := by decide +kernel

theorem box12133_5_gram1_run : box12133_5_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram0_left

def box12133_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram0_left 0 0 1 8 (114756288986714) false).map Grid.toRows)
def box12133_5_gram1_left : Option (Grid 12) := box12133_5_gram1_leftRows.map Grid.ofRows
theorem box12133_5_gram1_left_eq : splitChild? row12133Orientation.signs box12133_5_gram0_left 0 0 1 8 (114756288986714) false = box12133_5_gram1_left := by decide +kernel

def box12133_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram0_left 0 0 1 8 (114756288986714) true).map Grid.toRows)
def box12133_5_gram1_right : Option (Grid 12) := box12133_5_gram1_rightRows.map Grid.ofRows
theorem box12133_5_gram1_right_eq : splitChild? row12133Orientation.signs box12133_5_gram0_left 0 0 1 8 (114756288986714) true = box12133_5_gram1_right := by decide +kernel

theorem box12133_5_gram2_run : box12133_5_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram1_left

def box12133_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram1_left 0 0 4 8 (96776882242099) false).map Grid.toRows)
def box12133_5_gram2_left : Option (Grid 12) := box12133_5_gram2_leftRows.map Grid.ofRows
theorem box12133_5_gram2_left_eq : splitChild? row12133Orientation.signs box12133_5_gram1_left 0 0 4 8 (96776882242099) false = box12133_5_gram2_left := by decide +kernel

def box12133_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram1_left 0 0 4 8 (96776882242099) true).map Grid.toRows)
def box12133_5_gram2_right : Option (Grid 12) := box12133_5_gram2_rightRows.map Grid.ofRows
theorem box12133_5_gram2_right_eq : splitChild? row12133Orientation.signs box12133_5_gram1_left 0 0 4 8 (96776882242099) true = box12133_5_gram2_right := by decide +kernel

def box12133_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_5_gram3_run0 : Option (Grid 12) := box12133_5_gram3_run0Rows.map Grid.ofRows
theorem box12133_5_gram3_run0_eq : (box12133_5_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_5_gram3_run0 := by decide +kernel

theorem box12133_5_gram3_run : box12133_5_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_5_gram3_run0 :=
  box12133_5_gram3_run0_eq

def box12133_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram3_run0 0 0 1 10 (65738790323292) false).map Grid.toRows)
def box12133_5_gram3_left : Option (Grid 12) := box12133_5_gram3_leftRows.map Grid.ofRows
theorem box12133_5_gram3_left_eq : splitChild? row12133Orientation.signs box12133_5_gram3_run0 0 0 1 10 (65738790323292) false = box12133_5_gram3_left := by decide +kernel

def box12133_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram3_run0 0 0 1 10 (65738790323292) true).map Grid.toRows)
def box12133_5_gram3_right : Option (Grid 12) := box12133_5_gram3_rightRows.map Grid.ofRows
theorem box12133_5_gram3_right_eq : splitChild? row12133Orientation.signs box12133_5_gram3_run0 0 0 1 10 (65738790323292) true = box12133_5_gram3_right := by decide +kernel

theorem box12133_5_gram67_run : box12133_5_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram1_right

def box12133_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram1_right 0 0 4 8 (96776882242099) false).map Grid.toRows)
def box12133_5_gram67_left : Option (Grid 12) := box12133_5_gram67_leftRows.map Grid.ofRows
theorem box12133_5_gram67_left_eq : splitChild? row12133Orientation.signs box12133_5_gram1_right 0 0 4 8 (96776882242099) false = box12133_5_gram67_left := by decide +kernel

def box12133_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram1_right 0 0 4 8 (96776882242099) true).map Grid.toRows)
def box12133_5_gram67_right : Option (Grid 12) := box12133_5_gram67_rightRows.map Grid.ofRows
theorem box12133_5_gram67_right_eq : splitChild? row12133Orientation.signs box12133_5_gram1_right 0 0 4 8 (96776882242099) true = box12133_5_gram67_right := by decide +kernel

theorem box12133_5_gram68_run : box12133_5_gram67_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram67_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram67_left

def box12133_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram67_left 0 0 1 10 (65738790323292) false).map Grid.toRows)
def box12133_5_gram68_left : Option (Grid 12) := box12133_5_gram68_leftRows.map Grid.ofRows
theorem box12133_5_gram68_left_eq : splitChild? row12133Orientation.signs box12133_5_gram67_left 0 0 1 10 (65738790323292) false = box12133_5_gram68_left := by decide +kernel

def box12133_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram67_left 0 0 1 10 (65738790323292) true).map Grid.toRows)
def box12133_5_gram68_right : Option (Grid 12) := box12133_5_gram68_rightRows.map Grid.ofRows
theorem box12133_5_gram68_right_eq : splitChild? row12133Orientation.signs box12133_5_gram67_left 0 0 1 10 (65738790323292) true = box12133_5_gram68_right := by decide +kernel

theorem box12133_5_gram69_run : box12133_5_gram68_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram68_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram68_left

def box12133_5_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram68_left 0 0 1 8 (160380393783412) false).map Grid.toRows)
def box12133_5_gram69_left : Option (Grid 12) := box12133_5_gram69_leftRows.map Grid.ofRows
theorem box12133_5_gram69_left_eq : splitChild? row12133Orientation.signs box12133_5_gram68_left 0 0 1 8 (160380393783412) false = box12133_5_gram69_left := by decide +kernel

def box12133_5_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram68_left 0 0 1 8 (160380393783412) true).map Grid.toRows)
def box12133_5_gram69_right : Option (Grid 12) := box12133_5_gram69_rightRows.map Grid.ofRows
theorem box12133_5_gram69_right_eq : splitChild? row12133Orientation.signs box12133_5_gram68_left 0 0 1 8 (160380393783412) true = box12133_5_gram69_right := by decide +kernel

theorem box12133_5_gram138_run : box12133_5_gram68_right.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram68_right :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram68_right

def box12133_5_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram68_right 0 0 1 8 (160380393783412) false).map Grid.toRows)
def box12133_5_gram138_left : Option (Grid 12) := box12133_5_gram138_leftRows.map Grid.ofRows
theorem box12133_5_gram138_left_eq : splitChild? row12133Orientation.signs box12133_5_gram68_right 0 0 1 8 (160380393783412) false = box12133_5_gram138_left := by decide +kernel

def box12133_5_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram68_right 0 0 1 8 (160380393783412) true).map Grid.toRows)
def box12133_5_gram138_right : Option (Grid 12) := box12133_5_gram138_rightRows.map Grid.ofRows
theorem box12133_5_gram138_right_eq : splitChild? row12133Orientation.signs box12133_5_gram68_right 0 0 1 8 (160380393783412) true = box12133_5_gram138_right := by decide +kernel

def box12133_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_5_gram186_run0 : Option (Grid 12) := box12133_5_gram186_run0Rows.map Grid.ofRows
theorem box12133_5_gram186_run0_eq : (box12133_5_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_5_gram186_run0 := by decide +kernel

theorem box12133_5_gram186_run : box12133_5_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_5_gram186_run0 :=
  box12133_5_gram186_run0_eq

def box12133_5_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram186_run0 0 0 1 8 (114756288986714) false).map Grid.toRows)
def box12133_5_gram186_left : Option (Grid 12) := box12133_5_gram186_leftRows.map Grid.ofRows
theorem box12133_5_gram186_left_eq : splitChild? row12133Orientation.signs box12133_5_gram186_run0 0 0 1 8 (114756288986714) false = box12133_5_gram186_left := by decide +kernel

def box12133_5_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram186_run0 0 0 1 8 (114756288986714) true).map Grid.toRows)
def box12133_5_gram186_right : Option (Grid 12) := box12133_5_gram186_rightRows.map Grid.ofRows
theorem box12133_5_gram186_right_eq : splitChild? row12133Orientation.signs box12133_5_gram186_run0 0 0 1 8 (114756288986714) true = box12133_5_gram186_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
