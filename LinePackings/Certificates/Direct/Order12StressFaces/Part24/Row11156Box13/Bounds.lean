module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11156_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box11156_13_start : Option (Grid 12) := box11156_13_startRows.map Grid.ofRows
theorem box11156_13_start_eq : (some (angleStart row11156Pattern row11156Cuts (208590549928640, 208959985835573))) = box11156_13_start := by decide +kernel

def box11156_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_start.bind (run row11156Orientation.signs 3 0xa142a0427261))).map Grid.toRows)
def box11156_13_gram0_run0 : Option (Grid 12) := box11156_13_gram0_run0Rows.map Grid.ofRows
theorem box11156_13_gram0_run0_eq : (box11156_13_start.bind (run row11156Orientation.signs 3 0xa142a0427261)) = box11156_13_gram0_run0 := by decide +kernel

theorem box11156_13_gram0_run : box11156_13_start.bind (run row11156Orientation.signs 3 0xa142a0427261) = box11156_13_gram0_run0 :=
  box11156_13_gram0_run0_eq

def box11156_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram0_run0 0 0 3 6 (112439500217778) false).map Grid.toRows)
def box11156_13_gram0_left : Option (Grid 12) := box11156_13_gram0_leftRows.map Grid.ofRows
theorem box11156_13_gram0_left_eq : splitChild? row11156Orientation.signs box11156_13_gram0_run0 0 0 3 6 (112439500217778) false = box11156_13_gram0_left := by decide +kernel

def box11156_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram0_run0 0 0 3 6 (112439500217778) true).map Grid.toRows)
def box11156_13_gram0_right : Option (Grid 12) := box11156_13_gram0_rightRows.map Grid.ofRows
theorem box11156_13_gram0_right_eq : splitChild? row11156Orientation.signs box11156_13_gram0_run0 0 0 3 6 (112439500217778) true = box11156_13_gram0_right := by decide +kernel

theorem box11156_13_gram1_run : box11156_13_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_13_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_13_gram0_left

def box11156_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram0_left 0 0 3 4 (105097415515507) false).map Grid.toRows)
def box11156_13_gram1_left : Option (Grid 12) := box11156_13_gram1_leftRows.map Grid.ofRows
theorem box11156_13_gram1_left_eq : splitChild? row11156Orientation.signs box11156_13_gram0_left 0 0 3 4 (105097415515507) false = box11156_13_gram1_left := by decide +kernel

def box11156_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram0_left 0 0 3 4 (105097415515507) true).map Grid.toRows)
def box11156_13_gram1_right : Option (Grid 12) := box11156_13_gram1_rightRows.map Grid.ofRows
theorem box11156_13_gram1_right_eq : splitChild? row11156Orientation.signs box11156_13_gram0_left 0 0 3 4 (105097415515507) true = box11156_13_gram1_right := by decide +kernel

def box11156_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_13_gram1_left.bind (run row11156Orientation.signs 1 0x3210))).map Grid.toRows)
def box11156_13_gram2_run0 : Option (Grid 12) := box11156_13_gram2_run0Rows.map Grid.ofRows
theorem box11156_13_gram2_run0_eq : (box11156_13_gram1_left.bind (run row11156Orientation.signs 1 0x3210)) = box11156_13_gram2_run0 := by decide +kernel

theorem box11156_13_gram2_run : box11156_13_gram1_left.bind (run row11156Orientation.signs 1 0x3210) = box11156_13_gram2_run0 :=
  box11156_13_gram2_run0_eq

def box11156_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram2_run0 0 0 3 6 (70060896160053) false).map Grid.toRows)
def box11156_13_gram2_left : Option (Grid 12) := box11156_13_gram2_leftRows.map Grid.ofRows
theorem box11156_13_gram2_left_eq : splitChild? row11156Orientation.signs box11156_13_gram2_run0 0 0 3 6 (70060896160053) false = box11156_13_gram2_left := by decide +kernel

def box11156_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram2_run0 0 0 3 6 (70060896160053) true).map Grid.toRows)
def box11156_13_gram2_right : Option (Grid 12) := box11156_13_gram2_rightRows.map Grid.ofRows
theorem box11156_13_gram2_right_eq : splitChild? row11156Orientation.signs box11156_13_gram2_run0 0 0 3 6 (70060896160053) true = box11156_13_gram2_right := by decide +kernel

theorem box11156_13_gram22_run : box11156_13_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_13_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_13_gram2_right

def box11156_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram2_right 0 0 3 4 (66389853808917) false).map Grid.toRows)
def box11156_13_gram22_left : Option (Grid 12) := box11156_13_gram22_leftRows.map Grid.ofRows
theorem box11156_13_gram22_left_eq : splitChild? row11156Orientation.signs box11156_13_gram2_right 0 0 3 4 (66389853808917) false = box11156_13_gram22_left := by decide +kernel

def box11156_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram2_right 0 0 3 4 (66389853808917) true).map Grid.toRows)
def box11156_13_gram22_right : Option (Grid 12) := box11156_13_gram22_rightRows.map Grid.ofRows
theorem box11156_13_gram22_right_eq : splitChild? row11156Orientation.signs box11156_13_gram2_right 0 0 3 4 (66389853808917) true = box11156_13_gram22_right := by decide +kernel

theorem box11156_13_gram23_run : box11156_13_gram22_left.bind (run row11156Orientation.signs 0 0x0) = box11156_13_gram22_left :=
  run_from_zero row11156Orientation.signs 0 box11156_13_gram22_left

def box11156_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram22_left 0 0 3 6 (91250198188915) false).map Grid.toRows)
def box11156_13_gram23_left : Option (Grid 12) := box11156_13_gram23_leftRows.map Grid.ofRows
theorem box11156_13_gram23_left_eq : splitChild? row11156Orientation.signs box11156_13_gram22_left 0 0 3 6 (91250198188915) false = box11156_13_gram23_left := by decide +kernel

def box11156_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_13_gram22_left 0 0 3 6 (91250198188915) true).map Grid.toRows)
def box11156_13_gram23_right : Option (Grid 12) := box11156_13_gram23_rightRows.map Grid.ofRows
theorem box11156_13_gram23_right_eq : splitChild? row11156Orientation.signs box11156_13_gram22_left 0 0 3 6 (91250198188915) true = box11156_13_gram23_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
