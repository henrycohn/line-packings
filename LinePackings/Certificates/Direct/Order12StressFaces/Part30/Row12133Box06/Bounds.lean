module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box12133_6_start : Option (Grid 12) := box12133_6_startRows.map Grid.ofRows
theorem box12133_6_start_eq : (some (angleStart row12133Pattern row12133Cuts (206004498580110, 206373934487043))) = box12133_6_start := by decide +kernel

def box12133_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_start.bind (run row12133Orientation.signs 14 0x2130612032102130321021303210213032102130321084b9b083b173))).map Grid.toRows)
def box12133_6_gram0_run0 : Option (Grid 12) := box12133_6_gram0_run0Rows.map Grid.ofRows
theorem box12133_6_gram0_run0_eq : (box12133_6_start.bind (run row12133Orientation.signs 14 0x2130612032102130321021303210213032102130321084b9b083b173)) = box12133_6_gram0_run0 := by decide +kernel

theorem box12133_6_gram0_run : box12133_6_start.bind (run row12133Orientation.signs 14 0x2130612032102130321021303210213032102130321084b9b083b173) = box12133_6_gram0_run0 :=
  box12133_6_gram0_run0_eq

def box12133_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram0_run0 0 0 1 10 (113219021286510) false).map Grid.toRows)
def box12133_6_gram0_left : Option (Grid 12) := box12133_6_gram0_leftRows.map Grid.ofRows
theorem box12133_6_gram0_left_eq : splitChild? row12133Orientation.signs box12133_6_gram0_run0 0 0 1 10 (113219021286510) false = box12133_6_gram0_left := by decide +kernel

def box12133_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram0_run0 0 0 1 10 (113219021286510) true).map Grid.toRows)
def box12133_6_gram0_right : Option (Grid 12) := box12133_6_gram0_rightRows.map Grid.ofRows
theorem box12133_6_gram0_right_eq : splitChild? row12133Orientation.signs box12133_6_gram0_run0 0 0 1 10 (113219021286510) true = box12133_6_gram0_right := by decide +kernel

theorem box12133_6_gram1_run : box12133_6_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram0_left

def box12133_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram0_left 0 0 1 8 (115447380884958) false).map Grid.toRows)
def box12133_6_gram1_left : Option (Grid 12) := box12133_6_gram1_leftRows.map Grid.ofRows
theorem box12133_6_gram1_left_eq : splitChild? row12133Orientation.signs box12133_6_gram0_left 0 0 1 8 (115447380884958) false = box12133_6_gram1_left := by decide +kernel

def box12133_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram0_left 0 0 1 8 (115447380884958) true).map Grid.toRows)
def box12133_6_gram1_right : Option (Grid 12) := box12133_6_gram1_rightRows.map Grid.ofRows
theorem box12133_6_gram1_right_eq : splitChild? row12133Orientation.signs box12133_6_gram0_left 0 0 1 8 (115447380884958) true = box12133_6_gram1_right := by decide +kernel

theorem box12133_6_gram2_run : box12133_6_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram1_left

def box12133_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram1_left 0 0 4 8 (97564173193809) false).map Grid.toRows)
def box12133_6_gram2_left : Option (Grid 12) := box12133_6_gram2_leftRows.map Grid.ofRows
theorem box12133_6_gram2_left_eq : splitChild? row12133Orientation.signs box12133_6_gram1_left 0 0 4 8 (97564173193809) false = box12133_6_gram2_left := by decide +kernel

def box12133_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram1_left 0 0 4 8 (97564173193809) true).map Grid.toRows)
def box12133_6_gram2_right : Option (Grid 12) := box12133_6_gram2_rightRows.map Grid.ofRows
theorem box12133_6_gram2_right_eq : splitChild? row12133Orientation.signs box12133_6_gram1_left 0 0 4 8 (97564173193809) true = box12133_6_gram2_right := by decide +kernel

def box12133_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_6_gram3_run0 : Option (Grid 12) := box12133_6_gram3_run0Rows.map Grid.ofRows
theorem box12133_6_gram3_run0_eq : (box12133_6_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_6_gram3_run0 := by decide +kernel

theorem box12133_6_gram3_run : box12133_6_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_6_gram3_run0 :=
  box12133_6_gram3_run0_eq

def box12133_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram3_run0 0 0 1 10 (66641564686244) false).map Grid.toRows)
def box12133_6_gram3_left : Option (Grid 12) := box12133_6_gram3_leftRows.map Grid.ofRows
theorem box12133_6_gram3_left_eq : splitChild? row12133Orientation.signs box12133_6_gram3_run0 0 0 1 10 (66641564686244) false = box12133_6_gram3_left := by decide +kernel

def box12133_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram3_run0 0 0 1 10 (66641564686244) true).map Grid.toRows)
def box12133_6_gram3_right : Option (Grid 12) := box12133_6_gram3_rightRows.map Grid.ofRows
theorem box12133_6_gram3_right_eq : splitChild? row12133Orientation.signs box12133_6_gram3_run0 0 0 1 10 (66641564686244) true = box12133_6_gram3_right := by decide +kernel

theorem box12133_6_gram69_run : box12133_6_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram1_right

def box12133_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram1_right 0 0 4 8 (97564173193809) false).map Grid.toRows)
def box12133_6_gram69_left : Option (Grid 12) := box12133_6_gram69_leftRows.map Grid.ofRows
theorem box12133_6_gram69_left_eq : splitChild? row12133Orientation.signs box12133_6_gram1_right 0 0 4 8 (97564173193809) false = box12133_6_gram69_left := by decide +kernel

def box12133_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram1_right 0 0 4 8 (97564173193809) true).map Grid.toRows)
def box12133_6_gram69_right : Option (Grid 12) := box12133_6_gram69_rightRows.map Grid.ofRows
theorem box12133_6_gram69_right_eq : splitChild? row12133Orientation.signs box12133_6_gram1_right 0 0 4 8 (97564173193809) true = box12133_6_gram69_right := by decide +kernel

theorem box12133_6_gram70_run : box12133_6_gram69_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram69_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram69_left

def box12133_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram69_left 0 0 1 10 (66641564686244) false).map Grid.toRows)
def box12133_6_gram70_left : Option (Grid 12) := box12133_6_gram70_leftRows.map Grid.ofRows
theorem box12133_6_gram70_left_eq : splitChild? row12133Orientation.signs box12133_6_gram69_left 0 0 1 10 (66641564686244) false = box12133_6_gram70_left := by decide +kernel

def box12133_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram69_left 0 0 1 10 (66641564686244) true).map Grid.toRows)
def box12133_6_gram70_right : Option (Grid 12) := box12133_6_gram70_rightRows.map Grid.ofRows
theorem box12133_6_gram70_right_eq : splitChild? row12133Orientation.signs box12133_6_gram69_left 0 0 1 10 (66641564686244) true = box12133_6_gram70_right := by decide +kernel

theorem box12133_6_gram71_run : box12133_6_gram70_left.bind (run row12133Orientation.signs 0 0x0) = box12133_6_gram70_left :=
  run_from_zero row12133Orientation.signs 0 box12133_6_gram70_left

def box12133_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram70_left 0 0 1 8 (160910657686000) false).map Grid.toRows)
def box12133_6_gram71_left : Option (Grid 12) := box12133_6_gram71_leftRows.map Grid.ofRows
theorem box12133_6_gram71_left_eq : splitChild? row12133Orientation.signs box12133_6_gram70_left 0 0 1 8 (160910657686000) false = box12133_6_gram71_left := by decide +kernel

def box12133_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram70_left 0 0 1 8 (160910657686000) true).map Grid.toRows)
def box12133_6_gram71_right : Option (Grid 12) := box12133_6_gram71_rightRows.map Grid.ofRows
theorem box12133_6_gram71_right_eq : splitChild? row12133Orientation.signs box12133_6_gram70_left 0 0 1 8 (160910657686000) true = box12133_6_gram71_right := by decide +kernel

def box12133_6_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_6_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_6_gram194_run0 : Option (Grid 12) := box12133_6_gram194_run0Rows.map Grid.ofRows
theorem box12133_6_gram194_run0_eq : (box12133_6_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_6_gram194_run0 := by decide +kernel

theorem box12133_6_gram194_run : box12133_6_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_6_gram194_run0 :=
  box12133_6_gram194_run0_eq

def box12133_6_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram194_run0 0 0 1 8 (115447380884958) false).map Grid.toRows)
def box12133_6_gram194_left : Option (Grid 12) := box12133_6_gram194_leftRows.map Grid.ofRows
theorem box12133_6_gram194_left_eq : splitChild? row12133Orientation.signs box12133_6_gram194_run0 0 0 1 8 (115447380884958) false = box12133_6_gram194_left := by decide +kernel

def box12133_6_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_6_gram194_run0 0 0 1 8 (115447380884958) true).map Grid.toRows)
def box12133_6_gram194_right : Option (Grid 12) := box12133_6_gram194_rightRows.map Grid.ofRows
theorem box12133_6_gram194_right_eq : splitChild? row12133Orientation.signs box12133_6_gram194_run0 0 0 1 8 (115447380884958) true = box12133_6_gram194_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
