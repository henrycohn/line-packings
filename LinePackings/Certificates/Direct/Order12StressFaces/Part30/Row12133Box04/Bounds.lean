module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box12133_4_start : Option (Grid 12) := box12133_4_startRows.map Grid.ofRows
theorem box12133_4_start_eq : (some (angleStart row12133Pattern row12133Cuts (205265626766245, 205635062673177))) = box12133_4_start := by decide +kernel

def box12133_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_start.bind (run row12133Orientation.signs 13 0x213032102130321021303210213032102130321084b9b083b173))).map Grid.toRows)
def box12133_4_gram0_run0 : Option (Grid 12) := box12133_4_gram0_run0Rows.map Grid.ofRows
theorem box12133_4_gram0_run0_eq : (box12133_4_start.bind (run row12133Orientation.signs 13 0x213032102130321021303210213032102130321084b9b083b173)) = box12133_4_gram0_run0 := by decide +kernel

theorem box12133_4_gram0_run : box12133_4_start.bind (run row12133Orientation.signs 13 0x213032102130321021303210213032102130321084b9b083b173) = box12133_4_gram0_run0 :=
  box12133_4_gram0_run0_eq

def box12133_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram0_run0 0 0 1 10 (111770001300543) false).map Grid.toRows)
def box12133_4_gram0_left : Option (Grid 12) := box12133_4_gram0_leftRows.map Grid.ofRows
theorem box12133_4_gram0_left_eq : splitChild? row12133Orientation.signs box12133_4_gram0_run0 0 0 1 10 (111770001300543) false = box12133_4_gram0_left := by decide +kernel

def box12133_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram0_run0 0 0 1 10 (111770001300543) true).map Grid.toRows)
def box12133_4_gram0_right : Option (Grid 12) := box12133_4_gram0_rightRows.map Grid.ofRows
theorem box12133_4_gram0_right_eq : splitChild? row12133Orientation.signs box12133_4_gram0_run0 0 0 1 10 (111770001300543) true = box12133_4_gram0_right := by decide +kernel

theorem box12133_4_gram1_run : box12133_4_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram0_left

def box12133_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram0_left 0 0 1 8 (114066519206825) false).map Grid.toRows)
def box12133_4_gram1_left : Option (Grid 12) := box12133_4_gram1_leftRows.map Grid.ofRows
theorem box12133_4_gram1_left_eq : splitChild? row12133Orientation.signs box12133_4_gram0_left 0 0 1 8 (114066519206825) false = box12133_4_gram1_left := by decide +kernel

def box12133_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram0_left 0 0 1 8 (114066519206825) true).map Grid.toRows)
def box12133_4_gram1_right : Option (Grid 12) := box12133_4_gram1_rightRows.map Grid.ofRows
theorem box12133_4_gram1_right_eq : splitChild? row12133Orientation.signs box12133_4_gram0_left 0 0 1 8 (114066519206825) true = box12133_4_gram1_right := by decide +kernel

theorem box12133_4_gram2_run : box12133_4_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram1_left

def box12133_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram1_left 0 0 4 8 (95990748326034) false).map Grid.toRows)
def box12133_4_gram2_left : Option (Grid 12) := box12133_4_gram2_leftRows.map Grid.ofRows
theorem box12133_4_gram2_left_eq : splitChild? row12133Orientation.signs box12133_4_gram1_left 0 0 4 8 (95990748326034) false = box12133_4_gram2_left := by decide +kernel

def box12133_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram1_left 0 0 4 8 (95990748326034) true).map Grid.toRows)
def box12133_4_gram2_right : Option (Grid 12) := box12133_4_gram2_rightRows.map Grid.ofRows
theorem box12133_4_gram2_right_eq : splitChild? row12133Orientation.signs box12133_4_gram1_left 0 0 4 8 (95990748326034) true = box12133_4_gram2_right := by decide +kernel

def box12133_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_4_gram3_run0 : Option (Grid 12) := box12133_4_gram3_run0Rows.map Grid.ofRows
theorem box12133_4_gram3_run0_eq : (box12133_4_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_4_gram3_run0 := by decide +kernel

theorem box12133_4_gram3_run : box12133_4_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_4_gram3_run0 :=
  box12133_4_gram3_run0_eq

def box12133_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram3_run0 0 0 1 10 (64837470614226) false).map Grid.toRows)
def box12133_4_gram3_left : Option (Grid 12) := box12133_4_gram3_leftRows.map Grid.ofRows
theorem box12133_4_gram3_left_eq : splitChild? row12133Orientation.signs box12133_4_gram3_run0 0 0 1 10 (64837470614226) false = box12133_4_gram3_left := by decide +kernel

def box12133_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram3_run0 0 0 1 10 (64837470614226) true).map Grid.toRows)
def box12133_4_gram3_right : Option (Grid 12) := box12133_4_gram3_rightRows.map Grid.ofRows
theorem box12133_4_gram3_right_eq : splitChild? row12133Orientation.signs box12133_4_gram3_run0 0 0 1 10 (64837470614226) true = box12133_4_gram3_right := by decide +kernel

theorem box12133_4_gram63_run : box12133_4_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram1_right

def box12133_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram1_right 0 0 4 8 (95990748326034) false).map Grid.toRows)
def box12133_4_gram63_left : Option (Grid 12) := box12133_4_gram63_leftRows.map Grid.ofRows
theorem box12133_4_gram63_left_eq : splitChild? row12133Orientation.signs box12133_4_gram1_right 0 0 4 8 (95990748326034) false = box12133_4_gram63_left := by decide +kernel

def box12133_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram1_right 0 0 4 8 (95990748326034) true).map Grid.toRows)
def box12133_4_gram63_right : Option (Grid 12) := box12133_4_gram63_rightRows.map Grid.ofRows
theorem box12133_4_gram63_right_eq : splitChild? row12133Orientation.signs box12133_4_gram1_right 0 0 4 8 (95990748326034) true = box12133_4_gram63_right := by decide +kernel

theorem box12133_4_gram64_run : box12133_4_gram63_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram63_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram63_left

def box12133_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram63_left 0 0 1 10 (64837470614226) false).map Grid.toRows)
def box12133_4_gram64_left : Option (Grid 12) := box12133_4_gram64_leftRows.map Grid.ofRows
theorem box12133_4_gram64_left_eq : splitChild? row12133Orientation.signs box12133_4_gram63_left 0 0 1 10 (64837470614226) false = box12133_4_gram64_left := by decide +kernel

def box12133_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram63_left 0 0 1 10 (64837470614226) true).map Grid.toRows)
def box12133_4_gram64_right : Option (Grid 12) := box12133_4_gram64_rightRows.map Grid.ofRows
theorem box12133_4_gram64_right_eq : splitChild? row12133Orientation.signs box12133_4_gram63_left 0 0 1 10 (64837470614226) true = box12133_4_gram64_right := by decide +kernel

theorem box12133_4_gram65_run : box12133_4_gram64_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram64_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram64_left

def box12133_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram64_left 0 0 1 8 (159850790940001) false).map Grid.toRows)
def box12133_4_gram65_left : Option (Grid 12) := box12133_4_gram65_leftRows.map Grid.ofRows
theorem box12133_4_gram65_left_eq : splitChild? row12133Orientation.signs box12133_4_gram64_left 0 0 1 8 (159850790940001) false = box12133_4_gram65_left := by decide +kernel

def box12133_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram64_left 0 0 1 8 (159850790940001) true).map Grid.toRows)
def box12133_4_gram65_right : Option (Grid 12) := box12133_4_gram65_rightRows.map Grid.ofRows
theorem box12133_4_gram65_right_eq : splitChild? row12133Orientation.signs box12133_4_gram64_left 0 0 1 8 (159850790940001) true = box12133_4_gram65_right := by decide +kernel

def box12133_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_4_gram174_run0 : Option (Grid 12) := box12133_4_gram174_run0Rows.map Grid.ofRows
theorem box12133_4_gram174_run0_eq : (box12133_4_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_4_gram174_run0 := by decide +kernel

theorem box12133_4_gram174_run : box12133_4_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_4_gram174_run0 :=
  box12133_4_gram174_run0_eq

def box12133_4_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram174_run0 0 0 1 8 (114066519206825) false).map Grid.toRows)
def box12133_4_gram174_left : Option (Grid 12) := box12133_4_gram174_leftRows.map Grid.ofRows
theorem box12133_4_gram174_left_eq : splitChild? row12133Orientation.signs box12133_4_gram174_run0 0 0 1 8 (114066519206825) false = box12133_4_gram174_left := by decide +kernel

def box12133_4_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram174_run0 0 0 1 8 (114066519206825) true).map Grid.toRows)
def box12133_4_gram174_right : Option (Grid 12) := box12133_4_gram174_rightRows.map Grid.ofRows
theorem box12133_4_gram174_right_eq : splitChild? row12133Orientation.signs box12133_4_gram174_run0 0 0 1 8 (114066519206825) true = box12133_4_gram174_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
