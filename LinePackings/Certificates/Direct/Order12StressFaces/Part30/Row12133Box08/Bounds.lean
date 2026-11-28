module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box12133_8_start : Option (Grid 12) := box12133_8_startRows.map Grid.ofRows
theorem box12133_8_start_eq : (some (angleStart row12133Pattern row12133Cuts (206743370393976, 207112806300908))) = box12133_8_start := by decide +kernel

def box12133_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_start.bind (run row12133Orientation.signs 14 0x3210213032102130321021303210213032102130321084b9b083b173))).map Grid.toRows)
def box12133_8_gram0_run0 : Option (Grid 12) := box12133_8_gram0_run0Rows.map Grid.ofRows
theorem box12133_8_gram0_run0_eq : (box12133_8_start.bind (run row12133Orientation.signs 14 0x3210213032102130321021303210213032102130321084b9b083b173)) = box12133_8_gram0_run0 := by decide +kernel

theorem box12133_8_gram0_run : box12133_8_start.bind (run row12133Orientation.signs 14 0x3210213032102130321021303210213032102130321084b9b083b173) = box12133_8_gram0_run0 :=
  box12133_8_gram0_run0_eq

def box12133_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram0_run0 0 0 1 10 (114671920349500) false).map Grid.toRows)
def box12133_8_gram0_left : Option (Grid 12) := box12133_8_gram0_leftRows.map Grid.ofRows
theorem box12133_8_gram0_left_eq : splitChild? row12133Orientation.signs box12133_8_gram0_run0 0 0 1 10 (114671920349500) false = box12133_8_gram0_left := by decide +kernel

def box12133_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram0_run0 0 0 1 10 (114671920349500) true).map Grid.toRows)
def box12133_8_gram0_right : Option (Grid 12) := box12133_8_gram0_rightRows.map Grid.ofRows
theorem box12133_8_gram0_right_eq : splitChild? row12133Orientation.signs box12133_8_gram0_run0 0 0 1 10 (114671920349500) true = box12133_8_gram0_right := by decide +kernel

theorem box12133_8_gram1_run : box12133_8_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram0_left

def box12133_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram0_left 0 0 1 8 (116833522949415) false).map Grid.toRows)
def box12133_8_gram1_left : Option (Grid 12) := box12133_8_gram1_leftRows.map Grid.ofRows
theorem box12133_8_gram1_left_eq : splitChild? row12133Orientation.signs box12133_8_gram0_left 0 0 1 8 (116833522949415) false = box12133_8_gram1_left := by decide +kernel

def box12133_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram0_left 0 0 1 8 (116833522949415) true).map Grid.toRows)
def box12133_8_gram1_right : Option (Grid 12) := box12133_8_gram1_rightRows.map Grid.ofRows
theorem box12133_8_gram1_right_eq : splitChild? row12133Orientation.signs box12133_8_gram0_left 0 0 1 8 (116833522949415) true = box12133_8_gram1_right := by decide +kernel

theorem box12133_8_gram2_run : box12133_8_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram1_left

def box12133_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram1_left 0 0 4 8 (99142224510928) false).map Grid.toRows)
def box12133_8_gram2_left : Option (Grid 12) := box12133_8_gram2_leftRows.map Grid.ofRows
theorem box12133_8_gram2_left_eq : splitChild? row12133Orientation.signs box12133_8_gram1_left 0 0 4 8 (99142224510928) false = box12133_8_gram2_left := by decide +kernel

def box12133_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram1_left 0 0 4 8 (99142224510928) true).map Grid.toRows)
def box12133_8_gram2_right : Option (Grid 12) := box12133_8_gram2_rightRows.map Grid.ofRows
theorem box12133_8_gram2_right_eq : splitChild? row12133Orientation.signs box12133_8_gram1_left 0 0 4 8 (99142224510928) true = box12133_8_gram2_right := by decide +kernel

def box12133_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_8_gram3_run0 : Option (Grid 12) := box12133_8_gram3_run0Rows.map Grid.ofRows
theorem box12133_8_gram3_run0_eq : (box12133_8_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_8_gram3_run0 := by decide +kernel

theorem box12133_8_gram3_run : box12133_8_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_8_gram3_run0 :=
  box12133_8_gram3_run0_eq

def box12133_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram3_run0 0 0 1 10 (68451477373796) false).map Grid.toRows)
def box12133_8_gram3_left : Option (Grid 12) := box12133_8_gram3_leftRows.map Grid.ofRows
theorem box12133_8_gram3_left_eq : splitChild? row12133Orientation.signs box12133_8_gram3_run0 0 0 1 10 (68451477373796) false = box12133_8_gram3_left := by decide +kernel

def box12133_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram3_run0 0 0 1 10 (68451477373796) true).map Grid.toRows)
def box12133_8_gram3_right : Option (Grid 12) := box12133_8_gram3_rightRows.map Grid.ofRows
theorem box12133_8_gram3_right_eq : splitChild? row12133Orientation.signs box12133_8_gram3_run0 0 0 1 10 (68451477373796) true = box12133_8_gram3_right := by decide +kernel

theorem box12133_8_gram29_run : box12133_8_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram3_right

def box12133_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram3_right 0 0 1 8 (71693881273668) false).map Grid.toRows)
def box12133_8_gram29_left : Option (Grid 12) := box12133_8_gram29_leftRows.map Grid.ofRows
theorem box12133_8_gram29_left_eq : splitChild? row12133Orientation.signs box12133_8_gram3_right 0 0 1 8 (71693881273668) false = box12133_8_gram29_left := by decide +kernel

def box12133_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram3_right 0 0 1 8 (71693881273668) true).map Grid.toRows)
def box12133_8_gram29_right : Option (Grid 12) := box12133_8_gram29_rightRows.map Grid.ofRows
theorem box12133_8_gram29_right_eq : splitChild? row12133Orientation.signs box12133_8_gram3_right 0 0 1 8 (71693881273668) true = box12133_8_gram29_right := by decide +kernel

theorem box12133_8_gram77_run : box12133_8_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram1_right

def box12133_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram1_right 0 0 4 8 (99142224510928) false).map Grid.toRows)
def box12133_8_gram77_left : Option (Grid 12) := box12133_8_gram77_leftRows.map Grid.ofRows
theorem box12133_8_gram77_left_eq : splitChild? row12133Orientation.signs box12133_8_gram1_right 0 0 4 8 (99142224510928) false = box12133_8_gram77_left := by decide +kernel

def box12133_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram1_right 0 0 4 8 (99142224510928) true).map Grid.toRows)
def box12133_8_gram77_right : Option (Grid 12) := box12133_8_gram77_rightRows.map Grid.ofRows
theorem box12133_8_gram77_right_eq : splitChild? row12133Orientation.signs box12133_8_gram1_right 0 0 4 8 (99142224510928) true = box12133_8_gram77_right := by decide +kernel

theorem box12133_8_gram78_run : box12133_8_gram77_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram77_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram77_left

def box12133_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram77_left 0 0 1 10 (68451477373796) false).map Grid.toRows)
def box12133_8_gram78_left : Option (Grid 12) := box12133_8_gram78_leftRows.map Grid.ofRows
theorem box12133_8_gram78_left_eq : splitChild? row12133Orientation.signs box12133_8_gram77_left 0 0 1 10 (68451477373796) false = box12133_8_gram78_left := by decide +kernel

def box12133_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram77_left 0 0 1 10 (68451477373796) true).map Grid.toRows)
def box12133_8_gram78_right : Option (Grid 12) := box12133_8_gram78_rightRows.map Grid.ofRows
theorem box12133_8_gram78_right_eq : splitChild? row12133Orientation.signs box12133_8_gram77_left 0 0 1 10 (68451477373796) true = box12133_8_gram78_right := by decide +kernel

theorem box12133_8_gram79_run : box12133_8_gram78_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram78_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram78_left

def box12133_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram78_left 0 0 1 8 (161973164625161) false).map Grid.toRows)
def box12133_8_gram79_left : Option (Grid 12) := box12133_8_gram79_leftRows.map Grid.ofRows
theorem box12133_8_gram79_left_eq : splitChild? row12133Orientation.signs box12133_8_gram78_left 0 0 1 8 (161973164625161) false = box12133_8_gram79_left := by decide +kernel

def box12133_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram78_left 0 0 1 8 (161973164625161) true).map Grid.toRows)
def box12133_8_gram79_right : Option (Grid 12) := box12133_8_gram79_rightRows.map Grid.ofRows
theorem box12133_8_gram79_right_eq : splitChild? row12133Orientation.signs box12133_8_gram78_left 0 0 1 8 (161973164625161) true = box12133_8_gram79_right := by decide +kernel

theorem box12133_8_gram80_run : box12133_8_gram79_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram79_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram79_left

def box12133_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram79_left 0 0 4 8 (60686629454510) false).map Grid.toRows)
def box12133_8_gram80_left : Option (Grid 12) := box12133_8_gram80_leftRows.map Grid.ofRows
theorem box12133_8_gram80_left_eq : splitChild? row12133Orientation.signs box12133_8_gram79_left 0 0 4 8 (60686629454510) false = box12133_8_gram80_left := by decide +kernel

def box12133_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram79_left 0 0 4 8 (60686629454510) true).map Grid.toRows)
def box12133_8_gram80_right : Option (Grid 12) := box12133_8_gram80_rightRows.map Grid.ofRows
theorem box12133_8_gram80_right_eq : splitChild? row12133Orientation.signs box12133_8_gram79_left 0 0 4 8 (60686629454510) true = box12133_8_gram80_right := by decide +kernel

theorem box12133_8_gram160_run : box12133_8_gram78_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram78_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram78_right

def box12133_8_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram78_right 0 0 1 8 (161973164625161) false).map Grid.toRows)
def box12133_8_gram160_left : Option (Grid 12) := box12133_8_gram160_leftRows.map Grid.ofRows
theorem box12133_8_gram160_left_eq : splitChild? row12133Orientation.signs box12133_8_gram78_right 0 0 1 8 (161973164625161) false = box12133_8_gram160_left := by decide +kernel

def box12133_8_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram78_right 0 0 1 8 (161973164625161) true).map Grid.toRows)
def box12133_8_gram160_right : Option (Grid 12) := box12133_8_gram160_rightRows.map Grid.ofRows
theorem box12133_8_gram160_right_eq : splitChild? row12133Orientation.signs box12133_8_gram78_right 0 0 1 8 (161973164625161) true = box12133_8_gram160_right := by decide +kernel

def box12133_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_8_gram214_run0 : Option (Grid 12) := box12133_8_gram214_run0Rows.map Grid.ofRows
theorem box12133_8_gram214_run0_eq : (box12133_8_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_8_gram214_run0 := by decide +kernel

theorem box12133_8_gram214_run : box12133_8_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_8_gram214_run0 :=
  box12133_8_gram214_run0_eq

def box12133_8_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram214_run0 0 0 1 8 (116833522949415) false).map Grid.toRows)
def box12133_8_gram214_left : Option (Grid 12) := box12133_8_gram214_leftRows.map Grid.ofRows
theorem box12133_8_gram214_left_eq : splitChild? row12133Orientation.signs box12133_8_gram214_run0 0 0 1 8 (116833522949415) false = box12133_8_gram214_left := by decide +kernel

def box12133_8_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram214_run0 0 0 1 8 (116833522949415) true).map Grid.toRows)
def box12133_8_gram214_right : Option (Grid 12) := box12133_8_gram214_rightRows.map Grid.ofRows
theorem box12133_8_gram214_right_eq : splitChild? row12133Orientation.signs box12133_8_gram214_run0 0 0 1 8 (116833522949415) true = box12133_8_gram214_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
