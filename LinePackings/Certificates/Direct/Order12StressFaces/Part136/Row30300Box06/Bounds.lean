module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box30300_6_start : Option (Grid 12) := box30300_6_startRows.map Grid.ofRows
theorem box30300_6_start_eq : (some (angleStart row30300Pattern row30300Cuts (206004498580110, 206373934487043))) = box30300_6_start := by decide +kernel

def box30300_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_start.bind (run row30300Orientation.signs 4 0x3260603296b8b498))).map Grid.toRows)
def box30300_6_gram0_run0 : Option (Grid 12) := box30300_6_gram0_run0Rows.map Grid.ofRows
theorem box30300_6_gram0_run0_eq : (box30300_6_start.bind (run row30300Orientation.signs 4 0x3260603296b8b498)) = box30300_6_gram0_run0 := by decide +kernel

theorem box30300_6_gram0_run : box30300_6_start.bind (run row30300Orientation.signs 4 0x3260603296b8b498) = box30300_6_gram0_run0 :=
  box30300_6_gram0_run0_eq

def box30300_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram0_run0 0 0 4 5 (113219021286510) false).map Grid.toRows)
def box30300_6_gram0_left : Option (Grid 12) := box30300_6_gram0_leftRows.map Grid.ofRows
theorem box30300_6_gram0_left_eq : splitChild? row30300Orientation.signs box30300_6_gram0_run0 0 0 4 5 (113219021286510) false = box30300_6_gram0_left := by decide +kernel

def box30300_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram0_run0 0 0 4 5 (113219021286510) true).map Grid.toRows)
def box30300_6_gram0_right : Option (Grid 12) := box30300_6_gram0_rightRows.map Grid.ofRows
theorem box30300_6_gram0_right_eq : splitChild? row30300Orientation.signs box30300_6_gram0_run0 0 0 4 5 (113219021286510) true = box30300_6_gram0_right := by decide +kernel

theorem box30300_6_gram1_run : box30300_6_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram0_left

def box30300_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram0_left 0 0 5 6 (105794334605112) false).map Grid.toRows)
def box30300_6_gram1_left : Option (Grid 12) := box30300_6_gram1_leftRows.map Grid.ofRows
theorem box30300_6_gram1_left_eq : splitChild? row30300Orientation.signs box30300_6_gram0_left 0 0 5 6 (105794334605112) false = box30300_6_gram1_left := by decide +kernel

def box30300_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram0_left 0 0 5 6 (105794334605112) true).map Grid.toRows)
def box30300_6_gram1_right : Option (Grid 12) := box30300_6_gram1_rightRows.map Grid.ofRows
theorem box30300_6_gram1_right_eq : splitChild? row30300Orientation.signs box30300_6_gram0_left 0 0 5 6 (105794334605112) true = box30300_6_gram1_right := by decide +kernel

theorem box30300_6_gram2_run : box30300_6_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram1_left

def box30300_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram1_left 0 0 4 5 (66641564686244) false).map Grid.toRows)
def box30300_6_gram2_left : Option (Grid 12) := box30300_6_gram2_leftRows.map Grid.ofRows
theorem box30300_6_gram2_left_eq : splitChild? row30300Orientation.signs box30300_6_gram1_left 0 0 4 5 (66641564686244) false = box30300_6_gram2_left := by decide +kernel

def box30300_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram1_left 0 0 4 5 (66641564686244) true).map Grid.toRows)
def box30300_6_gram2_right : Option (Grid 12) := box30300_6_gram2_rightRows.map Grid.ofRows
theorem box30300_6_gram2_right_eq : splitChild? row30300Orientation.signs box30300_6_gram1_left 0 0 4 5 (66641564686244) true = box30300_6_gram2_right := by decide +kernel

theorem box30300_6_gram6_run : box30300_6_gram2_right.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram2_right :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram2_right

def box30300_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram2_right 0 0 5 6 (62929221345545) false).map Grid.toRows)
def box30300_6_gram6_left : Option (Grid 12) := box30300_6_gram6_leftRows.map Grid.ofRows
theorem box30300_6_gram6_left_eq : splitChild? row30300Orientation.signs box30300_6_gram2_right 0 0 5 6 (62929221345545) false = box30300_6_gram6_left := by decide +kernel

def box30300_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram2_right 0 0 5 6 (62929221345545) true).map Grid.toRows)
def box30300_6_gram6_right : Option (Grid 12) := box30300_6_gram6_rightRows.map Grid.ofRows
theorem box30300_6_gram6_right_eq : splitChild? row30300Orientation.signs box30300_6_gram2_right 0 0 5 6 (62929221345545) true = box30300_6_gram6_right := by decide +kernel

theorem box30300_6_gram22_run : box30300_6_gram6_right.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram6_right :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram6_right

def box30300_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram6_right 0 0 4 5 (89930292986377) false).map Grid.toRows)
def box30300_6_gram22_left : Option (Grid 12) := box30300_6_gram22_leftRows.map Grid.ofRows
theorem box30300_6_gram22_left_eq : splitChild? row30300Orientation.signs box30300_6_gram6_right 0 0 4 5 (89930292986377) false = box30300_6_gram22_left := by decide +kernel

def box30300_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram6_right 0 0 4 5 (89930292986377) true).map Grid.toRows)
def box30300_6_gram22_right : Option (Grid 12) := box30300_6_gram22_rightRows.map Grid.ofRows
theorem box30300_6_gram22_right_eq : splitChild? row30300Orientation.signs box30300_6_gram6_right 0 0 4 5 (89930292986377) true = box30300_6_gram22_right := by decide +kernel

def box30300_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram0_right.bind (run row30300Orientation.signs 3 0x5320a2545041))).map Grid.toRows)
def box30300_6_gram90_run0 : Option (Grid 12) := box30300_6_gram90_run0Rows.map Grid.ofRows
theorem box30300_6_gram90_run0_eq : (box30300_6_gram0_right.bind (run row30300Orientation.signs 3 0x5320a2545041)) = box30300_6_gram90_run0 := by decide +kernel

theorem box30300_6_gram90_run : box30300_6_gram0_right.bind (run row30300Orientation.signs 3 0x5320a2545041) = box30300_6_gram90_run0 :=
  box30300_6_gram90_run0_eq

def box30300_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram90_run0 0 0 5 6 (77997531248709) false).map Grid.toRows)
def box30300_6_gram90_left : Option (Grid 12) := box30300_6_gram90_leftRows.map Grid.ofRows
theorem box30300_6_gram90_left_eq : splitChild? row30300Orientation.signs box30300_6_gram90_run0 0 0 5 6 (77997531248709) false = box30300_6_gram90_left := by decide +kernel

def box30300_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram90_run0 0 0 5 6 (77997531248709) true).map Grid.toRows)
def box30300_6_gram90_right : Option (Grid 12) := box30300_6_gram90_rightRows.map Grid.ofRows
theorem box30300_6_gram90_right_eq : splitChild? row30300Orientation.signs box30300_6_gram90_run0 0 0 5 6 (77997531248709) true = box30300_6_gram90_right := by decide +kernel

def box30300_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_6_gram90_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
def box30300_6_gram91_run0 : Option (Grid 12) := box30300_6_gram91_run0Rows.map Grid.ofRows
theorem box30300_6_gram91_run0_eq : (box30300_6_gram90_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_6_gram91_run0 := by decide +kernel

theorem box30300_6_gram91_run : box30300_6_gram90_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_6_gram91_run0 :=
  box30300_6_gram91_run0_eq

def box30300_6_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram91_run0 0 0 4 5 (144439986085920) false).map Grid.toRows)
def box30300_6_gram91_left : Option (Grid 12) := box30300_6_gram91_leftRows.map Grid.ofRows
theorem box30300_6_gram91_left_eq : splitChild? row30300Orientation.signs box30300_6_gram91_run0 0 0 4 5 (144439986085920) false = box30300_6_gram91_left := by decide +kernel

def box30300_6_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram91_run0 0 0 4 5 (144439986085920) true).map Grid.toRows)
def box30300_6_gram91_right : Option (Grid 12) := box30300_6_gram91_rightRows.map Grid.ofRows
theorem box30300_6_gram91_right_eq : splitChild? row30300Orientation.signs box30300_6_gram91_run0 0 0 4 5 (144439986085920) true = box30300_6_gram91_right := by decide +kernel

theorem box30300_6_gram92_run : box30300_6_gram91_left.bind (run row30300Orientation.signs 0 0x0) = box30300_6_gram91_left :=
  run_from_zero row30300Orientation.signs 0 box30300_6_gram91_left

def box30300_6_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram91_left 0 0 5 6 (49030819667343) false).map Grid.toRows)
def box30300_6_gram92_left : Option (Grid 12) := box30300_6_gram92_leftRows.map Grid.ofRows
theorem box30300_6_gram92_left_eq : splitChild? row30300Orientation.signs box30300_6_gram91_left 0 0 5 6 (49030819667343) false = box30300_6_gram92_left := by decide +kernel

def box30300_6_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_6_gram91_left 0 0 5 6 (49030819667343) true).map Grid.toRows)
def box30300_6_gram92_right : Option (Grid 12) := box30300_6_gram92_rightRows.map Grid.ofRows
theorem box30300_6_gram92_right_eq : splitChild? row30300Orientation.signs box30300_6_gram91_left 0 0 5 6 (49030819667343) true = box30300_6_gram92_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
