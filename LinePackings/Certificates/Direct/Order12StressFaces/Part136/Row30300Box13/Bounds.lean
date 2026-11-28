module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30300_13_start : Option (Grid 12) := box30300_13_startRows.map Grid.ofRows
theorem box30300_13_start_eq : (some (angleStart row30300Pattern row30300Cuts (208590549928640, 208959985835573))) = box30300_13_start := by decide +kernel

def box30300_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_start.bind (run row30300Orientation.signs 5 0x53206032326096b87263))).map Grid.toRows)
def box30300_13_gram0_run0 : Option (Grid 12) := box30300_13_gram0_run0Rows.map Grid.ofRows
theorem box30300_13_gram0_run0_eq : (box30300_13_start.bind (run row30300Orientation.signs 5 0x53206032326096b87263)) = box30300_13_gram0_run0 := by decide +kernel

theorem box30300_13_gram0_run : box30300_13_start.bind (run row30300Orientation.signs 5 0x53206032326096b87263) = box30300_13_gram0_run0 :=
  box30300_13_gram0_run0_eq

def box30300_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram0_run0 0 0 4 5 (113013778577616) false).map Grid.toRows)
def box30300_13_gram0_left : Option (Grid 12) := box30300_13_gram0_leftRows.map Grid.ofRows
theorem box30300_13_gram0_left_eq : splitChild? row30300Orientation.signs box30300_13_gram0_run0 0 0 4 5 (113013778577616) false = box30300_13_gram0_left := by decide +kernel

def box30300_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram0_run0 0 0 4 5 (113013778577616) true).map Grid.toRows)
def box30300_13_gram0_right : Option (Grid 12) := box30300_13_gram0_rightRows.map Grid.ofRows
theorem box30300_13_gram0_right_eq : splitChild? row30300Orientation.signs box30300_13_gram0_run0 0 0 4 5 (113013778577616) true = box30300_13_gram0_right := by decide +kernel

theorem box30300_13_gram1_run : box30300_13_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_13_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_13_gram0_left

def box30300_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram0_left 0 0 5 6 (106894709063143) false).map Grid.toRows)
def box30300_13_gram1_left : Option (Grid 12) := box30300_13_gram1_leftRows.map Grid.ofRows
theorem box30300_13_gram1_left_eq : splitChild? row30300Orientation.signs box30300_13_gram0_left 0 0 5 6 (106894709063143) false = box30300_13_gram1_left := by decide +kernel

def box30300_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram0_left 0 0 5 6 (106894709063143) true).map Grid.toRows)
def box30300_13_gram1_right : Option (Grid 12) := box30300_13_gram1_rightRows.map Grid.ofRows
theorem box30300_13_gram1_right_eq : splitChild? row30300Orientation.signs box30300_13_gram0_left 0 0 5 6 (106894709063143) true = box30300_13_gram1_right := by decide +kernel

theorem box30300_13_gram2_run : box30300_13_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_13_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_13_gram1_left

def box30300_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram1_left 0 0 4 5 (70348035339972) false).map Grid.toRows)
def box30300_13_gram2_left : Option (Grid 12) := box30300_13_gram2_leftRows.map Grid.ofRows
theorem box30300_13_gram2_left_eq : splitChild? row30300Orientation.signs box30300_13_gram1_left 0 0 4 5 (70348035339972) false = box30300_13_gram2_left := by decide +kernel

def box30300_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram1_left 0 0 4 5 (70348035339972) true).map Grid.toRows)
def box30300_13_gram2_right : Option (Grid 12) := box30300_13_gram2_rightRows.map Grid.ofRows
theorem box30300_13_gram2_right_eq : splitChild? row30300Orientation.signs box30300_13_gram1_left 0 0 4 5 (70348035339972) true = box30300_13_gram2_right := by decide +kernel

def box30300_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154))).map Grid.toRows)
def box30300_13_gram4_run0 : Option (Grid 12) := box30300_13_gram4_run0Rows.map Grid.ofRows
theorem box30300_13_gram4_run0_eq : (box30300_13_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154)) = box30300_13_gram4_run0 := by decide +kernel

theorem box30300_13_gram4_run : box30300_13_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154) = box30300_13_gram4_run0 :=
  box30300_13_gram4_run0_eq

def box30300_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram4_run0 0 0 5 6 (67288500582735) false).map Grid.toRows)
def box30300_13_gram4_left : Option (Grid 12) := box30300_13_gram4_leftRows.map Grid.ofRows
theorem box30300_13_gram4_left_eq : splitChild? row30300Orientation.signs box30300_13_gram4_run0 0 0 5 6 (67288500582735) false = box30300_13_gram4_left := by decide +kernel

def box30300_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram4_run0 0 0 5 6 (67288500582735) true).map Grid.toRows)
def box30300_13_gram4_right : Option (Grid 12) := box30300_13_gram4_rightRows.map Grid.ofRows
theorem box30300_13_gram4_right_eq : splitChild? row30300Orientation.signs box30300_13_gram4_run0 0 0 5 6 (67288500582735) true = box30300_13_gram4_right := by decide +kernel

def box30300_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram4_left.bind (run row30300Orientation.signs 1 0x5362))).map Grid.toRows)
def box30300_13_gram5_run0 : Option (Grid 12) := box30300_13_gram5_run0Rows.map Grid.ofRows
theorem box30300_13_gram5_run0_eq : (box30300_13_gram4_left.bind (run row30300Orientation.signs 1 0x5362)) = box30300_13_gram5_run0 := by decide +kernel

theorem box30300_13_gram5_run : box30300_13_gram4_left.bind (run row30300Orientation.signs 1 0x5362) = box30300_13_gram5_run0 :=
  box30300_13_gram5_run0_eq

def box30300_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram5_run0 0 0 4 5 (91680906958794) false).map Grid.toRows)
def box30300_13_gram5_left : Option (Grid 12) := box30300_13_gram5_leftRows.map Grid.ofRows
theorem box30300_13_gram5_left_eq : splitChild? row30300Orientation.signs box30300_13_gram5_run0 0 0 4 5 (91680906958794) false = box30300_13_gram5_left := by decide +kernel

def box30300_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram5_run0 0 0 4 5 (91680906958794) true).map Grid.toRows)
def box30300_13_gram5_right : Option (Grid 12) := box30300_13_gram5_rightRows.map Grid.ofRows
theorem box30300_13_gram5_right_eq : splitChild? row30300Orientation.signs box30300_13_gram5_run0 0 0 4 5 (91680906958794) true = box30300_13_gram5_right := by decide +kernel

theorem box30300_13_gram30_run : box30300_13_gram4_right.bind (run row30300Orientation.signs 0 0x0) = box30300_13_gram4_right :=
  run_from_zero row30300Orientation.signs 0 box30300_13_gram4_right

def box30300_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram4_right 0 0 4 5 (91680906958794) false).map Grid.toRows)
def box30300_13_gram30_left : Option (Grid 12) := box30300_13_gram30_leftRows.map Grid.ofRows
theorem box30300_13_gram30_left_eq : splitChild? row30300Orientation.signs box30300_13_gram4_right 0 0 4 5 (91680906958794) false = box30300_13_gram30_left := by decide +kernel

def box30300_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram4_right 0 0 4 5 (91680906958794) true).map Grid.toRows)
def box30300_13_gram30_right : Option (Grid 12) := box30300_13_gram30_rightRows.map Grid.ofRows
theorem box30300_13_gram30_right_eq : splitChild? row30300Orientation.signs box30300_13_gram4_right 0 0 4 5 (91680906958794) true = box30300_13_gram30_right := by decide +kernel

def box30300_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram30_left.bind (run row30300Orientation.signs 1 0x9154))).map Grid.toRows)
def box30300_13_gram31_run0 : Option (Grid 12) := box30300_13_gram31_run0Rows.map Grid.ofRows
theorem box30300_13_gram31_run0_eq : (box30300_13_gram30_left.bind (run row30300Orientation.signs 1 0x9154)) = box30300_13_gram31_run0 := by decide +kernel

theorem box30300_13_gram31_run : box30300_13_gram30_left.bind (run row30300Orientation.signs 1 0x9154) = box30300_13_gram31_run0 :=
  box30300_13_gram31_run0_eq

def box30300_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram31_run0 0 0 5 6 (87091604822939) false).map Grid.toRows)
def box30300_13_gram31_left : Option (Grid 12) := box30300_13_gram31_leftRows.map Grid.ofRows
theorem box30300_13_gram31_left_eq : splitChild? row30300Orientation.signs box30300_13_gram31_run0 0 0 5 6 (87091604822939) false = box30300_13_gram31_left := by decide +kernel

def box30300_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram31_run0 0 0 5 6 (87091604822939) true).map Grid.toRows)
def box30300_13_gram31_right : Option (Grid 12) := box30300_13_gram31_rightRows.map Grid.ofRows
theorem box30300_13_gram31_right_eq : splitChild? row30300Orientation.signs box30300_13_gram31_run0 0 0 5 6 (87091604822939) true = box30300_13_gram31_right := by decide +kernel

def box30300_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram30_right.bind (run row30300Orientation.signs 1 0xa654))).map Grid.toRows)
def box30300_13_gram64_run0 : Option (Grid 12) := box30300_13_gram64_run0Rows.map Grid.ofRows
theorem box30300_13_gram64_run0_eq : (box30300_13_gram30_right.bind (run row30300Orientation.signs 1 0xa654)) = box30300_13_gram64_run0 := by decide +kernel

theorem box30300_13_gram64_run : box30300_13_gram30_right.bind (run row30300Orientation.signs 1 0xa654) = box30300_13_gram64_run0 :=
  box30300_13_gram64_run0_eq

def box30300_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram64_run0 0 0 5 6 (87091604822939) false).map Grid.toRows)
def box30300_13_gram64_left : Option (Grid 12) := box30300_13_gram64_leftRows.map Grid.ofRows
theorem box30300_13_gram64_left_eq : splitChild? row30300Orientation.signs box30300_13_gram64_run0 0 0 5 6 (87091604822939) false = box30300_13_gram64_left := by decide +kernel

def box30300_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram64_run0 0 0 5 6 (87091604822939) true).map Grid.toRows)
def box30300_13_gram64_right : Option (Grid 12) := box30300_13_gram64_rightRows.map Grid.ofRows
theorem box30300_13_gram64_right_eq : splitChild? row30300Orientation.signs box30300_13_gram64_run0 0 0 5 6 (87091604822939) true = box30300_13_gram64_right := by decide +kernel

def box30300_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram64_left.bind (run row30300Orientation.signs 1 0x5362))).map Grid.toRows)
def box30300_13_gram65_run0 : Option (Grid 12) := box30300_13_gram65_run0Rows.map Grid.ofRows
theorem box30300_13_gram65_run0_eq : (box30300_13_gram64_left.bind (run row30300Orientation.signs 1 0x5362)) = box30300_13_gram65_run0 := by decide +kernel

theorem box30300_13_gram65_run : box30300_13_gram64_left.bind (run row30300Orientation.signs 1 0x5362) = box30300_13_gram65_run0 :=
  box30300_13_gram65_run0_eq

def box30300_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram65_run0 0 0 4 5 (102347342768205) false).map Grid.toRows)
def box30300_13_gram65_left : Option (Grid 12) := box30300_13_gram65_leftRows.map Grid.ofRows
theorem box30300_13_gram65_left_eq : splitChild? row30300Orientation.signs box30300_13_gram65_run0 0 0 4 5 (102347342768205) false = box30300_13_gram65_left := by decide +kernel

def box30300_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram65_run0 0 0 4 5 (102347342768205) true).map Grid.toRows)
def box30300_13_gram65_right : Option (Grid 12) := box30300_13_gram65_rightRows.map Grid.ofRows
theorem box30300_13_gram65_right_eq : splitChild? row30300Orientation.signs box30300_13_gram65_run0 0 0 4 5 (102347342768205) true = box30300_13_gram65_right := by decide +kernel

def box30300_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram0_right.bind (run row30300Orientation.signs 9 0x314040515486b465a2548254654250425041))).map Grid.toRows)
def box30300_13_gram112_run0 : Option (Grid 12) := box30300_13_gram112_run0Rows.map Grid.ofRows
theorem box30300_13_gram112_run0_eq : (box30300_13_gram0_right.bind (run row30300Orientation.signs 9 0x314040515486b465a2548254654250425041)) = box30300_13_gram112_run0 := by decide +kernel

theorem box30300_13_gram112_run : box30300_13_gram0_right.bind (run row30300Orientation.signs 9 0x314040515486b465a2548254654250425041) = box30300_13_gram112_run0 :=
  box30300_13_gram112_run0_eq

def box30300_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram112_run0 0 0 5 6 (80647373537482) false).map Grid.toRows)
def box30300_13_gram112_left : Option (Grid 12) := box30300_13_gram112_leftRows.map Grid.ofRows
theorem box30300_13_gram112_left_eq : splitChild? row30300Orientation.signs box30300_13_gram112_run0 0 0 5 6 (80647373537482) false = box30300_13_gram112_left := by decide +kernel

def box30300_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram112_run0 0 0 5 6 (80647373537482) true).map Grid.toRows)
def box30300_13_gram112_right : Option (Grid 12) := box30300_13_gram112_rightRows.map Grid.ofRows
theorem box30300_13_gram112_right_eq : splitChild? row30300Orientation.signs box30300_13_gram112_run0 0 0 5 6 (80647373537482) true = box30300_13_gram112_right := by decide +kernel

theorem box30300_13_gram113_run : box30300_13_gram112_left.bind (run row30300Orientation.signs 0 0x0) = box30300_13_gram112_left :=
  run_from_zero row30300Orientation.signs 0 box30300_13_gram112_left

def box30300_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram112_left 0 0 5 6 (54164832819905) false).map Grid.toRows)
def box30300_13_gram113_left : Option (Grid 12) := box30300_13_gram113_leftRows.map Grid.ofRows
theorem box30300_13_gram113_left_eq : splitChild? row30300Orientation.signs box30300_13_gram112_left 0 0 5 6 (54164832819905) false = box30300_13_gram113_left := by decide +kernel

def box30300_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram112_left 0 0 5 6 (54164832819905) true).map Grid.toRows)
def box30300_13_gram113_right : Option (Grid 12) := box30300_13_gram113_rightRows.map Grid.ofRows
theorem box30300_13_gram113_right_eq : splitChild? row30300Orientation.signs box30300_13_gram112_left 0 0 5 6 (54164832819905) true = box30300_13_gram113_right := by decide +kernel

def box30300_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_13_gram113_left.bind (run row30300Orientation.signs 9 0x3165b5949042603232605310548631655362))).map Grid.toRows)
def box30300_13_gram114_run0 : Option (Grid 12) := box30300_13_gram114_run0Rows.map Grid.ofRows
theorem box30300_13_gram114_run0_eq : (box30300_13_gram113_left.bind (run row30300Orientation.signs 9 0x3165b5949042603232605310548631655362)) = box30300_13_gram114_run0 := by decide +kernel

theorem box30300_13_gram114_run : box30300_13_gram113_left.bind (run row30300Orientation.signs 9 0x3165b5949042603232605310548631655362) = box30300_13_gram114_run0 :=
  box30300_13_gram114_run0_eq

def box30300_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram114_run0 0 0 4 5 (134600136674984) false).map Grid.toRows)
def box30300_13_gram114_left : Option (Grid 12) := box30300_13_gram114_leftRows.map Grid.ofRows
theorem box30300_13_gram114_left_eq : splitChild? row30300Orientation.signs box30300_13_gram114_run0 0 0 4 5 (134600136674984) false = box30300_13_gram114_left := by decide +kernel

def box30300_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_13_gram114_run0 0 0 4 5 (134600136674984) true).map Grid.toRows)
def box30300_13_gram114_right : Option (Grid 12) := box30300_13_gram114_rightRows.map Grid.ofRows
theorem box30300_13_gram114_right_eq : splitChild? row30300Orientation.signs box30300_13_gram114_run0 0 0 4 5 (134600136674984) true = box30300_13_gram114_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
