module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30493_15_start : Option (Grid 12) := box30493_15_startRows.map Grid.ofRows
theorem box30493_15_start_eq : (some (angleStart row30493Pattern row30493Cuts (209329421742506, 209698857649439))) = box30493_15_start := by decide +kernel

def box30493_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_15_gram0_run0 : Option (Grid 12) := box30493_15_gram0_run0Rows.map Grid.ofRows
theorem box30493_15_gram0_run0_eq : (box30493_15_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_15_gram0_run0 := by decide +kernel

theorem box30493_15_gram0_run : box30493_15_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_15_gram0_run0 :=
  box30493_15_gram0_run0_eq

def box30493_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram0_run0 0 0 3 5 (-119787614801521) false).map Grid.toRows)
def box30493_15_gram0_left : Option (Grid 12) := box30493_15_gram0_leftRows.map Grid.ofRows
theorem box30493_15_gram0_left_eq : splitChild? row30493Orientation.signs box30493_15_gram0_run0 0 0 3 5 (-119787614801521) false = box30493_15_gram0_left := by decide +kernel

def box30493_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram0_run0 0 0 3 5 (-119787614801521) true).map Grid.toRows)
def box30493_15_gram0_right : Option (Grid 12) := box30493_15_gram0_rightRows.map Grid.ofRows
theorem box30493_15_gram0_right_eq : splitChild? row30493Orientation.signs box30493_15_gram0_run0 0 0 3 5 (-119787614801521) true = box30493_15_gram0_right := by decide +kernel

theorem box30493_15_gram2_run : box30493_15_gram0_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram0_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram0_right

def box30493_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram0_right 0 0 2 3 (101815353561897) false).map Grid.toRows)
def box30493_15_gram2_left : Option (Grid 12) := box30493_15_gram2_leftRows.map Grid.ofRows
theorem box30493_15_gram2_left_eq : splitChild? row30493Orientation.signs box30493_15_gram0_right 0 0 2 3 (101815353561897) false = box30493_15_gram2_left := by decide +kernel

def box30493_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram0_right 0 0 2 3 (101815353561897) true).map Grid.toRows)
def box30493_15_gram2_right : Option (Grid 12) := box30493_15_gram2_rightRows.map Grid.ofRows
theorem box30493_15_gram2_right_eq : splitChild? row30493Orientation.signs box30493_15_gram0_right 0 0 2 3 (101815353561897) true = box30493_15_gram2_right := by decide +kernel

theorem box30493_15_gram3_run : box30493_15_gram2_left.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram2_left :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram2_left

def box30493_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram2_left 0 0 3 5 (-74831993377562) false).map Grid.toRows)
def box30493_15_gram3_left : Option (Grid 12) := box30493_15_gram3_leftRows.map Grid.ofRows
theorem box30493_15_gram3_left_eq : splitChild? row30493Orientation.signs box30493_15_gram2_left 0 0 3 5 (-74831993377562) false = box30493_15_gram3_left := by decide +kernel

def box30493_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram2_left 0 0 3 5 (-74831993377562) true).map Grid.toRows)
def box30493_15_gram3_right : Option (Grid 12) := box30493_15_gram3_rightRows.map Grid.ofRows
theorem box30493_15_gram3_right_eq : splitChild? row30493Orientation.signs box30493_15_gram2_left 0 0 3 5 (-74831993377562) true = box30493_15_gram3_right := by decide +kernel

theorem box30493_15_gram4_run : box30493_15_gram3_left.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram3_left :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram3_left

def box30493_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram3_left 0 0 2 3 (65845862757749) false).map Grid.toRows)
def box30493_15_gram4_left : Option (Grid 12) := box30493_15_gram4_leftRows.map Grid.ofRows
theorem box30493_15_gram4_left_eq : splitChild? row30493Orientation.signs box30493_15_gram3_left 0 0 2 3 (65845862757749) false = box30493_15_gram4_left := by decide +kernel

def box30493_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram3_left 0 0 2 3 (65845862757749) true).map Grid.toRows)
def box30493_15_gram4_right : Option (Grid 12) := box30493_15_gram4_rightRows.map Grid.ofRows
theorem box30493_15_gram4_right_eq : splitChild? row30493Orientation.signs box30493_15_gram3_left 0 0 2 3 (65845862757749) true = box30493_15_gram4_right := by decide +kernel

def box30493_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram4_right.bind (run row30493Orientation.signs 1 0xb361))).map Grid.toRows)
def box30493_15_gram6_run0 : Option (Grid 12) := box30493_15_gram6_run0Rows.map Grid.ofRows
theorem box30493_15_gram6_run0_eq : (box30493_15_gram4_right.bind (run row30493Orientation.signs 1 0xb361)) = box30493_15_gram6_run0 := by decide +kernel

theorem box30493_15_gram6_run : box30493_15_gram4_right.bind (run row30493Orientation.signs 1 0xb361) = box30493_15_gram6_run0 :=
  box30493_15_gram6_run0_eq

def box30493_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram6_run0 0 0 3 5 (-97309804089542) false).map Grid.toRows)
def box30493_15_gram6_left : Option (Grid 12) := box30493_15_gram6_leftRows.map Grid.ofRows
theorem box30493_15_gram6_left_eq : splitChild? row30493Orientation.signs box30493_15_gram6_run0 0 0 3 5 (-97309804089542) false = box30493_15_gram6_left := by decide +kernel

def box30493_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram6_run0 0 0 3 5 (-97309804089542) true).map Grid.toRows)
def box30493_15_gram6_right : Option (Grid 12) := box30493_15_gram6_rightRows.map Grid.ofRows
theorem box30493_15_gram6_right_eq : splitChild? row30493Orientation.signs box30493_15_gram6_run0 0 0 3 5 (-97309804089542) true = box30493_15_gram6_right := by decide +kernel

def box30493_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram6_left.bind (run row30493Orientation.signs 1 0x7153))).map Grid.toRows)
def box30493_15_gram7_run0 : Option (Grid 12) := box30493_15_gram7_run0Rows.map Grid.ofRows
theorem box30493_15_gram7_run0_eq : (box30493_15_gram6_left.bind (run row30493Orientation.signs 1 0x7153)) = box30493_15_gram7_run0 := by decide +kernel

theorem box30493_15_gram7_run : box30493_15_gram6_left.bind (run row30493Orientation.signs 1 0x7153) = box30493_15_gram7_run0 :=
  box30493_15_gram7_run0_eq

def box30493_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram7_run0 0 0 2 3 (83830608159823) false).map Grid.toRows)
def box30493_15_gram7_left : Option (Grid 12) := box30493_15_gram7_leftRows.map Grid.ofRows
theorem box30493_15_gram7_left_eq : splitChild? row30493Orientation.signs box30493_15_gram7_run0 0 0 2 3 (83830608159823) false = box30493_15_gram7_left := by decide +kernel

def box30493_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram7_run0 0 0 2 3 (83830608159823) true).map Grid.toRows)
def box30493_15_gram7_right : Option (Grid 12) := box30493_15_gram7_rightRows.map Grid.ofRows
theorem box30493_15_gram7_right_eq : splitChild? row30493Orientation.signs box30493_15_gram7_run0 0 0 2 3 (83830608159823) true = box30493_15_gram7_right := by decide +kernel

def box30493_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram7_left.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
def box30493_15_gram8_run0 : Option (Grid 12) := box30493_15_gram8_run0Rows.map Grid.ofRows
theorem box30493_15_gram8_run0_eq : (box30493_15_gram7_left.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_15_gram8_run0 := by decide +kernel

theorem box30493_15_gram8_run : box30493_15_gram7_left.bind (run row30493Orientation.signs 2 0x87207032) = box30493_15_gram8_run0 :=
  box30493_15_gram8_run0_eq

def box30493_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram8_run0 0 0 3 5 (-108548709445532) false).map Grid.toRows)
def box30493_15_gram8_left : Option (Grid 12) := box30493_15_gram8_leftRows.map Grid.ofRows
theorem box30493_15_gram8_left_eq : splitChild? row30493Orientation.signs box30493_15_gram8_run0 0 0 3 5 (-108548709445532) false = box30493_15_gram8_left := by decide +kernel

def box30493_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram8_run0 0 0 3 5 (-108548709445532) true).map Grid.toRows)
def box30493_15_gram8_right : Option (Grid 12) := box30493_15_gram8_rightRows.map Grid.ofRows
theorem box30493_15_gram8_right_eq : splitChild? row30493Orientation.signs box30493_15_gram8_run0 0 0 3 5 (-108548709445532) true = box30493_15_gram8_right := by decide +kernel

theorem box30493_15_gram9_run : box30493_15_gram8_left.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram8_left :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram8_left

def box30493_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram8_left 0 0 2 3 (74838235458786) false).map Grid.toRows)
def box30493_15_gram9_left : Option (Grid 12) := box30493_15_gram9_leftRows.map Grid.ofRows
theorem box30493_15_gram9_left_eq : splitChild? row30493Orientation.signs box30493_15_gram8_left 0 0 2 3 (74838235458786) false = box30493_15_gram9_left := by decide +kernel

def box30493_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram8_left 0 0 2 3 (74838235458786) true).map Grid.toRows)
def box30493_15_gram9_right : Option (Grid 12) := box30493_15_gram9_rightRows.map Grid.ofRows
theorem box30493_15_gram9_right_eq : splitChild? row30493Orientation.signs box30493_15_gram8_left 0 0 2 3 (74838235458786) true = box30493_15_gram9_right := by decide +kernel

def box30493_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram9_right.bind (run row30493Orientation.signs 11 0x74304031431043927531423171203120215390727032))).map Grid.toRows)
def box30493_15_gram11_run0 : Option (Grid 12) := box30493_15_gram11_run0Rows.map Grid.ofRows
theorem box30493_15_gram11_run0_eq : (box30493_15_gram9_right.bind (run row30493Orientation.signs 11 0x74304031431043927531423171203120215390727032)) = box30493_15_gram11_run0 := by decide +kernel

theorem box30493_15_gram11_run : box30493_15_gram9_right.bind (run row30493Orientation.signs 11 0x74304031431043927531423171203120215390727032) = box30493_15_gram11_run0 :=
  box30493_15_gram11_run0_eq

def box30493_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram11_run0 0 0 3 5 (-114168162123527) false).map Grid.toRows)
def box30493_15_gram11_left : Option (Grid 12) := box30493_15_gram11_leftRows.map Grid.ofRows
theorem box30493_15_gram11_left_eq : splitChild? row30493Orientation.signs box30493_15_gram11_run0 0 0 3 5 (-114168162123527) false = box30493_15_gram11_left := by decide +kernel

def box30493_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram11_run0 0 0 3 5 (-114168162123527) true).map Grid.toRows)
def box30493_15_gram11_right : Option (Grid 12) := box30493_15_gram11_rightRows.map Grid.ofRows
theorem box30493_15_gram11_right_eq : splitChild? row30493Orientation.signs box30493_15_gram11_run0 0 0 3 5 (-114168162123527) true = box30493_15_gram11_right := by decide +kernel

theorem box30493_15_gram17_run : box30493_15_gram11_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram11_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram11_right

def box30493_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram11_right 0 0 2 3 (79334421809304) false).map Grid.toRows)
def box30493_15_gram17_left : Option (Grid 12) := box30493_15_gram17_leftRows.map Grid.ofRows
theorem box30493_15_gram17_left_eq : splitChild? row30493Orientation.signs box30493_15_gram11_right 0 0 2 3 (79334421809304) false = box30493_15_gram17_left := by decide +kernel

def box30493_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram11_right 0 0 2 3 (79334421809304) true).map Grid.toRows)
def box30493_15_gram17_right : Option (Grid 12) := box30493_15_gram17_rightRows.map Grid.ofRows
theorem box30493_15_gram17_right_eq : splitChild? row30493Orientation.signs box30493_15_gram11_right 0 0 2 3 (79334421809304) true = box30493_15_gram17_right := by decide +kernel

theorem box30493_15_gram32_run : box30493_15_gram8_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram8_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram8_right

def box30493_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram8_right 0 0 2 3 (74838235458786) false).map Grid.toRows)
def box30493_15_gram32_left : Option (Grid 12) := box30493_15_gram32_leftRows.map Grid.ofRows
theorem box30493_15_gram32_left_eq : splitChild? row30493Orientation.signs box30493_15_gram8_right 0 0 2 3 (74838235458786) false = box30493_15_gram32_left := by decide +kernel

def box30493_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram8_right 0 0 2 3 (74838235458786) true).map Grid.toRows)
def box30493_15_gram32_right : Option (Grid 12) := box30493_15_gram32_rightRows.map Grid.ofRows
theorem box30493_15_gram32_right_eq : splitChild? row30493Orientation.signs box30493_15_gram8_right 0 0 2 3 (74838235458786) true = box30493_15_gram32_right := by decide +kernel

def box30493_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram32_right.bind (run row30493Orientation.signs 5 0x75627632765070325032))).map Grid.toRows)
def box30493_15_gram34_run0 : Option (Grid 12) := box30493_15_gram34_run0Rows.map Grid.ofRows
theorem box30493_15_gram34_run0_eq : (box30493_15_gram32_right.bind (run row30493Orientation.signs 5 0x75627632765070325032)) = box30493_15_gram34_run0 := by decide +kernel

theorem box30493_15_gram34_run : box30493_15_gram32_right.bind (run row30493Orientation.signs 5 0x75627632765070325032) = box30493_15_gram34_run0 :=
  box30493_15_gram34_run0_eq

def box30493_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram34_run0 0 0 3 5 (-102929256767537) false).map Grid.toRows)
def box30493_15_gram34_left : Option (Grid 12) := box30493_15_gram34_leftRows.map Grid.ofRows
theorem box30493_15_gram34_left_eq : splitChild? row30493Orientation.signs box30493_15_gram34_run0 0 0 3 5 (-102929256767537) false = box30493_15_gram34_left := by decide +kernel

def box30493_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram34_run0 0 0 3 5 (-102929256767537) true).map Grid.toRows)
def box30493_15_gram34_right : Option (Grid 12) := box30493_15_gram34_rightRows.map Grid.ofRows
theorem box30493_15_gram34_right_eq : splitChild? row30493Orientation.signs box30493_15_gram34_run0 0 0 3 5 (-102929256767537) true = box30493_15_gram34_right := by decide +kernel

def box30493_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram34_left.bind (run row30493Orientation.signs 16 0x7482421040314392423131205497908380739563985387538253215363527532))).map Grid.toRows)
def box30493_15_gram35_run0 : Option (Grid 12) := box30493_15_gram35_run0Rows.map Grid.ofRows
theorem box30493_15_gram35_run0_eq : (box30493_15_gram34_left.bind (run row30493Orientation.signs 16 0x7482421040314392423131205497908380739563985387538253215363527532)) = box30493_15_gram35_run0 := by decide +kernel

theorem box30493_15_gram35_run : box30493_15_gram34_left.bind (run row30493Orientation.signs 16 0x7482421040314392423131205497908380739563985387538253215363527532) = box30493_15_gram35_run0 :=
  box30493_15_gram35_run0_eq

def box30493_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram35_run0 0 0 2 3 (79334421809304) false).map Grid.toRows)
def box30493_15_gram35_left : Option (Grid 12) := box30493_15_gram35_leftRows.map Grid.ofRows
theorem box30493_15_gram35_left_eq : splitChild? row30493Orientation.signs box30493_15_gram35_run0 0 0 2 3 (79334421809304) false = box30493_15_gram35_left := by decide +kernel

def box30493_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram35_run0 0 0 2 3 (79334421809304) true).map Grid.toRows)
def box30493_15_gram35_right : Option (Grid 12) := box30493_15_gram35_rightRows.map Grid.ofRows
theorem box30493_15_gram35_right_eq : splitChild? row30493Orientation.signs box30493_15_gram35_run0 0 0 2 3 (79334421809304) true = box30493_15_gram35_right := by decide +kernel

def box30493_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram7_right.bind (run row30493Orientation.signs 4 0x7650215370325032))).map Grid.toRows)
def box30493_15_gram61_run0 : Option (Grid 12) := box30493_15_gram61_run0Rows.map Grid.ofRows
theorem box30493_15_gram61_run0_eq : (box30493_15_gram7_right.bind (run row30493Orientation.signs 4 0x7650215370325032)) = box30493_15_gram61_run0 := by decide +kernel

theorem box30493_15_gram61_run : box30493_15_gram7_right.bind (run row30493Orientation.signs 4 0x7650215370325032) = box30493_15_gram61_run0 :=
  box30493_15_gram61_run0_eq

def box30493_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram61_run0 0 0 3 5 (-108548709445532) false).map Grid.toRows)
def box30493_15_gram61_left : Option (Grid 12) := box30493_15_gram61_leftRows.map Grid.ofRows
theorem box30493_15_gram61_left_eq : splitChild? row30493Orientation.signs box30493_15_gram61_run0 0 0 3 5 (-108548709445532) false = box30493_15_gram61_left := by decide +kernel

def box30493_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram61_run0 0 0 3 5 (-108548709445532) true).map Grid.toRows)
def box30493_15_gram61_right : Option (Grid 12) := box30493_15_gram61_rightRows.map Grid.ofRows
theorem box30493_15_gram61_right_eq : splitChild? row30493Orientation.signs box30493_15_gram61_run0 0 0 3 5 (-108548709445532) true = box30493_15_gram61_right := by decide +kernel

def box30493_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram61_right.bind (run row30493Orientation.signs 2 0x86536352))).map Grid.toRows)
def box30493_15_gram67_run0 : Option (Grid 12) := box30493_15_gram67_run0Rows.map Grid.ofRows
theorem box30493_15_gram67_run0_eq : (box30493_15_gram61_right.bind (run row30493Orientation.signs 2 0x86536352)) = box30493_15_gram67_run0 := by decide +kernel

theorem box30493_15_gram67_run : box30493_15_gram61_right.bind (run row30493Orientation.signs 2 0x86536352) = box30493_15_gram67_run0 :=
  box30493_15_gram67_run0_eq

def box30493_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram67_run0 0 0 2 3 (92822980860860) false).map Grid.toRows)
def box30493_15_gram67_left : Option (Grid 12) := box30493_15_gram67_leftRows.map Grid.ofRows
theorem box30493_15_gram67_left_eq : splitChild? row30493Orientation.signs box30493_15_gram67_run0 0 0 2 3 (92822980860860) false = box30493_15_gram67_left := by decide +kernel

def box30493_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram67_run0 0 0 2 3 (92822980860860) true).map Grid.toRows)
def box30493_15_gram67_right : Option (Grid 12) := box30493_15_gram67_rightRows.map Grid.ofRows
theorem box30493_15_gram67_right_eq : splitChild? row30493Orientation.signs box30493_15_gram67_run0 0 0 2 3 (92822980860860) true = box30493_15_gram67_right := by decide +kernel

def box30493_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram67_left.bind (run row30493Orientation.signs 9 0x439242314392876275627632703242313120))).map Grid.toRows)
def box30493_15_gram68_run0 : Option (Grid 12) := box30493_15_gram68_run0Rows.map Grid.ofRows
theorem box30493_15_gram68_run0_eq : (box30493_15_gram67_left.bind (run row30493Orientation.signs 9 0x439242314392876275627632703242313120)) = box30493_15_gram68_run0 := by decide +kernel

theorem box30493_15_gram68_run : box30493_15_gram67_left.bind (run row30493Orientation.signs 9 0x439242314392876275627632703242313120) = box30493_15_gram68_run0 :=
  box30493_15_gram68_run0_eq

def box30493_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram68_run0 0 0 3 5 (-102929256767537) false).map Grid.toRows)
def box30493_15_gram68_left : Option (Grid 12) := box30493_15_gram68_leftRows.map Grid.ofRows
theorem box30493_15_gram68_left_eq : splitChild? row30493Orientation.signs box30493_15_gram68_run0 0 0 3 5 (-102929256767537) false = box30493_15_gram68_left := by decide +kernel

def box30493_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram68_run0 0 0 3 5 (-102929256767537) true).map Grid.toRows)
def box30493_15_gram68_right : Option (Grid 12) := box30493_15_gram68_rightRows.map Grid.ofRows
theorem box30493_15_gram68_right_eq : splitChild? row30493Orientation.signs box30493_15_gram68_run0 0 0 3 5 (-102929256767537) true = box30493_15_gram68_right := by decide +kernel

theorem box30493_15_gram92_run : box30493_15_gram6_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram6_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram6_right

def box30493_15_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram6_right 0 0 2 3 (83830608159823) false).map Grid.toRows)
def box30493_15_gram92_left : Option (Grid 12) := box30493_15_gram92_leftRows.map Grid.ofRows
theorem box30493_15_gram92_left_eq : splitChild? row30493Orientation.signs box30493_15_gram6_right 0 0 2 3 (83830608159823) false = box30493_15_gram92_left := by decide +kernel

def box30493_15_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram6_right 0 0 2 3 (83830608159823) true).map Grid.toRows)
def box30493_15_gram92_right : Option (Grid 12) := box30493_15_gram92_rightRows.map Grid.ofRows
theorem box30493_15_gram92_right_eq : splitChild? row30493Orientation.signs box30493_15_gram6_right 0 0 2 3 (83830608159823) true = box30493_15_gram92_right := by decide +kernel

def box30493_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram92_left.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
def box30493_15_gram93_run0 : Option (Grid 12) := box30493_15_gram93_run0Rows.map Grid.ofRows
theorem box30493_15_gram93_run0_eq : (box30493_15_gram92_left.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_15_gram93_run0 := by decide +kernel

theorem box30493_15_gram93_run : box30493_15_gram92_left.bind (run row30493Orientation.signs 2 0x87207032) = box30493_15_gram93_run0 :=
  box30493_15_gram93_run0_eq

def box30493_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram93_run0 0 0 3 5 (-86070898733552) false).map Grid.toRows)
def box30493_15_gram93_left : Option (Grid 12) := box30493_15_gram93_leftRows.map Grid.ofRows
theorem box30493_15_gram93_left_eq : splitChild? row30493Orientation.signs box30493_15_gram93_run0 0 0 3 5 (-86070898733552) false = box30493_15_gram93_left := by decide +kernel

def box30493_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram93_run0 0 0 3 5 (-86070898733552) true).map Grid.toRows)
def box30493_15_gram93_right : Option (Grid 12) := box30493_15_gram93_rightRows.map Grid.ofRows
theorem box30493_15_gram93_right_eq : splitChild? row30493Orientation.signs box30493_15_gram93_run0 0 0 3 5 (-86070898733552) true = box30493_15_gram93_right := by decide +kernel

theorem box30493_15_gram94_run : box30493_15_gram93_left.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram93_left :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram93_left

def box30493_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram93_left 0 0 2 3 (74838235458786) false).map Grid.toRows)
def box30493_15_gram94_left : Option (Grid 12) := box30493_15_gram94_leftRows.map Grid.ofRows
theorem box30493_15_gram94_left_eq : splitChild? row30493Orientation.signs box30493_15_gram93_left 0 0 2 3 (74838235458786) false = box30493_15_gram94_left := by decide +kernel

def box30493_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram93_left 0 0 2 3 (74838235458786) true).map Grid.toRows)
def box30493_15_gram94_right : Option (Grid 12) := box30493_15_gram94_rightRows.map Grid.ofRows
theorem box30493_15_gram94_right_eq : splitChild? row30493Orientation.signs box30493_15_gram93_left 0 0 2 3 (74838235458786) true = box30493_15_gram94_right := by decide +kernel

theorem box30493_15_gram96_run : box30493_15_gram94_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram94_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram94_right

def box30493_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram94_right 0 0 3 5 (-91690351411547) false).map Grid.toRows)
def box30493_15_gram96_left : Option (Grid 12) := box30493_15_gram96_leftRows.map Grid.ofRows
theorem box30493_15_gram96_left_eq : splitChild? row30493Orientation.signs box30493_15_gram94_right 0 0 3 5 (-91690351411547) false = box30493_15_gram96_left := by decide +kernel

def box30493_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram94_right 0 0 3 5 (-91690351411547) true).map Grid.toRows)
def box30493_15_gram96_right : Option (Grid 12) := box30493_15_gram96_rightRows.map Grid.ofRows
theorem box30493_15_gram96_right_eq : splitChild? row30493Orientation.signs box30493_15_gram94_right 0 0 3 5 (-91690351411547) true = box30493_15_gram96_right := by decide +kernel

def box30493_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram92_right.bind (run row30493Orientation.signs 1 0x9532))).map Grid.toRows)
def box30493_15_gram130_run0 : Option (Grid 12) := box30493_15_gram130_run0Rows.map Grid.ofRows
theorem box30493_15_gram130_run0_eq : (box30493_15_gram92_right.bind (run row30493Orientation.signs 1 0x9532)) = box30493_15_gram130_run0 := by decide +kernel

theorem box30493_15_gram130_run : box30493_15_gram92_right.bind (run row30493Orientation.signs 1 0x9532) = box30493_15_gram130_run0 :=
  box30493_15_gram130_run0_eq

def box30493_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram130_run0 0 0 3 5 (-86070898733552) false).map Grid.toRows)
def box30493_15_gram130_left : Option (Grid 12) := box30493_15_gram130_leftRows.map Grid.ofRows
theorem box30493_15_gram130_left_eq : splitChild? row30493Orientation.signs box30493_15_gram130_run0 0 0 3 5 (-86070898733552) false = box30493_15_gram130_left := by decide +kernel

def box30493_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram130_run0 0 0 3 5 (-86070898733552) true).map Grid.toRows)
def box30493_15_gram130_right : Option (Grid 12) := box30493_15_gram130_rightRows.map Grid.ofRows
theorem box30493_15_gram130_right_eq : splitChild? row30493Orientation.signs box30493_15_gram130_run0 0 0 3 5 (-86070898733552) true = box30493_15_gram130_right := by decide +kernel

def box30493_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram130_left.bind (run row30493Orientation.signs 1 0x9532))).map Grid.toRows)
def box30493_15_gram131_run0 : Option (Grid 12) := box30493_15_gram131_run0Rows.map Grid.ofRows
theorem box30493_15_gram131_run0_eq : (box30493_15_gram130_left.bind (run row30493Orientation.signs 1 0x9532)) = box30493_15_gram131_run0 := by decide +kernel

theorem box30493_15_gram131_run : box30493_15_gram130_left.bind (run row30493Orientation.signs 1 0x9532) = box30493_15_gram131_run0 :=
  box30493_15_gram131_run0_eq

def box30493_15_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram131_run0 0 0 2 3 (92822980860860) false).map Grid.toRows)
def box30493_15_gram131_left : Option (Grid 12) := box30493_15_gram131_leftRows.map Grid.ofRows
theorem box30493_15_gram131_left_eq : splitChild? row30493Orientation.signs box30493_15_gram131_run0 0 0 2 3 (92822980860860) false = box30493_15_gram131_left := by decide +kernel

def box30493_15_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram131_run0 0 0 2 3 (92822980860860) true).map Grid.toRows)
def box30493_15_gram131_right : Option (Grid 12) := box30493_15_gram131_rightRows.map Grid.ofRows
theorem box30493_15_gram131_right_eq : splitChild? row30493Orientation.signs box30493_15_gram131_run0 0 0 2 3 (92822980860860) true = box30493_15_gram131_right := by decide +kernel

def box30493_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram131_left.bind (run row30493Orientation.signs 3 0x983287207032))).map Grid.toRows)
def box30493_15_gram132_run0 : Option (Grid 12) := box30493_15_gram132_run0Rows.map Grid.ofRows
theorem box30493_15_gram132_run0_eq : (box30493_15_gram131_left.bind (run row30493Orientation.signs 3 0x983287207032)) = box30493_15_gram132_run0 := by decide +kernel

theorem box30493_15_gram132_run : box30493_15_gram131_left.bind (run row30493Orientation.signs 3 0x983287207032) = box30493_15_gram132_run0 :=
  box30493_15_gram132_run0_eq

def box30493_15_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram132_run0 0 0 3 5 (-91690351411547) false).map Grid.toRows)
def box30493_15_gram132_left : Option (Grid 12) := box30493_15_gram132_leftRows.map Grid.ofRows
theorem box30493_15_gram132_left_eq : splitChild? row30493Orientation.signs box30493_15_gram132_run0 0 0 3 5 (-91690351411547) false = box30493_15_gram132_left := by decide +kernel

def box30493_15_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram132_run0 0 0 3 5 (-91690351411547) true).map Grid.toRows)
def box30493_15_gram132_right : Option (Grid 12) := box30493_15_gram132_rightRows.map Grid.ofRows
theorem box30493_15_gram132_right_eq : splitChild? row30493Orientation.signs box30493_15_gram132_run0 0 0 3 5 (-91690351411547) true = box30493_15_gram132_right := by decide +kernel

theorem box30493_15_gram166_run : box30493_15_gram130_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram130_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram130_right

def box30493_15_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram130_right 0 0 2 3 (92822980860860) false).map Grid.toRows)
def box30493_15_gram166_left : Option (Grid 12) := box30493_15_gram166_leftRows.map Grid.ofRows
theorem box30493_15_gram166_left_eq : splitChild? row30493Orientation.signs box30493_15_gram130_right 0 0 2 3 (92822980860860) false = box30493_15_gram166_left := by decide +kernel

def box30493_15_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram130_right 0 0 2 3 (92822980860860) true).map Grid.toRows)
def box30493_15_gram166_right : Option (Grid 12) := box30493_15_gram166_rightRows.map Grid.ofRows
theorem box30493_15_gram166_right_eq : splitChild? row30493Orientation.signs box30493_15_gram130_right 0 0 2 3 (92822980860860) true = box30493_15_gram166_right := by decide +kernel

def box30493_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram166_left.bind (run row30493Orientation.signs 7 0x4031872031208253215398327032))).map Grid.toRows)
def box30493_15_gram167_run0 : Option (Grid 12) := box30493_15_gram167_run0Rows.map Grid.ofRows
theorem box30493_15_gram167_run0_eq : (box30493_15_gram166_left.bind (run row30493Orientation.signs 7 0x4031872031208253215398327032)) = box30493_15_gram167_run0 := by decide +kernel

theorem box30493_15_gram167_run : box30493_15_gram166_left.bind (run row30493Orientation.signs 7 0x4031872031208253215398327032) = box30493_15_gram167_run0 :=
  box30493_15_gram167_run0_eq

def box30493_15_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram167_run0 0 0 3 5 (-80451446055557) false).map Grid.toRows)
def box30493_15_gram167_left : Option (Grid 12) := box30493_15_gram167_leftRows.map Grid.ofRows
theorem box30493_15_gram167_left_eq : splitChild? row30493Orientation.signs box30493_15_gram167_run0 0 0 3 5 (-80451446055557) false = box30493_15_gram167_left := by decide +kernel

def box30493_15_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram167_run0 0 0 3 5 (-80451446055557) true).map Grid.toRows)
def box30493_15_gram167_right : Option (Grid 12) := box30493_15_gram167_rightRows.map Grid.ofRows
theorem box30493_15_gram167_right_eq : splitChild? row30493Orientation.signs box30493_15_gram167_run0 0 0 3 5 (-80451446055557) true = box30493_15_gram167_right := by decide +kernel

def box30493_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram166_right.bind (run row30493Orientation.signs 5 0x87208253983295327032))).map Grid.toRows)
def box30493_15_gram182_run0 : Option (Grid 12) := box30493_15_gram182_run0Rows.map Grid.ofRows
theorem box30493_15_gram182_run0_eq : (box30493_15_gram166_right.bind (run row30493Orientation.signs 5 0x87208253983295327032)) = box30493_15_gram182_run0 := by decide +kernel

theorem box30493_15_gram182_run : box30493_15_gram166_right.bind (run row30493Orientation.signs 5 0x87208253983295327032) = box30493_15_gram182_run0 :=
  box30493_15_gram182_run0_eq

def box30493_15_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram182_run0 0 0 3 5 (-80451446055557) false).map Grid.toRows)
def box30493_15_gram182_left : Option (Grid 12) := box30493_15_gram182_leftRows.map Grid.ofRows
theorem box30493_15_gram182_left_eq : splitChild? row30493Orientation.signs box30493_15_gram182_run0 0 0 3 5 (-80451446055557) false = box30493_15_gram182_left := by decide +kernel

def box30493_15_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram182_run0 0 0 3 5 (-80451446055557) true).map Grid.toRows)
def box30493_15_gram182_right : Option (Grid 12) := box30493_15_gram182_rightRows.map Grid.ofRows
theorem box30493_15_gram182_right_eq : splitChild? row30493Orientation.signs box30493_15_gram182_run0 0 0 3 5 (-80451446055557) true = box30493_15_gram182_right := by decide +kernel

theorem box30493_15_gram197_run : box30493_15_gram3_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram3_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram3_right

def box30493_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram3_right 0 0 2 3 (65845862757749) false).map Grid.toRows)
def box30493_15_gram197_left : Option (Grid 12) := box30493_15_gram197_leftRows.map Grid.ofRows
theorem box30493_15_gram197_left_eq : splitChild? row30493Orientation.signs box30493_15_gram3_right 0 0 2 3 (65845862757749) false = box30493_15_gram197_left := by decide +kernel

def box30493_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram3_right 0 0 2 3 (65845862757749) true).map Grid.toRows)
def box30493_15_gram197_right : Option (Grid 12) := box30493_15_gram197_rightRows.map Grid.ofRows
theorem box30493_15_gram197_right_eq : splitChild? row30493Orientation.signs box30493_15_gram3_right 0 0 2 3 (65845862757749) true = box30493_15_gram197_right := by decide +kernel

def box30493_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram197_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_15_gram199_run0 : Option (Grid 12) := box30493_15_gram199_run0Rows.map Grid.ofRows
theorem box30493_15_gram199_run0_eq : (box30493_15_gram197_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_15_gram199_run0 := by decide +kernel

theorem box30493_15_gram199_run : box30493_15_gram197_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_15_gram199_run0 :=
  box30493_15_gram199_run0_eq

def box30493_15_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram199_run0 0 0 3 5 (-52354182665582) false).map Grid.toRows)
def box30493_15_gram199_left : Option (Grid 12) := box30493_15_gram199_leftRows.map Grid.ofRows
theorem box30493_15_gram199_left_eq : splitChild? row30493Orientation.signs box30493_15_gram199_run0 0 0 3 5 (-52354182665582) false = box30493_15_gram199_left := by decide +kernel

def box30493_15_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram199_run0 0 0 3 5 (-52354182665582) true).map Grid.toRows)
def box30493_15_gram199_right : Option (Grid 12) := box30493_15_gram199_rightRows.map Grid.ofRows
theorem box30493_15_gram199_right_eq : splitChild? row30493Orientation.signs box30493_15_gram199_run0 0 0 3 5 (-52354182665582) true = box30493_15_gram199_right := by decide +kernel

theorem box30493_15_gram200_run : box30493_15_gram199_left.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram199_left :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram199_left

def box30493_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram199_left 0 0 2 3 (83830608159823) false).map Grid.toRows)
def box30493_15_gram200_left : Option (Grid 12) := box30493_15_gram200_leftRows.map Grid.ofRows
theorem box30493_15_gram200_left_eq : splitChild? row30493Orientation.signs box30493_15_gram199_left 0 0 2 3 (83830608159823) false = box30493_15_gram200_left := by decide +kernel

def box30493_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram199_left 0 0 2 3 (83830608159823) true).map Grid.toRows)
def box30493_15_gram200_right : Option (Grid 12) := box30493_15_gram200_rightRows.map Grid.ofRows
theorem box30493_15_gram200_right_eq : splitChild? row30493Orientation.signs box30493_15_gram199_left 0 0 2 3 (83830608159823) true = box30493_15_gram200_right := by decide +kernel

theorem box30493_15_gram201_run : box30493_15_gram200_left.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram200_left :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram200_left

def box30493_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram200_left 0 0 3 5 (-63593088021572) false).map Grid.toRows)
def box30493_15_gram201_left : Option (Grid 12) := box30493_15_gram201_leftRows.map Grid.ofRows
theorem box30493_15_gram201_left_eq : splitChild? row30493Orientation.signs box30493_15_gram200_left 0 0 3 5 (-63593088021572) false = box30493_15_gram201_left := by decide +kernel

def box30493_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram200_left 0 0 3 5 (-63593088021572) true).map Grid.toRows)
def box30493_15_gram201_right : Option (Grid 12) := box30493_15_gram201_rightRows.map Grid.ofRows
theorem box30493_15_gram201_right_eq : splitChild? row30493Orientation.signs box30493_15_gram200_left 0 0 3 5 (-63593088021572) true = box30493_15_gram201_right := by decide +kernel

def box30493_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram201_left.bind (run row30493Orientation.signs 5 0x87658653765363527532))).map Grid.toRows)
def box30493_15_gram202_run0 : Option (Grid 12) := box30493_15_gram202_run0Rows.map Grid.ofRows
theorem box30493_15_gram202_run0_eq : (box30493_15_gram201_left.bind (run row30493Orientation.signs 5 0x87658653765363527532)) = box30493_15_gram202_run0 := by decide +kernel

theorem box30493_15_gram202_run : box30493_15_gram201_left.bind (run row30493Orientation.signs 5 0x87658653765363527532) = box30493_15_gram202_run0 :=
  box30493_15_gram202_run0_eq

def box30493_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram202_run0 0 0 2 3 (74838235458786) false).map Grid.toRows)
def box30493_15_gram202_left : Option (Grid 12) := box30493_15_gram202_leftRows.map Grid.ofRows
theorem box30493_15_gram202_left_eq : splitChild? row30493Orientation.signs box30493_15_gram202_run0 0 0 2 3 (74838235458786) false = box30493_15_gram202_left := by decide +kernel

def box30493_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram202_run0 0 0 2 3 (74838235458786) true).map Grid.toRows)
def box30493_15_gram202_right : Option (Grid 12) := box30493_15_gram202_rightRows.map Grid.ofRows
theorem box30493_15_gram202_right_eq : splitChild? row30493Orientation.signs box30493_15_gram202_run0 0 0 2 3 (74838235458786) true = box30493_15_gram202_right := by decide +kernel

def box30493_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram202_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_15_gram204_run0 : Option (Grid 12) := box30493_15_gram204_run0Rows.map Grid.ofRows
theorem box30493_15_gram204_run0_eq : (box30493_15_gram202_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_15_gram204_run0 := by decide +kernel

theorem box30493_15_gram204_run : box30493_15_gram202_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_15_gram204_run0 :=
  box30493_15_gram204_run0_eq

def box30493_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram204_run0 0 0 3 5 (-69212540699567) false).map Grid.toRows)
def box30493_15_gram204_left : Option (Grid 12) := box30493_15_gram204_leftRows.map Grid.ofRows
theorem box30493_15_gram204_left_eq : splitChild? row30493Orientation.signs box30493_15_gram204_run0 0 0 3 5 (-69212540699567) false = box30493_15_gram204_left := by decide +kernel

def box30493_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram204_run0 0 0 3 5 (-69212540699567) true).map Grid.toRows)
def box30493_15_gram204_right : Option (Grid 12) := box30493_15_gram204_rightRows.map Grid.ofRows
theorem box30493_15_gram204_right_eq : splitChild? row30493Orientation.signs box30493_15_gram204_run0 0 0 3 5 (-69212540699567) true = box30493_15_gram204_right := by decide +kernel

theorem box30493_15_gram222_run : box30493_15_gram200_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram200_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram200_right

def box30493_15_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram200_right 0 0 3 5 (-63593088021572) false).map Grid.toRows)
def box30493_15_gram222_left : Option (Grid 12) := box30493_15_gram222_leftRows.map Grid.ofRows
theorem box30493_15_gram222_left_eq : splitChild? row30493Orientation.signs box30493_15_gram200_right 0 0 3 5 (-63593088021572) false = box30493_15_gram222_left := by decide +kernel

def box30493_15_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram200_right 0 0 3 5 (-63593088021572) true).map Grid.toRows)
def box30493_15_gram222_right : Option (Grid 12) := box30493_15_gram222_rightRows.map Grid.ofRows
theorem box30493_15_gram222_right_eq : splitChild? row30493Orientation.signs box30493_15_gram200_right 0 0 3 5 (-63593088021572) true = box30493_15_gram222_right := by decide +kernel

def box30493_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram222_left.bind (run row30493Orientation.signs 5 0x87208032825321539532))).map Grid.toRows)
def box30493_15_gram223_run0 : Option (Grid 12) := box30493_15_gram223_run0Rows.map Grid.ofRows
theorem box30493_15_gram223_run0_eq : (box30493_15_gram222_left.bind (run row30493Orientation.signs 5 0x87208032825321539532)) = box30493_15_gram223_run0 := by decide +kernel

theorem box30493_15_gram223_run : box30493_15_gram222_left.bind (run row30493Orientation.signs 5 0x87208032825321539532) = box30493_15_gram223_run0 :=
  box30493_15_gram223_run0_eq

def box30493_15_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram223_run0 0 0 2 3 (92822980860860) false).map Grid.toRows)
def box30493_15_gram223_left : Option (Grid 12) := box30493_15_gram223_leftRows.map Grid.ofRows
theorem box30493_15_gram223_left_eq : splitChild? row30493Orientation.signs box30493_15_gram223_run0 0 0 2 3 (92822980860860) false = box30493_15_gram223_left := by decide +kernel

def box30493_15_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram223_run0 0 0 2 3 (92822980860860) true).map Grid.toRows)
def box30493_15_gram223_right : Option (Grid 12) := box30493_15_gram223_rightRows.map Grid.ofRows
theorem box30493_15_gram223_right_eq : splitChild? row30493Orientation.signs box30493_15_gram223_run0 0 0 2 3 (92822980860860) true = box30493_15_gram223_right := by decide +kernel

def box30493_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram223_left.bind (run row30493Orientation.signs 6 0x983240313120215370323120))).map Grid.toRows)
def box30493_15_gram224_run0 : Option (Grid 12) := box30493_15_gram224_run0Rows.map Grid.ofRows
theorem box30493_15_gram224_run0_eq : (box30493_15_gram223_left.bind (run row30493Orientation.signs 6 0x983240313120215370323120)) = box30493_15_gram224_run0 := by decide +kernel

theorem box30493_15_gram224_run : box30493_15_gram223_left.bind (run row30493Orientation.signs 6 0x983240313120215370323120) = box30493_15_gram224_run0 :=
  box30493_15_gram224_run0_eq

def box30493_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram224_run0 0 0 3 5 (-69212540699567) false).map Grid.toRows)
def box30493_15_gram224_left : Option (Grid 12) := box30493_15_gram224_leftRows.map Grid.ofRows
theorem box30493_15_gram224_left_eq : splitChild? row30493Orientation.signs box30493_15_gram224_run0 0 0 3 5 (-69212540699567) false = box30493_15_gram224_left := by decide +kernel

def box30493_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram224_run0 0 0 3 5 (-69212540699567) true).map Grid.toRows)
def box30493_15_gram224_right : Option (Grid 12) := box30493_15_gram224_rightRows.map Grid.ofRows
theorem box30493_15_gram224_right_eq : splitChild? row30493Orientation.signs box30493_15_gram224_run0 0 0 3 5 (-69212540699567) true = box30493_15_gram224_right := by decide +kernel

def box30493_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram223_right.bind (run row30493Orientation.signs 17 0x54818492438242108153403131208173875371532153983295327532703271203120))).map Grid.toRows)
def box30493_15_gram235_run0 : Option (Grid 12) := box30493_15_gram235_run0Rows.map Grid.ofRows
theorem box30493_15_gram235_run0_eq : (box30493_15_gram223_right.bind (run row30493Orientation.signs 17 0x54818492438242108153403131208173875371532153983295327532703271203120)) = box30493_15_gram235_run0 := by decide +kernel

theorem box30493_15_gram235_run : box30493_15_gram223_right.bind (run row30493Orientation.signs 17 0x54818492438242108153403131208173875371532153983295327532703271203120) = box30493_15_gram235_run0 :=
  box30493_15_gram235_run0_eq

def box30493_15_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram235_run0 0 0 3 5 (-69212540699567) false).map Grid.toRows)
def box30493_15_gram235_left : Option (Grid 12) := box30493_15_gram235_leftRows.map Grid.ofRows
theorem box30493_15_gram235_left_eq : splitChild? row30493Orientation.signs box30493_15_gram235_run0 0 0 3 5 (-69212540699567) false = box30493_15_gram235_left := by decide +kernel

def box30493_15_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram235_run0 0 0 3 5 (-69212540699567) true).map Grid.toRows)
def box30493_15_gram235_right : Option (Grid 12) := box30493_15_gram235_rightRows.map Grid.ofRows
theorem box30493_15_gram235_right_eq : splitChild? row30493Orientation.signs box30493_15_gram235_run0 0 0 3 5 (-69212540699567) true = box30493_15_gram235_right := by decide +kernel

def box30493_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram222_right.bind (run row30493Orientation.signs 4 0x87b3b37582537532))).map Grid.toRows)
def box30493_15_gram248_run0 : Option (Grid 12) := box30493_15_gram248_run0Rows.map Grid.ofRows
theorem box30493_15_gram248_run0_eq : (box30493_15_gram222_right.bind (run row30493Orientation.signs 4 0x87b3b37582537532)) = box30493_15_gram248_run0 := by decide +kernel

theorem box30493_15_gram248_run : box30493_15_gram222_right.bind (run row30493Orientation.signs 4 0x87b3b37582537532) = box30493_15_gram248_run0 :=
  box30493_15_gram248_run0_eq

def box30493_15_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram248_run0 0 0 2 3 (92822980860860) false).map Grid.toRows)
def box30493_15_gram248_left : Option (Grid 12) := box30493_15_gram248_leftRows.map Grid.ofRows
theorem box30493_15_gram248_left_eq : splitChild? row30493Orientation.signs box30493_15_gram248_run0 0 0 2 3 (92822980860860) false = box30493_15_gram248_left := by decide +kernel

def box30493_15_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram248_run0 0 0 2 3 (92822980860860) true).map Grid.toRows)
def box30493_15_gram248_right : Option (Grid 12) := box30493_15_gram248_rightRows.map Grid.ofRows
theorem box30493_15_gram248_right_eq : splitChild? row30493Orientation.signs box30493_15_gram248_run0 0 0 2 3 (92822980860860) true = box30493_15_gram248_right := by decide +kernel

def box30493_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram199_right.bind (run row30493Orientation.signs 1 0x5073))).map Grid.toRows)
def box30493_15_gram263_run0 : Option (Grid 12) := box30493_15_gram263_run0Rows.map Grid.ofRows
theorem box30493_15_gram263_run0_eq : (box30493_15_gram199_right.bind (run row30493Orientation.signs 1 0x5073)) = box30493_15_gram263_run0 := by decide +kernel

theorem box30493_15_gram263_run : box30493_15_gram199_right.bind (run row30493Orientation.signs 1 0x5073) = box30493_15_gram263_run0 :=
  box30493_15_gram263_run0_eq

def box30493_15_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram263_run0 0 0 2 3 (83830608159823) false).map Grid.toRows)
def box30493_15_gram263_left : Option (Grid 12) := box30493_15_gram263_leftRows.map Grid.ofRows
theorem box30493_15_gram263_left_eq : splitChild? row30493Orientation.signs box30493_15_gram263_run0 0 0 2 3 (83830608159823) false = box30493_15_gram263_left := by decide +kernel

def box30493_15_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram263_run0 0 0 2 3 (83830608159823) true).map Grid.toRows)
def box30493_15_gram263_right : Option (Grid 12) := box30493_15_gram263_rightRows.map Grid.ofRows
theorem box30493_15_gram263_right_eq : splitChild? row30493Orientation.signs box30493_15_gram263_run0 0 0 2 3 (83830608159823) true = box30493_15_gram263_right := by decide +kernel

def box30493_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram263_right.bind (run row30493Orientation.signs 3 0x215070325032))).map Grid.toRows)
def box30493_15_gram267_run0 : Option (Grid 12) := box30493_15_gram267_run0Rows.map Grid.ofRows
theorem box30493_15_gram267_run0_eq : (box30493_15_gram263_right.bind (run row30493Orientation.signs 3 0x215070325032)) = box30493_15_gram267_run0 := by decide +kernel

theorem box30493_15_gram267_run : box30493_15_gram263_right.bind (run row30493Orientation.signs 3 0x215070325032) = box30493_15_gram267_run0 :=
  box30493_15_gram267_run0_eq

def box30493_15_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram267_run0 0 0 3 5 (-41115277309592) false).map Grid.toRows)
def box30493_15_gram267_left : Option (Grid 12) := box30493_15_gram267_leftRows.map Grid.ofRows
theorem box30493_15_gram267_left_eq : splitChild? row30493Orientation.signs box30493_15_gram267_run0 0 0 3 5 (-41115277309592) false = box30493_15_gram267_left := by decide +kernel

def box30493_15_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram267_run0 0 0 3 5 (-41115277309592) true).map Grid.toRows)
def box30493_15_gram267_right : Option (Grid 12) := box30493_15_gram267_rightRows.map Grid.ofRows
theorem box30493_15_gram267_right_eq : splitChild? row30493Orientation.signs box30493_15_gram267_run0 0 0 3 5 (-41115277309592) true = box30493_15_gram267_right := by decide +kernel

def box30493_15_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram2_right.bind (run row30493Orientation.signs 1 0x9832))).map Grid.toRows)
def box30493_15_gram278_run0 : Option (Grid 12) := box30493_15_gram278_run0Rows.map Grid.ofRows
theorem box30493_15_gram278_run0_eq : (box30493_15_gram2_right.bind (run row30493Orientation.signs 1 0x9832)) = box30493_15_gram278_run0 := by decide +kernel

theorem box30493_15_gram278_run : box30493_15_gram2_right.bind (run row30493Orientation.signs 1 0x9832) = box30493_15_gram278_run0 :=
  box30493_15_gram278_run0_eq

def box30493_15_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram278_run0 0 0 3 5 (-74831993377562) false).map Grid.toRows)
def box30493_15_gram278_left : Option (Grid 12) := box30493_15_gram278_leftRows.map Grid.ofRows
theorem box30493_15_gram278_left_eq : splitChild? row30493Orientation.signs box30493_15_gram278_run0 0 0 3 5 (-74831993377562) false = box30493_15_gram278_left := by decide +kernel

def box30493_15_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram278_run0 0 0 3 5 (-74831993377562) true).map Grid.toRows)
def box30493_15_gram278_right : Option (Grid 12) := box30493_15_gram278_rightRows.map Grid.ofRows
theorem box30493_15_gram278_right_eq : splitChild? row30493Orientation.signs box30493_15_gram278_run0 0 0 3 5 (-74831993377562) true = box30493_15_gram278_right := by decide +kernel

def box30493_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram278_left.bind (run row30493Orientation.signs 5 0xb3613120326521539532))).map Grid.toRows)
def box30493_15_gram279_run0 : Option (Grid 12) := box30493_15_gram279_run0Rows.map Grid.ofRows
theorem box30493_15_gram279_run0_eq : (box30493_15_gram278_left.bind (run row30493Orientation.signs 5 0xb3613120326521539532)) = box30493_15_gram279_run0 := by decide +kernel

theorem box30493_15_gram279_run : box30493_15_gram278_left.bind (run row30493Orientation.signs 5 0xb3613120326521539532) = box30493_15_gram279_run0 :=
  box30493_15_gram279_run0_eq

def box30493_15_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram279_run0 0 0 3 5 (-97309804089542) false).map Grid.toRows)
def box30493_15_gram279_left : Option (Grid 12) := box30493_15_gram279_leftRows.map Grid.ofRows
theorem box30493_15_gram279_left_eq : splitChild? row30493Orientation.signs box30493_15_gram279_run0 0 0 3 5 (-97309804089542) false = box30493_15_gram279_left := by decide +kernel

def box30493_15_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram279_run0 0 0 3 5 (-97309804089542) true).map Grid.toRows)
def box30493_15_gram279_right : Option (Grid 12) := box30493_15_gram279_rightRows.map Grid.ofRows
theorem box30493_15_gram279_right_eq : splitChild? row30493Orientation.signs box30493_15_gram279_run0 0 0 3 5 (-97309804089542) true = box30493_15_gram279_right := by decide +kernel

def box30493_15_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram279_right.bind (run row30493Orientation.signs 6 0x439232654253439242314031))).map Grid.toRows)
def box30493_15_gram281_run0 : Option (Grid 12) := box30493_15_gram281_run0Rows.map Grid.ofRows
theorem box30493_15_gram281_run0_eq : (box30493_15_gram279_right.bind (run row30493Orientation.signs 6 0x439232654253439242314031)) = box30493_15_gram281_run0 := by decide +kernel

theorem box30493_15_gram281_run : box30493_15_gram279_right.bind (run row30493Orientation.signs 6 0x439232654253439242314031) = box30493_15_gram281_run0 :=
  box30493_15_gram281_run0_eq

def box30493_15_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram281_run0 0 0 2 3 (114857883424048) false).map Grid.toRows)
def box30493_15_gram281_left : Option (Grid 12) := box30493_15_gram281_leftRows.map Grid.ofRows
theorem box30493_15_gram281_left_eq : splitChild? row30493Orientation.signs box30493_15_gram281_run0 0 0 2 3 (114857883424048) false = box30493_15_gram281_left := by decide +kernel

def box30493_15_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram281_run0 0 0 2 3 (114857883424048) true).map Grid.toRows)
def box30493_15_gram281_right : Option (Grid 12) := box30493_15_gram281_rightRows.map Grid.ofRows
theorem box30493_15_gram281_right_eq : splitChild? row30493Orientation.signs box30493_15_gram281_run0 0 0 2 3 (114857883424048) true = box30493_15_gram281_right := by decide +kernel

def box30493_15_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram281_left.bind (run row30493Orientation.signs 3 0x765070325032))).map Grid.toRows)
def box30493_15_gram282_run0 : Option (Grid 12) := box30493_15_gram282_run0Rows.map Grid.ofRows
theorem box30493_15_gram282_run0_eq : (box30493_15_gram281_left.bind (run row30493Orientation.signs 3 0x765070325032)) = box30493_15_gram282_run0 := by decide +kernel

theorem box30493_15_gram282_run : box30493_15_gram281_left.bind (run row30493Orientation.signs 3 0x765070325032) = box30493_15_gram282_run0 :=
  box30493_15_gram282_run0_eq

def box30493_15_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram282_run0 0 0 3 5 (-86070898733552) false).map Grid.toRows)
def box30493_15_gram282_left : Option (Grid 12) := box30493_15_gram282_leftRows.map Grid.ofRows
theorem box30493_15_gram282_left_eq : splitChild? row30493Orientation.signs box30493_15_gram282_run0 0 0 3 5 (-86070898733552) false = box30493_15_gram282_left := by decide +kernel

def box30493_15_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram282_run0 0 0 3 5 (-86070898733552) true).map Grid.toRows)
def box30493_15_gram282_right : Option (Grid 12) := box30493_15_gram282_rightRows.map Grid.ofRows
theorem box30493_15_gram282_right_eq : splitChild? row30493Orientation.signs box30493_15_gram282_run0 0 0 3 5 (-86070898733552) true = box30493_15_gram282_right := by decide +kernel

theorem box30493_15_gram300_run : box30493_15_gram278_right.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram278_right :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram278_right

def box30493_15_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram278_right 0 0 2 3 (130561887019912) false).map Grid.toRows)
def box30493_15_gram300_left : Option (Grid 12) := box30493_15_gram300_leftRows.map Grid.ofRows
theorem box30493_15_gram300_left_eq : splitChild? row30493Orientation.signs box30493_15_gram278_right 0 0 2 3 (130561887019912) false = box30493_15_gram300_left := by decide +kernel

def box30493_15_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram278_right 0 0 2 3 (130561887019912) true).map Grid.toRows)
def box30493_15_gram300_right : Option (Grid 12) := box30493_15_gram300_rightRows.map Grid.ofRows
theorem box30493_15_gram300_right_eq : splitChild? row30493Orientation.signs box30493_15_gram278_right 0 0 2 3 (130561887019912) true = box30493_15_gram300_right := by decide +kernel

def box30493_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram300_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_15_gram301_run0 : Option (Grid 12) := box30493_15_gram301_run0Rows.map Grid.ofRows
theorem box30493_15_gram301_run0_eq : (box30493_15_gram300_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_15_gram301_run0 := by decide +kernel

theorem box30493_15_gram301_run : box30493_15_gram300_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_15_gram301_run0 :=
  box30493_15_gram301_run0_eq

def box30493_15_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram301_run0 0 0 3 5 (-52354182665582) false).map Grid.toRows)
def box30493_15_gram301_left : Option (Grid 12) := box30493_15_gram301_leftRows.map Grid.ofRows
theorem box30493_15_gram301_left_eq : splitChild? row30493Orientation.signs box30493_15_gram301_run0 0 0 3 5 (-52354182665582) false = box30493_15_gram301_left := by decide +kernel

def box30493_15_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram301_run0 0 0 3 5 (-52354182665582) true).map Grid.toRows)
def box30493_15_gram301_right : Option (Grid 12) := box30493_15_gram301_rightRows.map Grid.ofRows
theorem box30493_15_gram301_right_eq : splitChild? row30493Orientation.signs box30493_15_gram301_run0 0 0 3 5 (-52354182665582) true = box30493_15_gram301_right := by decide +kernel

def box30493_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram301_left.bind (run row30493Orientation.signs 1 0x9532))).map Grid.toRows)
def box30493_15_gram302_run0 : Option (Grid 12) := box30493_15_gram302_run0Rows.map Grid.ofRows
theorem box30493_15_gram302_run0_eq : (box30493_15_gram301_left.bind (run row30493Orientation.signs 1 0x9532)) = box30493_15_gram302_run0 := by decide +kernel

theorem box30493_15_gram302_run : box30493_15_gram301_left.bind (run row30493Orientation.signs 1 0x9532) = box30493_15_gram302_run0 :=
  box30493_15_gram302_run0_eq

def box30493_15_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram302_run0 0 0 2 3 (116188620290904) false).map Grid.toRows)
def box30493_15_gram302_left : Option (Grid 12) := box30493_15_gram302_leftRows.map Grid.ofRows
theorem box30493_15_gram302_left_eq : splitChild? row30493Orientation.signs box30493_15_gram302_run0 0 0 2 3 (116188620290904) false = box30493_15_gram302_left := by decide +kernel

def box30493_15_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram302_run0 0 0 2 3 (116188620290904) true).map Grid.toRows)
def box30493_15_gram302_right : Option (Grid 12) := box30493_15_gram302_rightRows.map Grid.ofRows
theorem box30493_15_gram302_right_eq : splitChild? row30493Orientation.signs box30493_15_gram302_run0 0 0 2 3 (116188620290904) true = box30493_15_gram302_right := by decide +kernel

theorem box30493_15_gram303_run : box30493_15_gram302_left.bind (run row30493Orientation.signs 0 0x0) = box30493_15_gram302_left :=
  run_from_zero row30493Orientation.signs 0 box30493_15_gram302_left

def box30493_15_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram302_left 0 0 3 5 (-63593088021572) false).map Grid.toRows)
def box30493_15_gram303_left : Option (Grid 12) := box30493_15_gram303_leftRows.map Grid.ofRows
theorem box30493_15_gram303_left_eq : splitChild? row30493Orientation.signs box30493_15_gram302_left 0 0 3 5 (-63593088021572) false = box30493_15_gram303_left := by decide +kernel

def box30493_15_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram302_left 0 0 3 5 (-63593088021572) true).map Grid.toRows)
def box30493_15_gram303_right : Option (Grid 12) := box30493_15_gram303_rightRows.map Grid.ofRows
theorem box30493_15_gram303_right_eq : splitChild? row30493Orientation.signs box30493_15_gram302_left 0 0 3 5 (-63593088021572) true = box30493_15_gram303_right := by decide +kernel

def box30493_15_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram303_left.bind (run row30493Orientation.signs 1 0x9532))).map Grid.toRows)
def box30493_15_gram304_run0 : Option (Grid 12) := box30493_15_gram304_run0Rows.map Grid.ofRows
theorem box30493_15_gram304_run0_eq : (box30493_15_gram303_left.bind (run row30493Orientation.signs 1 0x9532)) = box30493_15_gram304_run0 := by decide +kernel

theorem box30493_15_gram304_run : box30493_15_gram303_left.bind (run row30493Orientation.signs 1 0x9532) = box30493_15_gram304_run0 :=
  box30493_15_gram304_run0_eq

def box30493_15_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram304_run0 0 0 2 3 (109001986926400) false).map Grid.toRows)
def box30493_15_gram304_left : Option (Grid 12) := box30493_15_gram304_leftRows.map Grid.ofRows
theorem box30493_15_gram304_left_eq : splitChild? row30493Orientation.signs box30493_15_gram304_run0 0 0 2 3 (109001986926400) false = box30493_15_gram304_left := by decide +kernel

def box30493_15_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram304_run0 0 0 2 3 (109001986926400) true).map Grid.toRows)
def box30493_15_gram304_right : Option (Grid 12) := box30493_15_gram304_rightRows.map Grid.ofRows
theorem box30493_15_gram304_right_eq : splitChild? row30493Orientation.signs box30493_15_gram304_run0 0 0 2 3 (109001986926400) true = box30493_15_gram304_right := by decide +kernel

def box30493_15_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram304_left.bind (run row30493Orientation.signs 25 0x21534031549774939783438031208073875382534253215387627632957171203120b3758265865376532153635275327032))).map Grid.toRows)
def box30493_15_gram305_run0 : Option (Grid 12) := box30493_15_gram305_run0Rows.map Grid.ofRows
theorem box30493_15_gram305_run0_eq : (box30493_15_gram304_left.bind (run row30493Orientation.signs 25 0x21534031549774939783438031208073875382534253215387627632957171203120b3758265865376532153635275327032)) = box30493_15_gram305_run0 := by decide +kernel

theorem box30493_15_gram305_run : box30493_15_gram304_left.bind (run row30493Orientation.signs 25 0x21534031549774939783438031208073875382534253215387627632957171203120b3758265865376532153635275327032) = box30493_15_gram305_run0 :=
  box30493_15_gram305_run0_eq

def box30493_15_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram305_run0 0 0 3 5 (-69212540699567) false).map Grid.toRows)
def box30493_15_gram305_left : Option (Grid 12) := box30493_15_gram305_leftRows.map Grid.ofRows
theorem box30493_15_gram305_left_eq : splitChild? row30493Orientation.signs box30493_15_gram305_run0 0 0 3 5 (-69212540699567) false = box30493_15_gram305_left := by decide +kernel

def box30493_15_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram305_run0 0 0 3 5 (-69212540699567) true).map Grid.toRows)
def box30493_15_gram305_right : Option (Grid 12) := box30493_15_gram305_rightRows.map Grid.ofRows
theorem box30493_15_gram305_right_eq : splitChild? row30493Orientation.signs box30493_15_gram305_run0 0 0 3 5 (-69212540699567) true = box30493_15_gram305_right := by decide +kernel

def box30493_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram303_right.bind (run row30493Orientation.signs 14 0x84928732421087b35493825340313120b37582658653215363527532))).map Grid.toRows)
def box30493_15_gram315_run0 : Option (Grid 12) := box30493_15_gram315_run0Rows.map Grid.ofRows
theorem box30493_15_gram315_run0_eq : (box30493_15_gram303_right.bind (run row30493Orientation.signs 14 0x84928732421087b35493825340313120b37582658653215363527532)) = box30493_15_gram315_run0 := by decide +kernel

theorem box30493_15_gram315_run : box30493_15_gram303_right.bind (run row30493Orientation.signs 14 0x84928732421087b35493825340313120b37582658653215363527532) = box30493_15_gram315_run0 :=
  box30493_15_gram315_run0_eq

def box30493_15_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram315_run0 0 0 2 3 (109001986926400) false).map Grid.toRows)
def box30493_15_gram315_left : Option (Grid 12) := box30493_15_gram315_leftRows.map Grid.ofRows
theorem box30493_15_gram315_left_eq : splitChild? row30493Orientation.signs box30493_15_gram315_run0 0 0 2 3 (109001986926400) false = box30493_15_gram315_left := by decide +kernel

def box30493_15_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram315_run0 0 0 2 3 (109001986926400) true).map Grid.toRows)
def box30493_15_gram315_right : Option (Grid 12) := box30493_15_gram315_rightRows.map Grid.ofRows
theorem box30493_15_gram315_right_eq : splitChild? row30493Orientation.signs box30493_15_gram315_run0 0 0 2 3 (109001986926400) true = box30493_15_gram315_right := by decide +kernel

def box30493_15_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram301_right.bind (run row30493Orientation.signs 1 0x5073))).map Grid.toRows)
def box30493_15_gram335_run0 : Option (Grid 12) := box30493_15_gram335_run0Rows.map Grid.ofRows
theorem box30493_15_gram335_run0_eq : (box30493_15_gram301_right.bind (run row30493Orientation.signs 1 0x5073)) = box30493_15_gram335_run0 := by decide +kernel

theorem box30493_15_gram335_run : box30493_15_gram301_right.bind (run row30493Orientation.signs 1 0x5073) = box30493_15_gram335_run0 :=
  box30493_15_gram335_run0_eq

def box30493_15_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram335_run0 0 0 2 3 (116188620290904) false).map Grid.toRows)
def box30493_15_gram335_left : Option (Grid 12) := box30493_15_gram335_leftRows.map Grid.ofRows
theorem box30493_15_gram335_left_eq : splitChild? row30493Orientation.signs box30493_15_gram335_run0 0 0 2 3 (116188620290904) false = box30493_15_gram335_left := by decide +kernel

def box30493_15_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram335_run0 0 0 2 3 (116188620290904) true).map Grid.toRows)
def box30493_15_gram335_right : Option (Grid 12) := box30493_15_gram335_rightRows.map Grid.ofRows
theorem box30493_15_gram335_right_eq : splitChild? row30493Orientation.signs box30493_15_gram335_run0 0 0 2 3 (116188620290904) true = box30493_15_gram335_right := by decide +kernel

def box30493_15_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_15_gram335_left.bind (run row30493Orientation.signs 12 0xb0724031312087b3b25340512160b3756052753270325032))).map Grid.toRows)
def box30493_15_gram336_run0 : Option (Grid 12) := box30493_15_gram336_run0Rows.map Grid.ofRows
theorem box30493_15_gram336_run0_eq : (box30493_15_gram335_left.bind (run row30493Orientation.signs 12 0xb0724031312087b3b25340512160b3756052753270325032)) = box30493_15_gram336_run0 := by decide +kernel

theorem box30493_15_gram336_run : box30493_15_gram335_left.bind (run row30493Orientation.signs 12 0xb0724031312087b3b25340512160b3756052753270325032) = box30493_15_gram336_run0 :=
  box30493_15_gram336_run0_eq

def box30493_15_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram336_run0 0 0 3 5 (-41115277309592) false).map Grid.toRows)
def box30493_15_gram336_left : Option (Grid 12) := box30493_15_gram336_leftRows.map Grid.ofRows
theorem box30493_15_gram336_left_eq : splitChild? row30493Orientation.signs box30493_15_gram336_run0 0 0 3 5 (-41115277309592) false = box30493_15_gram336_left := by decide +kernel

def box30493_15_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_15_gram336_run0 0 0 3 5 (-41115277309592) true).map Grid.toRows)
def box30493_15_gram336_right : Option (Grid 12) := box30493_15_gram336_rightRows.map Grid.ofRows
theorem box30493_15_gram336_right_eq : splitChild? row30493Orientation.signs box30493_15_gram336_run0 0 0 3 5 (-41115277309592) true = box30493_15_gram336_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
